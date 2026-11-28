#include "../include/coloring.hpp"
#include "../include/constraints.hpp"
#include "../include/graph.hpp"
#include "../include/sat_drat.hpp"

#include <cassert>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <random>
#include <sstream>
#include <string>
#include <vector>

using namespace erdos149;
namespace fs = std::filesystem;

// Build C5 blowup (n=10, m=20, chi'_s = 20) for self-test / DRAT UNSAT demo at k=19.
static Graph make_c5_blowup() {
    Graph g(10);
    for (int i = 0; i < 5; ++i) {
        int j = (i + 1) % 5;
        for (int a = 0; a < 2; ++a)
            for (int b = 0; b < 2; ++b)
                g.add_edge(2 * i + a, 2 * j + b);
    }
    for (int u = 0; u < g.n; ++u) std::sort(g.adj[u].begin(), g.adj[u].end());
    return g;
}

static bool certify_graph(const Graph& g, int k, double timeout_sec, bool use_symbreak,
                          const std::string& out_dir, const std::string& label) {
    // 1. Independently validate graph properties
    if (!g.is_simple()) {
        std::cerr << "[ERROR] Graph " << label << " is not simple!\n";
        return false;
    }
    int max_deg = g.max_degree();
    ConflictGraph cg = ConflictGraph::build(g);
    LowerBoundInfo lb = compute_lower_bounds(cg, 200000);

    std::cout << "[SAT-CERTIFY " << label << "] n=" << g.n << " m=" << cg.m
              << " max_deg=" << max_deg << " girth=" << g.girth()
              << " |E(L^2)|=" << cg.num_edges()
              << " omega(L^2)=" << lb.omega_L2
              << " alpha_ind=" << lb.alpha_ind << (lb.alpha_exact ? "(exact)" : "(lb)")
              << " proven_lb=" << lb.proven_lower_bound
              << " target_k=" << k << "\n" << std::flush;

    // 2. Encode k-colorability of L(G)^2 into DIMACS CNF
    ColorEncodingMeta meta;
    CNF cnf = encode_strong_coloring_cnf(g, cg, k, use_symbreak, meta);

    fs::create_directories(out_dir);
    std::string cnf_path = out_dir + "/" + label + "_k" + std::to_string(k) + ".cnf";
    std::string drat_path = out_dir + "/" + label + "_k" + std::to_string(k) + ".drat";
    std::string graph_path = out_dir + "/" + label + ".graph";
    std::string col_path = out_dir + "/" + label + "_k" + std::to_string(k) + ".coloring";

    {
        std::ofstream gofs(graph_path);
        gofs << g.serialize() << "\n";
    }
    cnf.write_dimacs(cnf_path);

    // 3. Solve with exact proof-producing CDCL SAT solver
    CDCLSolver solver;
    SatResult sres = solver.solve(cnf, timeout_sec, drat_path);

    if (sres.status == SatStatus::SAT) {
        std::vector<int> col;
        bool ok = extract_and_verify_coloring(g, meta, sres.model, col);
        assert(ok);
        {
            std::ofstream cofs(col_path);
            cofs << k << " " << col.size() << "\n";
            for (size_t i = 0; i < col.size(); ++i) {
                if (i) cofs << " ";
                cofs << col[i];
            }
            cofs << "\n";
        }
        // Remove empty/partial DRAT file for SAT instance
        std::error_code ec;
        fs::remove(drat_path, ec);
        std::cout << "  -> [CERTIFIED SAT] Valid strong " << k << "-edge-coloring verified edge-by-edge!"
                  << " (conflicts=" << sres.conflicts << ", time=" << std::fixed
                  << std::setprecision(4) << sres.elapsed_sec << "s)\n" << std::flush;
        return true;
    } else if (sres.status == SatStatus::UNSAT) {
        std::cout << "  -> [CERTIFIED UNSAT] Proof-producing CDCL proved NO strong " << k
                  << "-edge-coloring exists! (conflicts=" << sres.conflicts
                  << ", learned=" << sres.learned_clauses
                  << ", time=" << std::fixed << std::setprecision(4) << sres.elapsed_sec << "s)\n"
                  << "     CNF:  " << cnf_path << "\n"
                  << "     DRAT: " << drat_path << "\n" << std::flush;

        // If k == 20 and max_deg <= 4, this is a GENUINE COUNTEREXAMPLE CANDIDATE!
        // Immediately compute & verify a 21-coloring too!
        if (k == 20 && max_deg <= 4) {
            std::cout << "  *** ALERT: POTENTIAL COUNTEREXAMPLE TO ERDOS #149 (Delta <= 4, k = 20 UNSAT)! ***\n";
            std::cout << "  *** Computing exact 21-coloring and preserving all artifacts... ***\n" << std::flush;
            ColorEncodingMeta meta21;
            CNF cnf21 = encode_strong_coloring_cnf(g, cg, 21, true, meta21);
            CDCLSolver solver21;
            SatResult r21 = solver21.solve(cnf21, 120.0);
            if (r21.status == SatStatus::SAT) {
                std::vector<int> col21;
                bool ok21 = extract_and_verify_coloring(g, meta21, r21.model, col21);
                assert(ok21);
                std::string col21_path = out_dir + "/" + label + "_k21.coloring";
                std::ofstream c21(col21_path);
                c21 << 21 << " " << col21.size() << "\n";
                for (size_t i = 0; i < col21.size(); ++i) {
                    if (i) c21 << " ";
                    c21 << col21[i];
                }
                c21 << "\n";
                std::cout << "  -> [VERIFIED 21-COLORING] Saved to " << col21_path << "\n" << std::flush;
            }
        }
        return false;
    } else {
        std::cout << "  -> [TIMEOUT] Solver exceeded " << timeout_sec
                  << "s (NEVER treated as UNSAT or counterexample!)\n" << std::flush;
        std::error_code ec;
        fs::remove(drat_path, ec);
        return false;
    }
}

int main(int argc, char** argv) {
    std::string input_file = "";
    std::string out_dir = "counterexample-search/results/sat_certs";
    int k = 20;
    double timeout_sec = 60.0;
    bool use_symbreak = true;
    bool run_demo = false;

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--input" && i + 1 < argc) input_file = argv[++i];
        else if (a == "--out-dir" && i + 1 < argc) out_dir = argv[++i];
        else if (a == "--k" && i + 1 < argc) k = std::stoi(argv[++i]);
        else if (a == "--timeout" && i + 1 < argc) timeout_sec = std::stod(argv[++i]);
        else if (a == "--no-symbreak") use_symbreak = false;
        else if (a == "--self-test") run_demo = true;
    }

    if (run_demo) {
        std::cout << "=== Phase 4 Self-Test: Exact SAT + Multi-Conflict DRAT UNSAT Certification ===\n";
        Graph c5b = make_c5_blowup();
        bool sat20 = certify_graph(c5b, 20, 30.0, true, out_dir, "c5_blowup_selftest");
        assert(sat20);
        bool sat19 = certify_graph(c5b, 19, 30.0, true, out_dir, "c5_blowup_selftest");
        assert(!sat19);
        // Non-clique UNSAT test: C7 has omega(L(C7)^2) = 3, chi'_s(C7) = 4 (tests multi-conflict CDCL + DRAT without symbreak!)
        Graph c7(7);
        for (int i = 0; i < 7; ++i) c7.add_edge(i, (i + 1) % 7);
        for (int u = 0; u < 7; ++u) std::sort(c7.adj[u].begin(), c7.adj[u].end());
        bool c7_4 = certify_graph(c7, 4, 30.0, false, out_dir, "c7_nosym_selftest");
        assert(c7_4);
        bool c7_3 = certify_graph(c7, 3, 30.0, false, out_dir, "c7_nosym_selftest");
        assert(!c7_3);
        // Non-clique 4-regular UNSAT test: C_11(1, 3) has omega < chi'_s (tests nontrivial 4-regular DRAT proof!)
        Graph c11(11);
        for (int i = 0; i < 11; ++i) {
            c11.add_edge(i, (i + 1) % 11);
            c11.add_edge(i, (i + 3) % 11);
        }
        for (int u = 0; u < 11; ++u) std::sort(c11.adj[u].begin(), c11.adj[u].end());
        // C_11(1,3) has m=22 edges, alpha_ind <= 2 => chi'_s >= 11, in fact let's test k=11 vs k=10!
        bool c11_12 = certify_graph(c11, 12, 30.0, true, out_dir, "c11_circ_selftest");
        (void)c11_12;
        bool c11_10 = certify_graph(c11, 10, 30.0, true, out_dir, "c11_circ_selftest");
        assert(!c11_10);
        std::cout << "=== Phase 4 Self-Test Complete ===\n";
        return 0;
    }

    if (input_file.empty()) {
        std::cerr << "Usage: " << argv[0]
                  << " [--self-test] [--input <graphs.txt>] [--k 20] [--timeout 60] [--out-dir <dir>]\n";
        return 2;
    }

    std::ifstream ifs(input_file);
    if (!ifs) {
        std::cerr << "Cannot open input file: " << input_file << "\n";
        return 2;
    }
    std::string line;
    int idx = 0;
    int sat_cnt = 0, unsat_cnt = 0;
    while (std::getline(ifs, line)) {
        if (line.empty() || line[0] == '#') continue;
        Graph g = Graph::deserialize(line);
        std::string lbl = "cand_" + std::to_string(++idx);
        bool sat = certify_graph(g, k, timeout_sec, use_symbreak, out_dir, lbl);
        if (sat) sat_cnt++;
        else unsat_cnt++;
    }
    std::cout << "=== Certified " << idx << " candidates: SAT=" << sat_cnt
              << ", UNSAT/TIMEOUT=" << unsat_cnt << " ===\n";
    return 0;
}
