// Independent, standalone DRAT UNSAT Proof Verifier (zero shared code with SAT solver).
// Verifies every clause addition in a DRAT proof against a DIMACS CNF via Reverse Unit
// Propagation (RUP) and Resolution Asymmetric Tautology (RAT), and confirms derivation of
// the empty clause (UNSAT).

#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

static int max_var = 0;

struct Verifier {
    std::vector<std::vector<int>> db;
    std::vector<uint8_t> active;
    std::vector<int8_t> assign;  // 0 unassigned, +1 true, -1 false
    std::vector<int> trail;

    inline int lit_val(int lit) const {
        int v = std::abs(lit);
        if (v >= (int)assign.size()) return 0;
        int8_t a = assign[v];
        if (a == 0) return 0;
        return (lit > 0) ? a : -a;
    }

    inline bool set_lit(int lit) {
        int v = std::abs(lit);
        if (v >= (int)assign.size()) assign.resize(v + 1, 0);
        int8_t want = (lit > 0) ? 1 : -1;
        if (assign[v] == want) return true;
        if (assign[v] == -want) return false;
        assign[v] = want;
        trail.push_back(v);
        return true;
    }

    void undo_to(size_t mark) {
        while (trail.size() > mark) {
            assign[trail.back()] = 0;
            trail.pop_back();
        }
    }

    // Run unit propagation from current assignment; returns true iff conflict derived.
    bool unit_prop_conflict() {
        bool changed = true;
        while (changed) {
            changed = false;
            for (size_t i = 0; i < db.size(); ++i) {
                if (!active[i]) continue;
                const auto& cl = db[i];
                int unassigned_cnt = 0;
                int unit_lit = 0;
                bool sat = false;
                for (int lit : cl) {
                    int lv = lit_val(lit);
                    if (lv == 1) { sat = true; break; }
                    if (lv == 0) { unassigned_cnt++; unit_lit = lit; }
                }
                if (sat) continue;
                if (unassigned_cnt == 0) return true;  // Conflict!
                if (unassigned_cnt == 1) {
                    if (!set_lit(unit_lit)) return true;
                    changed = true;
                }
            }
        }
        return false;
    }

    // Check whether clause `cl` is RUP w.r.t. current active database.
    bool is_rup(const std::vector<int>& cl) {
        size_t mark = trail.size();
        for (int lit : cl) {
            if (!set_lit(-lit)) {
                undo_to(mark);
                return true;  // Tautology or immediate contradiction
            }
        }
        bool confl = unit_prop_conflict();
        undo_to(mark);
        return confl;
    }

    // Check whether clause `cl` is RAT on pivot cl[0] w.r.t. current active database.
    bool is_rat(const std::vector<int>& cl) {
        if (cl.empty()) return false;
        int pivot = cl[0];
        for (size_t i = 0; i < db.size(); ++i) {
            if (!active[i]) continue;
            bool has_neg_pivot = false;
            for (int lit : db[i]) {
                if (lit == -pivot) { has_neg_pivot = true; break; }
            }
            if (!has_neg_pivot) continue;
            // Resolvent = cl U (db[i] \ {-pivot})
            std::vector<int> res = cl;
            for (int lit : db[i]) {
                if (lit != -pivot) res.push_back(lit);
            }
            if (!is_rup(res)) return false;
        }
        return true;
    }

    bool delete_clause(std::vector<int> cl) {
        std::sort(cl.begin(), cl.end());
        for (size_t i = 0; i < db.size(); ++i) {
            if (!active[i] || db[i].size() != cl.size()) continue;
            std::vector<int> tmp = db[i];
            std::sort(tmp.begin(), tmp.end());
            if (tmp == cl) {
                active[i] = 0;
                return true;
            }
        }
        return false;
    }
};

int main(int argc, char** argv) {
    if (argc < 3) {
        std::cerr << "Usage: " << argv[0] << " <formula.cnf> <proof.drat>\n";
        return 2;
    }
    std::string cnf_path = argv[1];
    std::string drat_path = argv[2];

    Verifier ver;
    {
        std::ifstream ifs(cnf_path);
        if (!ifs) {
            std::cerr << "[FAIL] Cannot open CNF file: " << cnf_path << "\n";
            return 2;
        }
        std::string line;
        std::vector<int> cur;
        while (std::getline(ifs, line)) {
            if (line.empty() || line[0] == 'c' || line[0] == 'p') continue;
            std::istringstream iss(line);
            int lit;
            while (iss >> lit) {
                if (lit == 0) {
                    ver.db.push_back(cur);
                    ver.active.push_back(1);
                    cur.clear();
                } else {
                    max_var = std::max(max_var, std::abs(lit));
                    cur.push_back(lit);
                }
            }
        }
        ver.assign.assign(max_var + 1, 0);
    }

    size_t orig_clauses = ver.db.size();
    size_t steps_checked = 0, rup_steps = 0, rat_steps = 0, del_steps = 0;
    bool derived_empty = false;

    {
        std::ifstream ifs(drat_path);
        if (!ifs) {
            std::cerr << "[FAIL] Cannot open DRAT proof file: " << drat_path << "\n";
            return 2;
        }
        std::string line;
        size_t line_no = 0;
        while (std::getline(ifs, line)) {
            line_no++;
            // trim leading whitespace
            size_t p = line.find_first_not_of(" \t\r\n");
            if (p == std::string::npos || line[p] == 'c') continue;
            bool is_del = false;
            if (line[p] == 'd') {
                is_del = true;
                p++;
            }
            std::istringstream iss(line.substr(p));
            std::vector<int> cl;
            int lit;
            while (iss >> lit) {
                if (lit == 0) break;
                max_var = std::max(max_var, std::abs(lit));
                cl.push_back(lit);
            }
            if ((int)ver.assign.size() <= max_var) ver.assign.resize(max_var + 1, 0);

            if (is_del) {
                ver.delete_clause(cl);
                del_steps++;
                continue;
            }

            steps_checked++;
            if (ver.is_rup(cl)) {
                rup_steps++;
            } else if (ver.is_rat(cl)) {
                rat_steps++;
            } else {
                std::cerr << "[FAIL] DRAT verification failed at line " << line_no
                          << ": clause is neither RUP nor RAT!\n";
                return 1;
            }
            if (cl.empty()) {
                derived_empty = true;
                break;
            }
            ver.db.push_back(std::move(cl));
            ver.active.push_back(1);
        }
    }

    if (!derived_empty) {
        std::cerr << "[FAIL] DRAT proof ended without deriving the empty clause!\n";
        return 1;
    }

    std::cout << "[VERIFIED UNSAT] orig_clauses=" << orig_clauses
              << " steps=" << steps_checked
              << " (RUP=" << rup_steps << ", RAT=" << rat_steps << ", DEL=" << del_steps
              << ") empty_clause=VERIFIED\n";
    return 0;
}
