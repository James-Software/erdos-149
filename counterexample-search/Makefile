CXX      := c++
CXXFLAGS := -O3 -std=c++20 -Wall -Wextra -pthread
BIN_DIR  := bin

TARGETS  := $(BIN_DIR)/test_suite \
            $(BIN_DIR)/exhaustive_search \
            $(BIN_DIR)/directed_search \
            $(BIN_DIR)/sat_certify \
            $(BIN_DIR)/drat_verify \
            $(BIN_DIR)/benchmark_compare

.PHONY: all build test verify-zero-loss sat-selftest benchmark exhaustive directed clean

all: build

$(BIN_DIR):
	mkdir -p $(BIN_DIR)

$(BIN_DIR)/test_suite: src/test_suite.cpp include/*.hpp | $(BIN_DIR)
	$(CXX) $(CXXFLAGS) -o $@ $<

$(BIN_DIR)/exhaustive_search: src/exhaustive_search.cpp include/*.hpp | $(BIN_DIR)
	$(CXX) $(CXXFLAGS) -o $@ $<

$(BIN_DIR)/directed_search: src/directed_search.cpp include/*.hpp | $(BIN_DIR)
	$(CXX) $(CXXFLAGS) -o $@ $<

$(BIN_DIR)/sat_certify: src/sat_certify.cpp include/*.hpp | $(BIN_DIR)
	$(CXX) $(CXXFLAGS) -o $@ $<

$(BIN_DIR)/drat_verify: src/drat_verify.cpp | $(BIN_DIR)
	$(CXX) $(CXXFLAGS) -o $@ $<

$(BIN_DIR)/benchmark_compare: src/benchmark_compare.cpp include/*.hpp | $(BIN_DIR)
	$(CXX) $(CXXFLAGS) -o $@ $<

build: $(TARGETS)

test: build
	./$(BIN_DIR)/test_suite
	python3 scripts/validate_constraints.py
	./$(BIN_DIR)/exhaustive_search --verify-zero-loss --max-n 12
	./$(BIN_DIR)/sat_certify --self-test --out-dir results/sat_certs
	./$(BIN_DIR)/drat_verify results/sat_certs/c5_blowup_selftest_k19.cnf results/sat_certs/c5_blowup_selftest_k19.drat
	./$(BIN_DIR)/drat_verify results/sat_certs/c7_nosym_selftest_k3.cnf results/sat_certs/c7_nosym_selftest_k3.drat
	python3 scripts/verify_drat.py drat results/sat_certs/c7_nosym_selftest_k3.cnf results/sat_certs/c7_nosym_selftest_k3.drat
	python3 scripts/verify_drat.py coloring results/sat_certs/c5_blowup_selftest.graph results/sat_certs/c5_blowup_selftest_k20.coloring

verify-zero-loss: $(BIN_DIR)/exhaustive_search
	./$(BIN_DIR)/exhaustive_search --verify-zero-loss --max-n 12

benchmark: $(BIN_DIR)/benchmark_compare
	./$(BIN_DIR)/benchmark_compare

exhaustive: $(BIN_DIR)/exhaustive_search
	./$(BIN_DIR)/exhaustive_search --min-n 12 --max-n 16 --mode all --split-u 5 --checkpoint-dir checkpoints

directed: $(BIN_DIR)/directed_search $(BIN_DIR)/sat_certify
	./$(BIN_DIR)/directed_search --scale 4.0 --out-candidates results/directed_hard_candidates.txt --out-report results/directed_summary.txt
	./$(BIN_DIR)/sat_certify --input results/directed_hard_candidates.txt --k 20 --timeout 60 --out-dir results/sat_certs

clean:
	rm -rf $(BIN_DIR)
