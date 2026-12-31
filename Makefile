PYTHON ?= python3
CC ?= gcc
MDTEXPDF ?= mdtexpdf
PAPER_PDF := discrete-euler-column-hinge-staircase.pdf

.PHONY: all check c99 figures pdf lean sums verify-sums clean

all: check c99 figures pdf

check: results/verify.txt results/boundary_scan.txt

results/verify.txt: code/verify.py
	@mkdir -p results
	$(PYTHON) -B $< > $@
	@tail -n 1 $@

results/boundary_scan.txt: code/verify_boundary_scan.py code/verify.py
	@mkdir -p results
	$(PYTHON) -B $< > $@
	@tail -n 1 $@

c99: code/certify_euler_column.c code/run_c99_cert.sh
	@mkdir -p results
	bash code/run_c99_cert.sh > results/c99_certify.txt
	tail -n 1 results/c99_certify.txt > code/c99_parity.txt
	@tail -n 2 results/c99_certify.txt

figures:
	$(PYTHON) -B code/generate_figures.py

pdf: $(PAPER_PDF) intro/intro.pdf

$(PAPER_PDF): paper.md $(wildcard figures/*.png)
	$(MDTEXPDF) convert --read-metadata $< $@ </dev/null

intro/intro.pdf: intro/intro.md $(wildcard intro/figures/*.png)
	cd intro && $(MDTEXPDF) convert --read-metadata intro.md intro.pdf </dev/null

lean:
	cd lean && lake exe cache get && lake build

sums:
	find README.md paper.md $(PAPER_PDF) intro code figures lean/DiscreteEulerColumn lean/DiscreteEulerColumn.lean lean/Challenge.lean lean/AxiomAudit.lean lean/lakefile.lean lean/lean-toolchain lean/lake-manifest.json lean/README.md results PROVENANCE.md CITATION.cff LICENSE LICENSE-paper.md Makefile -maxdepth 2 -type f ! -name SHA256SUMS ! -name '*.pyc' | LC_ALL=C sort | xargs sha256sum > results/SHA256SUMS

verify-sums:
	sha256sum -c --quiet results/SHA256SUMS

clean:
	rm -f $(PAPER_PDF) intro/intro.pdf
