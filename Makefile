PYTHON ?= python3
MDTEXPDF ?= mdtexpdf
PAPER_PDF := theta-graph-resistance-diameter-minimax.pdf

.PHONY: all check c99 figures pdf lean sums verify-sums clean

all: check c99 figures pdf

check:
	@mkdir -p results
	$(PYTHON) -B code/verify.py > results/verify_py.txt
	@tail -n 5 results/verify_py.txt

c99:
	bash -o pipefail -c 'bash code/run_c99_cert.sh | tee results/certify_c99.txt > code/certify_c99.txt'
	@tail -n 5 results/certify_c99.txt

figures:
	$(PYTHON) -B code/make_figures.py

pdf: $(PAPER_PDF) intro/intro.pdf

$(PAPER_PDF): paper.md $(wildcard figures/*.png)
	$(MDTEXPDF) convert --read-metadata $< $@

intro/intro.pdf: intro/intro.md $(wildcard figures/*.png)
	cd intro && $(MDTEXPDF) convert --read-metadata intro.md intro.pdf

lean:
	cd lean && lake exe cache get && lake build && lake env lean AxiomsCheck.lean && lake env leanchecker ThetaMinimax

sums:
	find README.md paper.md $(PAPER_PDF) intro code figures lean/ThetaMinimax.lean lean/Challenge.lean lean/AxiomsCheck.lean lean/lakefile.lean lean/lean-toolchain lean/lake-manifest.json results -maxdepth 2 -type f ! -name SHA256SUMS ! -name '*.pyc' | LC_ALL=C sort | xargs sha256sum > results/SHA256SUMS

verify-sums:
	sha256sum -c --quiet results/SHA256SUMS

clean:
	rm -f $(PAPER_PDF) intro/intro.pdf
