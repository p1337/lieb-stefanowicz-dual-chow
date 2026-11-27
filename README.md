# Lieb–Stefanowicz root-order thresholds for dual Chow polynomials

**Robert Stefanowicz · Version 2.1 · Dedicated to Johannes Lieb**

When do the zeros of the two dual Chow polynomials stop alternating while every zero is still real? This paper follows that change in Cinna Davis’s rank-five matroids as the numbers of auxiliary labels and graph blocks vary. Davis published the original counterexample in [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures). The [follow-up in issue #111](https://github.com/1337isnot1337/solved-conjectures/issues/111#issuecomment-7205332176) connects the two projects.

[Research paper (PDF)](Lieb-Stefanowicz-Root-Order-Thresholds-v2.1.pdf) ( [Preprint v2.1 on Zenodo](https://doi.org/10.5281/zenodo.24573345) )· [LaTeX source](manuscript/Lieb-Stefanowicz-Root-Order-Thresholds.tex) · [Rank-four note](notes/RANK-FOUR.md) · [Exact verification](scripts/check_exact.sh)

![Full-block phase diagram. The top panel shows exact transitions for six finite fields. The lower panel shows four limiting root positions as the scaled label count increases.](figures/phase-diagram.png)

**All available blocks retained.** The upper panel shows the exact transitions as the number of retained labels $m$ increases for each field size $q$. The lower panel shows the limiting root positions. If $m/q^{7/2}$ tends to $c$ with $1<c<\sqrt{5}/2$, all nine zeros are eventually real and simple, and the two sets of zeros no longer alternate. [Vector figure](manuscript/phase-diagram.pdf)

![Two-parameter limiting diagram. The line where interlacing fails touches the parabola where nonreal roots appear at one-third on the omitted-block axis.](figures/omission-limits.png)

**When blocks are omitted.** Here $k$ counts omitted blocks, $t=\lim k/q^{15}$ and the vertical axis is $c^2$. Inside the green region both polynomials have only real zeros and interlacing fails. The two limiting curves touch at $(t,c^2)=(1/3,7/3)$, where that open region has zero width. Finite examples near the curves require the exact sign tests. [Vector figure](manuscript/omission-limits.pdf)

## Results and scope

- **An inequality in rank five.** The sign of the expression J computed from the flag h-numbers decides whether both polynomials are real-rooted and weakly interlace. Strict negativity gives strict interlacing. At zero, the polynomials have common roots.
- **Full-block thresholds.** If the number m of retained labels satisfies m/q^(7/2) → c, the open asymptotic regimes in this family are separated by 1 and √5/2. Between these values both polynomials have only simple negative roots and interlacing fails. The first failure at q = 17 is at m = 59,644.
- **Omitting blocks.** With k omitted blocks and k/q^15 → t, the squared thresholds become 1+4t and (5+10t+9t²)/4. They meet at t = 1/3. Section 5 states the hypotheses for the two eventual noninterlacing root orders. A third finite order, FFHHFHHFF, occurs at q = 17, m = 72,616 and 42,184,423,653,117,790,794 retained blocks. The [rational isolation script](code/check_interlacing.py) distinguishes all nine roots.
- **Rank four.** For every finite simple rank-four matroid with constant line size, the two polynomials have simple negative roots and interlace strictly. The [proof and example](notes/RANK-FOUR.md) allow the plane sizes to vary.

For paving matroids, the low-rank certificate communicated by Johannes Lieb via Fable establishes strict interlacing and simplicity in ranks four and five. It allows different hyperplane sizes in one matroid. Davis's earlier manuscript proves real-rootedness and weak interlacing in all positive ranks. The paper refers to a separate review package. The public [independent certificate implementation](code/verify_paving_alternative.py) and [its exact output](evidence/verify_paving_alternative.txt) reconstruct the two low-rank factorizations directly from Boolean flag counts and the CFH formula.

The [finite certificate](code/verify.py) also checks a three-step chain of single-element deletions realizing all four real-root count profiles. The field calculations refer to the finite field in Davis’s construction.

## Prior work

Giovanni Caiolo, Luis Ferroni and Elena Hoster introduced the dual invariants and their flag formulas. Gergely Bérczi, Basile Coron, Christopher Eur and Shiyue Li developed the coalescence construction used here. Cinna Davis (1337isnot1337) adapted that geometry and gave the original rank-five dual counterexample. Keith Adler proved the rank threshold for universal dual Chow real-rootedness. The q = 17 full-block discriminant thresholds at m = 61,775 and 61,777 were reported by anon5376. Davis also supplied a separate all-rank paving proof.

[CFH, Theorem 4.9 and §7.2](https://arxiv.org/html/2605.28474v1) · [BCEL, Proposition 3.11 and §4.2](https://arxiv.org/abs/2610.17135v1) · [Davis’s canonical result page](https://itsdavis.com/solved-conjectures/results/caiolo-ferroni-hoster/) · [Original research discussion, issue 111](https://github.com/1337isnot1337/solved-conjectures/issues/111) · [Publication of Davis’s written proof, PR 326](https://github.com/1337isnot1337/solved-conjectures/pull/326) · [Davis’s Lean proof, PR 569](https://github.com/1337isnot1337/solved-conjectures/pull/569) · [Adler, PR 597](https://github.com/1337isnot1337/solved-conjectures/pull/597) · [Earlier full-block computation](notes/PRIOR-REPLICATION.md) · [Davis’s paving proof](https://github.com/1337isnot1337/solved-conjectures/blob/f2d9e6cc7de0c3e6a88366c6a769b6313ba7fed3/research/caiolo-ferroni-hoster-paving/PAVING.md) · [Earlier rank-four determinant test](https://github.com/1337isnot1337/solved-conjectures/issues/675)

## Reproduce the calculations

The following commands run from the project root. The tested environment is Python 3.12 with SymPy 1.14.0. Leave Python assertions enabled.

    python3 -m pip install sympy==1.14.0
    bash scripts/check_exact.sh

The driver runs the flag and incidence recursions, compares the polynomial coefficients, verifies all 83,522 values on the q=17 full-block slice, and checks the finite-field range and large-field positivity certificate. It checks the rational root isolations, the finite crossover and the omitted-block asymptotics. Output from a local run is in [evidence/exact.log](evidence/exact.log).

To rebuild the paper, run pdflatex twice on Lieb-Stefanowicz-Root-Order-Thresholds.tex from the manuscript directory. Its two PDF figure inputs are included. Regenerating the figures from figures/ uses PYTHONPATH=../code for boundaries.py and requires NumPy and Matplotlib for the plotting scripts.

## Lean verification

The finite deletion chain, selected noninterlacing witness and associated component theorems have a local Lean replay. A separate module proves the weighted-path identities. In rank four, Lean checks the determinant lemma from its stated hypotheses. The main asymptotic results and the geometric counting part of the rank-four argument have written proofs.

Use Elan, Git and the pinned upstream project. From this repository root run:

    git clone --filter=blob:none --no-checkout https://github.com/1337isnot1337/solved-conjectures.git upstream
    git -C upstream checkout --detach 1ad4084f86fa47c13b640b932d8d994be8d0974b
    bash scripts/check_lean.sh upstream/lean

The script uses the upstream Lake project and its Lean 4.35.0 Mathlib manifest. Selected upstream blobs and package revisions are recorded in [source-and-dependencies.txt](source-and-dependencies.txt). See the logs for the [20-module replay](evidence/lean-build.txt) and [additional path module](evidence/path-lean.txt). The [CI definition](.github/workflows/verify.yml) runs the arithmetic and Lean checks in separate jobs. The logs supplied here are from local execution.

## Credits and review

Johannes Lieb communicated criteria, examples and replications via Fable. Fable reported independently deriving the two-parameter boundaries, reproducing the finite windows, and checking the shared-root boundary cases. The manuscript describes AI assistance and the distinction between computed checks, Lean statements and external review. The [upstream MIT notice](licenses/Davis-MIT.txt) is retained for material from Davis’s project.
