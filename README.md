# One variable, two thresholds: model checking prefix averages

[Zenodo DOI](https://doi.org/10.5281/zenodo.25736630)

**Independent preprint · 29 December 2026** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

[Boker et al., Section 1, p. A:3](https://faculty.runi.ac.il/udiboker/files/AccumulativeValuesJ.pdf#page=3). One numeric variable does not restore decidability. Lean proves the EG, EU and universal LTL simulation equivalences. The bit construction and slope dichotomy are on paper.

[Boker 等，§1，A:3](https://faculty.runi.ac.il/udiboker/files/AccumulativeValuesJ.pdf#page=3)。单个数值变量仍不足以恢复可判定性。Lean 验证 EG、强 EU 及全称 LTL 的模拟等价；布尔化和斜率二分在论文中证明。

## Verification

Lean 4.37.0, Std, one module, 11 axiom checks. Explicit state paths, prefix sums, forced instruction segments, three semantic equivalences and a two-position arithmetic lemma. The source undecidability theorem is cited; effective coding, the general bit reduction and slope theorem are paper arguments. Exact arithmetic regression and offline PDF build passed.

[Lean source](Key.lean) · [Reproduction log](VERIFICATION.txt). The manuscript is not an end-to-end Lean proof. This AI-assisted preprint has not been peer reviewed. The venues cited below are sources of the questions, not publication venues for this work. No priority claim is made.

## Problem sources and related work

- [ACM TOCL 15(4), article 27 (2014) · Boker–Chatterjee–Henzinger–Kupferman](https://doi.org/10.1145/2629686)
- [Journal author manuscript · Section 1, p. A:3, unnumbered single-variable question](https://faculty.runi.ac.il/udiboker/files/AccumulativeValuesJ.pdf#page=3)

## Reproduce

Use the pinned Lean toolchain via elan, Python 3.10+ for any finite tests, and Tectonic for the PDF.

```sh
sh verify.sh
tectonic --untrusted paper/main.tex
```

## Citation and rights

See [citation metadata](CITATION.cff) and the [license](LICENSE). Copyright © 2026 Yuanhongde Wang. All rights reserved.
