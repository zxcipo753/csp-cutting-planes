# Bounded-degree Cutting Planes refutations for tractable finite-domain CSPs

Qian Peng (corresponding author) and Peiwei Wu. Version 1.0.0, 5 December 2026. Version DOI [10.5281/zenodo.24853258](https://doi.org/10.5281/zenodo.24853258).

[Paper (PDF)](manuscript.pdf) · [Independent replay package (ZIP)](https://github.com/zxcipo753/csp-cutting-planes/releases/download/v1.0.0/csp-cutting-planes-v1.0.0-replay.zip) · [Kernel and experiment receipts](replay-receipt.json)

The [English manuscript](manuscript.pdf) and its [LaTeX source](manuscript.tex) state and prove a polynomial bound on the size of fully printed CP(k) refutations of the original one-hot CNF for each fixed finite WNU template. The formal entry point is [wnu_onehot_bit_refutations](EndToEnd.lean). The binder for the width precedes the input structure. The degree, the polynomial and its constants can depend on the template.

## What the proof checks

| File | Contents |
|---|---|
| [LatticeBound.lean](LatticeBound.lean) and [LatticeCert.lean](LatticeCert.lean) | Bounded rational denominator and modular obstruction for every infeasible unit-bounded integer matrix and right-hand side |
| [CuttingPlanes.lean](CuttingPlanes.lean) and [ParallelCut.lean](ParallelCut.lean) | Primitive proof rules, sharing, and exclusion of a full pin with divisors d, d, 2 |
| [LocalCNF.lean](LocalCNF.lean) and [Marginals.lean](Marginals.lean) | Boolean bounds and original one-hot and forbidden clauses, positive literal multiplication, both signs of the simplex and cover equations |
| [CoverMatrix.lean](CoverMatrix.lean), [PinCut.lean](PinCut.lean), [Refutation.lean](Refutation.lean) | Supported signed tables, all-inclusion compatibility, the greatest fixed family, a shared lazy deletion proof and an explicit polynomial instruction budget |
| [Trace.lean](Trace.lean) and [CoefficientBits.lean](CoefficientBits.lean) | Backward references, single-valued rule results, opcode coding, degree, support and coefficient bounds for every line |
| [EndToEnd.lean](EndToEnd.lean) and [Semantics.lean](Semantics.lean) | The complete theorem, expanded binary certificate, soundness of tapes and the equivalence between Boolean model existence and relational homomorphism existence |
| [TriangleReplay.lean](TriangleReplay.lean) | A concrete named 98-line degree-two tape on the six Boolean variables of the two-colour triangle |

The formal size measure counts a header, backward addresses, opcodes and their integer parameters, signed coefficient magnitudes and the variables in each monomial, including repetitions. In the theorem, `b` bounds the number of lines and the instruction charge. A coefficient has magnitude at most `2^(2*k+q+5+b)`. The explicit `bitPolynomial` is evaluated at the number of vertices plus the number of distinct supplied premises, including Boolean bounds. All polynomial variables belong to the input indicator alphabet. The formal width and refutations are existential. Polynomial-time generation with an externally supplied deciding width uses the integer normal form argument in the manuscript.

## Independent kernel replay

The [standalone compressed export](onehot-cp.ndjson.gz) contains the transitive dependencies of seven declarations, including the headline theorem and the concrete triangle replay. The [receipt](kernel-receipt.json) lists their names, source hashes, export hashes and the two checkers' outputs. Both accepted, and nanoda checked 41,302 declarations. The axiom allowlist consists of `propext`, `Classical.choice` and `Quot.sound`.

From this directory with Lean 4.35.0 and a compatible nanoda on the executable path, the archive can be checked independently of Mathlib and the Question 13 source tree.

```sh
mkdir -p .build
gzip -dc onehot-cp.ndjson.gz > .build/onehot-cp.ndjson
leanchecker --from-export .build/onehot-cp.ndjson
nanoda_bin nanoda.json
```

For a source rebuild, `leanbuild.py` loads the compiled objects of the [Question 13 v2.0.1 theorem](https://doi.org/10.5281/zenodo.24837202) and matching Mathlib into `LEAN_PATH`. All new objects are written under the local `.build` directory. On the research machine the default paths use the prepared sibling checkout and the Lean 4.35.0 cache. Set `Q13_TREE`, `MATHLIB_ROOT` or `LEAN_EXE` to relocate them. The upstream [export receipt](q13-replay.json) identifies the specific upstream declaration closure. To reproduce the joined export, the toolchain bin directory must also contain `leanexport`, `leanchecker` and `nanoda_bin`.

```sh
python3 leanbuild.py
python3 verify.py
```

## Direct-CNF experiments

```sh
python3 homogeneous_examples.py
python3 triangle_kernel.py
python3 leanbuild.py TriangleReplay
```

The first command regenerates the three homogeneous examples from the paper and replays every line starting from DIMACS. It also checks a satisfiable control and rejects a damaged certificate. The second translates the saved triangle into the concrete Lean declaration checked by the third command. The experiment uses only positive literals for polynomial multiplication. Its degree-three charged K4 trace has 540 lines, and its two-stage selector has 842 lines and successive moduli 2 and 3. The [measurements](homogeneous-results.json) and [inputs and proof traces](examples) are included.

The independent replay uses the gzip file at the root of the repository or in the extracted release package. The Lean checker is distributed with [Lean 4.35.0](https://github.com/leanprover/lean4/releases/tag/v4.35.0). The same release also ships the second checker, nanoda. Both executables are in the toolchain’s bin directory. See the [Lean 4.35.0 release notes](https://lean-lang.org/doc/reference/latest/releases/v4.35.0/). After unpacking the package, run the commands above from its top-level directory. The numerical examples require Python 3 and the standard library.

## Author contributions and use of AI

Qian Peng and Peiwei Wu's research programme supplied the cohomological-width theorem used in this paper. The research brief selected the original one-hot encoding as the target and required a bound on the complete bit representation. Codex developed the lattice and Cutting Planes arguments, implemented the Lean proof and numerical replays, and drafted the manuscript. The kernel checks and numerical checks reported here were performed by software.

## Rights

The authors' original Lean and Python source files are available under the Apache License, Version 2.0 (LICENSE). The manuscript text and figures are licensed under Creative Commons Attribution 4.0 International (https://creativecommons.org/licenses/by/4.0/). The compiled declaration export includes transitive definitions and theorems from Lean, Mathlib and the Question 13 development. Their respective upstream notices and licences apply to those portions. See https://doi.org/10.5281/zenodo.24837202 for the source release of Question 13. The upstream coset-CSP code credits Dave Goel (Apache License, Version 2.0).
