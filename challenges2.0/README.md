# Concurrent Calculi Formalisation Benchmark, version 2.0

This directory is a revised, independently buildable copy of `../challenges`.
The original challenge sources are preserved. The paper's opening changelog,
in `changelog.tex`, records the mathematical corrections.

Build the paper from this directory with:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

The document uses the LNCS class (`llncs.cls`) and the packages listed in
`main.tex`. `macros.tex` and `references.bib` are local snapshots, and all
challenge inputs are local to this directory. The scope-extrusion challenge
and preliminaries are unchanged.

The revision adds endpoint exchange for session restrictions, both orientations
of communication between replicated copies in the value-passing calculus, and
the corresponding proof cases. It also repairs the supporting strengthening,
substitution and safety statements and proofs described in the paper.

These are mathematical statements and informal proofs; this directory does not
contain a new mechanized solution. `main.pdf` is the compiled revised paper.

Source baseline: the working-tree challenge sources at repository commit
`b60c3b7ed5431355f3a83f6635fa3835fcb80507`, revised on 22 December 2026.
