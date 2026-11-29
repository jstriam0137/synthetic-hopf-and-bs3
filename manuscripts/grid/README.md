# Uniform synthetic Hopf fibrations

[Read the 90-page manuscript](grid-hopf.pdf) · [Editable LaTeX](source/main.tex) · [Original editorial notes](source/README.md)

*From finite coordinate carriers to coherent sphere multiplication*, dated 23 November 2026, explains the shared construction of the four Hopf fibrations, the comparisons of complete coherent sections, and the Thom and critical suspension-kernel supplements. The technical appendices also discuss work then in progress on quaternionic associativity and comparisons with the historical product. The author-review placeholder and verification statements are preserved as they appeared in the draft. For the present scope of the code and its checked endpoints, see the [grid release](../../grid/README.md) and the [release notes](../../RELEASE-NOTES.md).

## Recovery

The PDF and editable materials come from `quaternionic-finite-associator-2026-11-23-checkpoint-21.zip`, SHA-256 `54dc0b6690ffe1e6014f20dd19e64c2e79b7fbc9f795fa94fd438cb4100024d2`. The original PDF member is `quaternionic-written-closure/expository-manuscript/main.pdf`, SHA-256 `0a7e0c883c896c2a4bd368054f8aca29e1a0e07cb368be121d9258c36aa65e86`. Every other file under that manuscript directory is reproduced in `source/` with its original bytes. [File hashes](SOURCE-SHA256)

The source includes all referenced TeX inputs, the bibliography, the vector drawing of classical circle fibres and its [coordinate-based plotting script](source/tooling/plot_classical_hopf.py). The manuscript’s mathematical diagrams are drawn in TeX. The [archived build record](source/BUILD-AND-REVIEW.json) describes the original typesetting and visual review.

## Typesetting

In a copy of `source/`, with a full TeX Live installation, run

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error -file-line-error main.tex
```

The output is `main.pdf`. The distributed PDF was recovered directly from the checkpoint. This publication preparation verified the archived bytes and all explicit source dependencies. It did not rerun the TeX build.
