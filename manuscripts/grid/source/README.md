# Uniform synthetic Hopf fibrations — manuscript draft

Initial expository draft prepared from the three supplied attachments, with a source and evidence audit and a primary-source literature review checked through 23 November 2026. The author field is deliberately a review placeholder.

## Read and build

The complete manuscript is **main.pdf**. Edit **main.tex**, the files in **chapters/** and **appendices/**, and **references.bib**. Six diagrams are editable TikZ or tikz-cd source. The classical circle-fibre picture is supplied as a vector PDF in **figures/** with its reproducible Python source in **tooling/**. All assets are included; network access and shell escape are unnecessary for the manuscript build.

With a normal TeX Live or MiKTeX installation and latexmk, run from this directory:

    latexmk -pdf -interaction=nonstopmode -halt-on-error -file-line-error main.tex

Without latexmk:

    pdflatex -interaction=nonstopmode -halt-on-error main.tex
    bibtex main
    pdflatex -interaction=nonstopmode -halt-on-error main.tex
    pdflatex -interaction=nonstopmode -halt-on-error main.tex

The supplied main.bbl preserves the successfully generated bibliography. Required packages are listed in the preamble; they are standard TeX-distribution packages.

To redraw the classical Hopf-fibre picture, install NumPy and Matplotlib and run `python3 tooling/plot_classical_hopf.py`. The picture's exact coordinates, projection convention and scope are explained in Appendix E. Its generated PDF is already included, so this step is optional when building the manuscript.

## Reading order

Sections 1–6 form the expository article: the four cases, a brief type-theory guide, finite signed carriers, complete coherent sections, the synthetic Hopf assembly, the supplements, and their historical context. The main text explains why the same geometric construction handles the real, complex, quaternionic and octonionic inputs.

Appendices A–D give the exact theorem contracts, multiplication convention and numerical estimates, coherent-section and normalization arguments, and Thom/suspension details. Appendices E–F identify sources, toolchain revisions, reproduction commands and evidence limits. Appendix G records the separately labeled transported-witness experiment, including its checked contracts and remaining coherence. Appendices H–M retain the recovered written quaternionic argument with an explicit guide to its notation and verification status.

The bibliography contains 43 external references and four author-supplied project records. It covers the directly relevant classical, synthetic and formalization literature, including 2025–2026 developments. It is not a claim that every publication mentioning Hopf fibrations has been catalogued, or a priority claim for this project.

## Mathematical distinctions maintained throughout

- The retained four-case Hopf constructions and the later verified Thom/kernel release are separate from the recovered quaternionic source branch.
- A specified equivalence between an actual homotopy fibre and the family value is distinguished from a merely existential sphere chart at an arbitrary base point.
- The raw finite multiplication, its normalized H-space operation, and the independently chosen historical multiplication are kept separate.
- The cup-square coefficient is +1 in the induced Thom bases. An independently prescribed classical top-cell orientation is a further comparison.
- A quaternionic associator and one projective stage do not supply an unlimited delooping. A new doubled operation on the seven-sphere is not automatically the same operation as the primary finite octonionic product.
- Complete written constructors, successful ordinary checks, recursive checks and unresolved historical geometric obligations have distinct status labels.

## Editorial next steps

Replace the author placeholder and choose the intended venue. After the final finite client has a source-matched recursive receipt, update the status paragraph, verification-update.tex, verification-latest.tex and the corresponding claim labels together. Retain the historical marked-boundary qualification until its actual producer is constructed and checked.

The recovered technical appendices are intentionally extensive for this first draft. A publication version may move part of that material into a separately cited formal supplement while retaining the exact endpoint contracts and a concise reproduction appendix.

The accompanying checkpoint and repair bundle contain the source-level changes and machine-readable evidence. This manuscript records their scope; compiling LaTeX does not validate a Rocq or Agda theorem.
