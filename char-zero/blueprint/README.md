# Characteristic-zero blueprint

This source blueprint links the mathematical body of *PCF all the way down*
to the Lean declarations in [`../lean`](../lean). It was refreshed from the
manuscript and checked against the characteristic-zero Lean project on
2026-11-04. The manuscript's AI discussion and appendices are omitted from
this blueprint; the full article is in preparation.

The generated claim graph has 32 nodes. All 32 have Lean declaration links and
their statements checked successfully; 15 carry proof links and compiler
checks. The [`lean-status.json`](lean-status.json) file records the checked
declarations. These marks report Lean compiler checks, not independent human
review of the correspondence between manuscript prose and Lean statements.
For a result-by-result scope map, see [`../lean/readme.md`](../lean/readme.md).

The source files are in [`src/`](src/). To render them, use the Lean blueprint
toolchain with plasTeX and XeLaTeX, then run these commands from `src/`:

```sh
plastex -c plastex.cfg web.tex
latexmk -interaction=nonstopmode -output-directory=../print print.tex
```

The rendered `web/` and `print/` directories are build outputs, not tracked
source files. The public repository is linked from the manuscript's
formalization section.
