# Validation of `char-p/lean`

Source manuscript: `paper-p.tex` (characteristic-`p` version; not in this
repository). Formal target: `main.lean` in this directory, depending on the
shared `../../library` (Lake package `pcfawd`, library `Pcf`).

On 2026-10-29, after the repository was reorganized into `library/`,
`char-zero/` and `char-p/`, `lake build` succeeded here (3982 jobs) and in
`../../library` (4439 jobs). `PaperCharP.theoremA_positiveCharacteristic`,
`PaperCharP.theoremA_characteristicZero` and
`Pcf.isPCFAllSubvarieties_charP_of_downstairsPCF` print exactly the axioms
`propext`, `Classical.choice`, `Quot.sound`; every printed axiom set in the
build is a subset of these. This file does not claim a fidelity audit of
`paper-p.tex`; see [`../THEOREM-A.md`](../THEOREM-A.md).

On 2026-11-04, against library commit `dcfcb512f9cc10c4d11551de7a79f828418cf9b7`,
`lake build` succeeded here (3982 jobs) and `lake build main PaperCharPChallenge
PaperCharPSolution` succeeded (3992 jobs) with the same printed axioms
(`propext`, `Classical.choice`, `Quot.sound`). The Palomar package is described
in `palomar-package.md`.
