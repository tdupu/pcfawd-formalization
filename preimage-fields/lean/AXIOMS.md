# Axiom and assumption census

The compared Solution declarations are
`PreimageFields.thm_ramification`,
`PreimageFields.thm_ramification_infty`, and
`Pcf.Palomar.existsUnique_isNormalizationLift`.

`#print axioms` for the two finite-ramification declarations reports
`[propext, Classical.choice, Quot.sound]`. The existence theorem uses
the same permitted logical axioms. The normal Challenge contains three
deliberate `sorry` statement placeholders; the Solution imports none of
them. No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, or
`unsafe` occurs in the `PreimageFields/` proof modules.

The statements assume that `R` is Dedekind, `K` is its characteristic-zero
fraction field, `X` is a variety over `K`, `φ` is finite, surjective, over
`K`, and normalized PCF, and `x` is closed. These are theorem hypotheses,
not additional axioms. The proof's purity, Abhyankar, universal-openness,
and spreading-out inputs are proved in the imported development; the
compared theorem types do not assume them.
