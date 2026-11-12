# Finite ramification of inverse-image fields

This Lean 4 project formalizes the fixed-curve proof of Theorem
`thm:ramification` in the private manuscript `latex/preimage-fields.tex`.
It uses the repository's shared `library/Pcf/` development through the
contained `pcfawd` path dependency.
The selected Palomar project path is `preimage-fields/lean`, with
`comparator.json` and `formalization.yaml` in that directory.
`source-excerpt.md` preserves the compared manuscript wording at this commit.

## Selected source map

| Manuscript claim | Compared declaration | Scope |
| --- | --- | --- |
| `thm:ramification` | `PreimageFields.thm_ramification` | One finite set of bad primes works for all `K_n(x)`. |
| `thm:ramification`, final clause | `PreimageFields.thm_ramification_infty` | Every finite subextension of `K_∞(x)` is unramified outside the same finite set. |
| `def:pcf` nonvacuity | `Pcf.Palomar.existsUnique_isNormalizationLift` | The normalization lift quantified over by PCF exists uniquely for finite dominant maps. |

The Challenge states these results using only Mathlib imports. Its
definitions are copied from `Pcf.Palomar.Statement` and
`PreimageFields.Defs`; Comparator checks the identity of every definition
in the selected statements against the Solution. The Solution imports the
existing proofs and does not import the Challenge.

## Mathematical representation

`X` is integral and separated, with a locally finite-type and
quasi-compact structure map to `Spec K`. The self-map is explicitly over
`K`; the manuscript proof uses this when it embeds residue fields over
`K` and constructs arithmetic models. `IsNormalizedPCF` counts the
forward images of codimension-one points with ramification index greater
than one on the normalization. `K_n(x)` is the compositum inside
`AlgebraicClosure K` of the images of every `K`-embedding of every
residue field above `x` under the `n`th iterate. Unramifiedness is
Mathlib's `Algebra.IsUnramifiedIn` for the integral closure of `R` in the
field. The finite set may contain ideals that are not nonzero primes;
discarding those gives the finite set in the manuscript without changing
the conclusion.

The manuscript says “positive ramification degree” where the proof uses
index greater than one. The explicit `K`-morphism and this reading are
the two source interpretation points. They are disclosed in
`formalization.yaml`. The selected formal result does not claim every
example or comparison remark in the manuscript: `ex:disconnected` and
`rem:bridy-comparison` have only partial Lean counterparts. The
characteristic-`p` counterexample is built but not compared.

## Validation

From this directory:

```sh
lake build PreimageFields PreimageFieldsChallenge PreimageFieldsSolution
lake comparator --config comparator.json
```

The normal Comparator command requires Linux namespaces. A local run with
`--inadvisably-no-sandbox` can diagnose statement mismatches on macOS, but
it is not Palomar's sandboxed verification. A full exact-commit Linux
preflight is needed before a submission is described as mechanically
verified. `AXIOMS.md` records
the permitted axiom set; `PALOMAR.md` records the informal claim and limits.
