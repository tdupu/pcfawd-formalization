# Palomar claim manifest: inverse-image-field ramification

Prepared in `pcfawd-formalization` for a future Palomar submission.
This is a package, not a submission or registration. The selected
project path is `preimage-fields/lean`, the Comparator path is
`preimage-fields/lean/comparator.json`, and the metadata path is
`preimage-fields/lean/formalization.yaml`. The public commit and Linux
preflight receipt will be recorded after verification.

The manuscript snapshot reviewed here is `latex/preimage-fields.tex`,
SHA-256 `51e8226ddb14855bc171dcf4528768f90cc41c15fc74c6290fbf97263234c5ad` (working copy, 2026-11-12). The types below are
verbatim `#check @...` output from Lean 4.35.0 in this project. All
three Solution declarations print the transitive axioms
`[propext, Classical.choice, Quot.sound]`.

## Entry 1: finite ramification at every level

**Declaration:** `PreimageFields.thm_ramification`.

```lean
PreimageFields.thm_ramification : ∀ (R K : Type u_1) [inst : CommRing R] [IsDedekindDomain R] [inst_2 : Field K]
  [inst_3 : Algebra R K] [IsFractionRing R K] [CharZero K] (X : AlgebraicGeometry.Scheme)
  [inst_6 : X.Over (AlgebraicGeometry.Spec ↧K)] [inst_7 : AlgebraicGeometry.IsIntegral X]
  [AlgebraicGeometry.IsSeparated (X ↘ AlgebraicGeometry.Spec ↧K)]
  [AlgebraicGeometry.LocallyOfFiniteType (X ↘ AlgebraicGeometry.Spec ↧K)]
  [AlgebraicGeometry.QuasiCompact (X ↘ AlgebraicGeometry.Spec ↧K)] (φ : X ⟶ X) [AlgebraicGeometry.IsFinite φ]
  [AlgebraicGeometry.Surjective φ] [AlgebraicGeometry.Scheme.Hom.IsOver φ (AlgebraicGeometry.Spec ↧K)],
  Pcf.Palomar.IsNormalizedPCF φ →
    ∀ (x : ↥X), IsClosed {x} → ∃ S, S.Finite ∧ ∀ (n : ℕ), PreimageFields.IsUnramifiedOutside R S
```

**Informal claim from the type.** For a Dedekind domain `R` with
characteristic-zero fraction field `K`, an integral separated finite-type
scheme `X` over `K`, a finite surjective `K`-endomorphism `φ` that is PCF
on its normalization, and a closed point `x`, a single finite set `S` of
ideals of `R` makes every `K_n(x)` unramified at each nonzero prime outside
`S`. Discarding nonprime and zero ideals from `S` yields the source's
finite set of nonzero primes.

**Does not claim.** The theorem does not cover characteristic `p`, maps
that are not over `K`, or arbitrary points rather than closed points. It
does not assert that every labelled example in the manuscript is formalized.
The manuscript's phrase “positive ramification degree” is read as index
strictly greater than one.

## Entry 2: the infinite inverse-image field

**Declaration:** `PreimageFields.thm_ramification_infty`.

```lean
PreimageFields.thm_ramification_infty : ∀ (R K : Type u_1) [inst : CommRing R] [IsDedekindDomain R] [inst_2 : Field K]
  [inst_3 : Algebra R K] [IsFractionRing R K] [CharZero K] (X : AlgebraicGeometry.Scheme)
  [inst_6 : X.Over (AlgebraicGeometry.Spec ↧K)] [inst_7 : AlgebraicGeometry.IsIntegral X]
  [AlgebraicGeometry.IsSeparated (X ↘ AlgebraicGeometry.Spec ↧K)]
  [AlgebraicGeometry.LocallyOfFiniteType (X ↘ AlgebraicGeometry.Spec ↧K)]
  [AlgebraicGeometry.QuasiCompact (X ↘ AlgebraicGeometry.Spec ↧K)] (φ : X ⟶ X) [AlgebraicGeometry.IsFinite φ]
  [AlgebraicGeometry.Surjective φ] [AlgebraicGeometry.Scheme.Hom.IsOver φ (AlgebraicGeometry.Spec ↧K)],
  Pcf.Palomar.IsNormalizedPCF φ →
    ∀ (x : ↥X),
      IsClosed {x} →
        ∃ S,
          S.Finite ∧
            ∀ L ≤ PreimageFields.inverseImageFieldInfty K φ x,
              FiniteDimensional K ↥L → PreimageFields.IsUnramifiedOutside R S
```

**Informal claim from the type.** Under the same hypotheses, one finite
set of ideals works for every intermediate field `L` of `K_∞(x)/K` that
is finite-dimensional over `K`. Thus `K_∞(x)` is finitely ramified under
the manuscript's definition of ramification in an infinite extension.

**Does not claim.** It does not assert that `K_∞(x)/K` itself is finite,
or that an arbitrary infinite subextension is unramified in a stronger
integral-closure sense.

## Entry 3: normalization-lift nonvacuity

**Declaration:** `Pcf.Palomar.existsUnique_isNormalizationLift`.

```lean
@Pcf.Palomar.existsUnique_isNormalizationLift : ∀ {X : AlgebraicGeometry.Scheme} [inst : AlgebraicGeometry.IsIntegral X]
  (f : X ⟶ X) [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.IsDominant f], ∃! g, Pcf.Palomar.IsNormalizationLift f g
```

**Informal claim from the type.** Every finite dominant endomorphism of
an integral scheme has exactly one lift to Mathlib's normalization in
its function field, in the stated `IsNormalizationLift` sense. Therefore
the universal quantifier over such lifts in `IsNormalizedPCF` is populated.

**Does not claim.** The selected statement does not prove existence of
normalization lifts for arbitrary non-dominant maps; the main theorem's
finite surjective map is dominant. It is a nonvacuity companion, not a
separate arithmetic ramification result.

## Source alignment and scope

The source theorem is `thm:ramification` in `latex/preimage-fields.tex`.
Its proof uses `φ` over `K` when taking `K`-embeddings of residue fields
and spreading out the map over `R`; the Lean theorem makes this explicit.
The source PCF definition uses the normalized branch locus and finiteness
of its irreducible components. The Lean representation takes the
codimension-one generic points with ramification index greater than one,
then requires finiteness of their forward images on the normalization.
These are the source's divisorial data under the intended reading.
The main theorem and `K_∞` clause are selected; the characteristic-`p`
example is built but not selected. `ex:disconnected` and
`rem:bridy-comparison` remain partial.

The Challenge imports only Mathlib and repeats the load-bearing definitions.
The Solution imports the existing proof. The local Comparator comparison
and any eventual exact-commit Linux preflight are recorded separately in
`validation.md`. No Palomar verification result is claimed by this manifest.
