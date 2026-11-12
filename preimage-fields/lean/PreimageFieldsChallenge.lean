/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Over
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Unramified.Locus
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.DedekindDomain.Basic

/-!
# Challenge: finite ramification of inverse-image fields

Mathlib-only statement surface for `latex/preimage-fields.tex`, Theorem
`thm:ramification`. The definitions below are copied from
`Pcf.Palomar.Statement` and `PreimageFields.Defs`; Comparator checks their
transitive identity against the Solution. The theorem says one finite set of
nonzero primes of a Dedekind domain works for every inverse-image level.

A finite surjective self-map of the variety is explicitly a `K`-morphism,
as required by the manuscript proof. PCF uses the normalized branch locus:
ramification index greater than one at a codimension-one point. The set of
all images of these points must be finite. `Kₙ(x)` is the compositum of all
`K`-conjugates of all residue fields of points over `x` under `φⁿ`.

`existsUnique_isNormalizationLift` is compared to show that the normalization
lift quantified over by PCF exists. The characteristic-p counterexample and
side examples are not selected claims.
-/

@[expose] public section

universe u v

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Pcf.Palomar

noncomputable section

/-- Stalks of a scheme are local rings. -/
scoped instance (priority := high) stalk_isLocalRing {X : Scheme.{u}} (x : X) :
    IsLocalRing (X.presheaf.stalk x) :=
  inferInstance

/-! ## Ramification and post-critical finiteness -/

/-- The ramification index `e_f(x)` of `f` at `x`: the ramification index of the maximal
ideal of `𝒪_{X,x}` over the local ring `𝒪_{Y,f(x)}` along the stalk map. At a
codimension-one point of a normal scheme this is the ramification index of the extension of
discrete valuation rings. -/
def ramificationIndexAt {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) : ℕ :=
  letI := (f.stalkMap x).hom.toAlgebra
  (IsLocalRing.maximalIdeal (X.presheaf.stalk x)).ramificationIdx (Y.presheaf.stalk (f x))

/-- The post-critical set of `f : X ⟶ X`: all points `f^[n+1](x)`, `n ≥ 0`, where `x` is a
codimension-one point at which `f` is ramified (`e_f(x) > 1`).  These are the forward images
of the branch divisors of `f`. -/
def postcriticalSet {X : Scheme.{u}} (f : X ⟶ X) : Set X :=
  {y | ∃ x : X, Order.coheight x = 1 ∧ 1 < ramificationIndexAt f x ∧
    ∃ n : ℕ, (⇑f)^[n + 1] x = y}

/-- `f` is **post-critically finite**: its post-critical set is finite, i.e. only finitely
many prime divisors are forward images of branch divisors. -/
def IsPCF {X : Scheme.{u}} (f : X ⟶ X) : Prop :=
  (postcriticalSet f).Finite

/-! ## Normalization -/

/-- The inclusion of the generic point of an integral scheme is quasi-compact. -/
instance genericInclusion_quasiCompact (X : Scheme.{u}) [IsIntegral X] :
    QuasiCompact (X.fromSpecStalk (genericPoint X)) := by
  constructor
  intro U _ _
  have : Unique (PrimeSpectrum X.functionField) := inferInstance
  exact (Set.subsingleton_of_subsingleton (α := PrimeSpectrum X.functionField)).isCompact

/-- The inclusion of the generic point of an integral scheme is quasi-separated. -/
instance genericInclusion_quasiSeparated (X : Scheme.{u}) [IsIntegral X] :
    QuasiSeparated (X.fromSpecStalk (genericPoint X)) := inferInstance

/-- The normalization `X̃` of an integral scheme `X`: Mathlib's relative normalization of `X`
in its function field (the integral closure of `𝒪_X` in `K(X)`). -/
abbrev normalization (X : Scheme.{u}) [IsIntegral X] : Scheme.{u} :=
  (X.fromSpecStalk (genericPoint X)).normalization

/-- The normalization morphism `ν : X̃ ⟶ X`. -/
abbrev normalizationMap (X : Scheme.{u}) [IsIntegral X] : normalization X ⟶ X :=
  (X.fromSpecStalk (genericPoint X)).fromNormalization

/-- The generic point of the normalization, `Spec K(X) ⟶ X̃`. -/
abbrev genericToNormalization (X : Scheme.{u}) [IsIntegral X] :
    Spec (X.presheaf.stalk (genericPoint X)) ⟶ normalization X :=
  (X.fromSpecStalk (genericPoint X)).toNormalization

/-- `g` lifts `f` to the normalization: `ν ∘ g = f ∘ ν`, and `g` maps the generic point of
`X̃` to itself through an endomorphism of `Spec K(X)`. -/
def IsNormalizationLift {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ X)
    (g : normalization X ⟶ normalization X) : Prop :=
  g ≫ normalizationMap X = normalizationMap X ≫ f ∧
    ∃ v : Spec (X.presheaf.stalk (genericPoint X)) ⟶ Spec (X.presheaf.stalk (genericPoint X)),
      genericToNormalization X ≫ g = v ≫ genericToNormalization X

/-- `f` is **PCF on the normalization**: every lift of `f` to the normalization is PCF.
(`existsUnique_isNormalizationLift` shows there is exactly one such lift.) -/
def IsNormalizedPCF {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ X) : Prop :=
  ∀ g, IsNormalizationLift f g → IsPCF g

/-- The normalization lift quantified over in normalized PCF exists uniquely. -/
theorem existsUnique_isNormalizationLift {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ X)
    [IsFinite f] [IsDominant f] :
    ∃! g : normalization X ⟶ normalization X, IsNormalizationLift f g := by
  sorry

end
end Pcf.Palomar

namespace PreimageFields

noncomputable section

variable (K : Type u) [Field K]

/-- The `K`-algebra structure on the residue field `κ(β)` of a point `β` of a scheme `X` over
`Spec K`: the ring map of the composite `Spec κ(β) → X → Spec K`. -/
@[instance_reducible]
def residueAlgebra (X : Scheme.{u}) [X.Over (Spec (.of K))] (β : X) :
    Algebra K (X.residueField β) :=
  (Spec.preimage (X.fromSpecResidueField β ≫ (X ↘ Spec (.of K)))).hom.toAlgebra

variable {X : Scheme.{u}} [X.Over (Spec (.of K))]

/-- The `K`-embeddings `κ(β) →ₐ[K] K̄` of the residue field of `β`, for the structure
`residueAlgebra`. -/
def ResidueEmbedding (β : X) : Type u :=
  letI := residueAlgebra K X β
  X.residueField β →ₐ[K] AlgebraicClosure K

/-- The image of a `K`-embedding of `κ(β)`: one `K`-conjugate of `κ(β)` inside `K̄`. -/
def ResidueEmbedding.range {β : X} (σ : ResidueEmbedding K β) :
    IntermediateField K (AlgebraicClosure K) :=
  letI := residueAlgebra K X β
  AlgHom.fieldRange (show X.residueField β →ₐ[K] AlgebraicClosure K from σ)

/-- The inverse-image field `K_n(x)` of `latex/preimage-fields.tex`, Definition
`def:preimage-fields`: inside `K̄ = AlgebraicClosure K`, the compositum of the images of all
`K`-embeddings of the residue fields `κ(β)`, `β ∈ φ⁻ⁿ(x)`. -/
def inverseImageField (φ : X ⟶ X) (x : X) (n : ℕ) :
    IntermediateField K (AlgebraicClosure K) :=
  ⨆ β : {β : X // (⇑φ)^[n] β = x}, ⨆ σ : ResidueEmbedding K β.1, σ.range

/-- The inverse-image field `K_∞(x) = ⋃ₙ K_n(x)` (`def:preimage-fields`). -/
def inverseImageFieldInfty (φ : X ⟶ X) (x : X) :
    IntermediateField K (AlgebraicClosure K) :=
  ⨆ n : ℕ, inverseImageField K φ x n

end

/-- A field `L` over `R` is **unramified outside** a set `S` of ideals of `R` if every nonzero
prime `𝔭 ∉ S` of `R` is unramified in the integral closure of `R` in `L`. -/
def IsUnramifiedOutside (R : Type u) {L : Type v} [CommRing R] [Field L] [Algebra R L]
    (S : Set (Ideal R)) : Prop :=
  ∀ 𝔭 : Ideal R, 𝔭.IsPrime → 𝔭 ≠ ⊥ → 𝔭 ∉ S →
    Algebra.IsUnramifiedIn (integralClosure R L) 𝔭

/-- Finite ramification of inverse-image fields, Theorem `thm:ramification`. -/
theorem thm_ramification (R K : Type u) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] [CharZero K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsIntegral X]
    [IsSeparated (X ↘ Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [QuasiCompact (X ↘ Spec (.of K))]
    (φ : X ⟶ X) [IsFinite φ] [Surjective φ] [φ.IsOver (Spec (.of K))]
    (hpcf : Pcf.Palomar.IsNormalizedPCF φ) (x : X) (hx : IsClosed ({x} : Set X)) :
    ∃ S : Set (Ideal R), S.Finite ∧
      ∀ n : ℕ, IsUnramifiedOutside R (L := inverseImageField K φ x n) S := by
  sorry

/-- The `K_∞(x)` clause of Theorem `thm:ramification`: every finite subextension
is unramified outside the same finite set. -/
theorem thm_ramification_infty (R K : Type u) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] [CharZero K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsIntegral X]
    [IsSeparated (X ↘ Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [QuasiCompact (X ↘ Spec (.of K))]
    (φ : X ⟶ X) [IsFinite φ] [Surjective φ] [φ.IsOver (Spec (.of K))]
    (hpcf : Pcf.Palomar.IsNormalizedPCF φ) (x : X) (hx : IsClosed ({x} : Set X)) :
    ∃ S : Set (Ideal R), S.Finite ∧
      ∀ L : IntermediateField K (AlgebraicClosure K), L ≤ inverseImageFieldInfty K φ x →
        FiniteDimensional K L → IsUnramifiedOutside R (L := L) S := by
  sorry

end PreimageFields
