/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Over
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Unramified.Locus
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Inverse-image fields and ramification outside a finite set

Definitions for `latex/preimage-fields.tex`, Definition `def:preimage-fields`
and the notion "unramified outside `S`" used in Theorem `thm:ramification`.
The design is recorded in `ai/2026-11-10-lean-formalization-loop/design.md`.

* `residueAlgebra K X β` : the `K`-algebra structure on the residue field `κ(β)` of a point of a
  scheme `X` over `Spec K`. It is a `def`, used through `letI`, not a global instance.
* `inverseImageField K φ x n` : the field `K_n(x) ⊆ K̄`, the compositum of the images of all
  `K`-embeddings `κ(β) → K̄` with `β ∈ φ⁻ⁿ(x)`. This is the compositum of all `K`-conjugates of
  the fields `κ(β)` in the source, with no choice of embedding.
* `inverseImageFieldInfty K φ x` : `K_∞(x) = ⋃ₙ K_n(x)`.
* `IsUnramifiedOutside R S` : every nonzero prime of `R` outside `S` is unramified in the
  integral closure of `R` in `L` (Mathlib's `Algebra.IsUnramifiedIn`: formally unramified at
  every prime above, i.e. ramification index one and separable residue extension, Stacks 09E9).
-/

@[expose] public section

universe u v

open CategoryTheory AlgebraicGeometry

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

/-- Every `K`-embedding of the residue field of a point of `φ⁻ⁿ(x)` lands in `K_n(x)`. -/
theorem range_le_inverseImageField (φ : X ⟶ X) (x : X) (n : ℕ) {β : X}
    (hβ : (⇑φ)^[n] β = x) (σ : ResidueEmbedding K β) :
    σ.range ≤ inverseImageField K φ x n :=
  le_trans (le_iSup (fun σ' : ResidueEmbedding K β ↦ σ'.range) σ)
    (le_iSup (fun β' : {β : X // (⇑φ)^[n] β = x} ↦
      ⨆ σ : ResidueEmbedding K β'.1, σ.range) ⟨β, hβ⟩)

theorem inverseImageField_le_infty (φ : X ⟶ X) (x : X) (n : ℕ) :
    inverseImageField K φ x n ≤ inverseImageFieldInfty K φ x :=
  le_iSup (fun m ↦ inverseImageField K φ x m) n

end

/-- A field `L` over `R` is **unramified outside** a set `S` of ideals of `R` if every nonzero
prime `𝔭 ∉ S` of `R` is unramified in the integral closure of `R` in `L`. -/
def IsUnramifiedOutside (R : Type u) {L : Type v} [CommRing R] [Field L] [Algebra R L]
    (S : Set (Ideal R)) : Prop :=
  ∀ 𝔭 : Ideal R, 𝔭.IsPrime → 𝔭 ≠ ⊥ → 𝔭 ∉ S →
    Algebra.IsUnramifiedIn (integralClosure R L) 𝔭

theorem IsUnramifiedOutside.mono {R : Type u} {L : Type v} [CommRing R] [Field L] [Algebra R L]
    {S T : Set (Ideal R)} (hST : S ⊆ T) (h : IsUnramifiedOutside R (L := L) S) :
    IsUnramifiedOutside R (L := L) T :=
  fun 𝔭 hp h0 hT ↦ h 𝔭 hp h0 (fun hS ↦ hT (hST hS))

/-- Being unramified over a prime `𝔭` is invariant under `R`-algebra isomorphisms. -/
theorem isUnramifiedIn_of_algEquiv {R A A' : Type*} [CommRing R] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra R A'] (e : A ≃ₐ[R] A') {𝔭 : Ideal R}
    (h : Algebra.IsUnramifiedIn A 𝔭) : Algebra.IsUnramifiedIn A' 𝔭 := by
  intro P hP hlo
  let Q : Ideal A := P.comap e.toAlgHom
  have hQP : Q = P.comap e.toAlgHom := rfl
  have hQlo : Q.LiesOver 𝔭 := ⟨by
    rw [hlo.over, Ideal.under, Ideal.under, hQP]
    ext r
    simp [Ideal.mem_comap]⟩
  have hQ := h Q inferInstance hQlo
  have hbij : Function.Bijective (Localization.localAlgHom Q P e.toAlgHom hQP) :=
    (Localization.localRingEquiv Q P e.toRingEquiv hQP).bijective
  exact Algebra.FormallyUnramified.of_equiv (AlgEquiv.ofBijective _ hbij)

/-- Being unramified outside `S` is invariant under `R`-algebra isomorphisms of fields. -/
theorem IsUnramifiedOutside.of_algEquiv {R : Type u} {L L' : Type v} [CommRing R] [Field L]
    [Field L'] [Algebra R L] [Algebra R L'] (e : L ≃ₐ[R] L') {S : Set (Ideal R)}
    (h : IsUnramifiedOutside R (L := L) S) : IsUnramifiedOutside R (L := L') S :=
  fun 𝔭 hp h0 hS ↦ isUnramifiedIn_of_algEquiv e.mapIntegralClosure (h 𝔭 hp h0 hS)

end PreimageFields
