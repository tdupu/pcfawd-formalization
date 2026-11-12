/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import PreimageFields.ArithModelLocalize
public import PreimageFields.SpreadCoverDescent
public import PreimageFields.SpreadCoverEtale
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Spreading out the self-cover of `U` (`latex/preimage-fields.tex` l.461–473)

The scheme-level content of "One arithmetic model" that is absent from Mathlib: the
object-level part of EGA IV §8 (`Spec K = lim Spec R[1/s]`).

* `exists_spreadCover` (proved) — the finite étale self-cover
  `φ| : φ⁻¹(U) → U` and the inclusion `φ⁻¹(U) ⊆ U` spread out over some `R[1/s]`
  (Stacks `01ZM`, `01ZO`, `07RP`; the descent results are in `SpreadCoverDescent`).
* `isPullback_of_spreadCover` — from the two generic-fibre squares, `φ⁻¹(U) = 𝒰₁ ×_𝒰 U`.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace PreimageFields

variable {R : Type u} {K : Type u} [CommRing R] [Field K] [Algebra R K]
  [IsDedekindDomain R] [IsFractionRing R K]

/-- `Spec K → Spec R[1/s]`, the generic point of `Spec R[1/s]`. -/
noncomputable abbrev specAwayGeneric (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    (s : R) (hs : s ≠ 0) : Spec (.of K) ⟶ Spec (.of (awaySubalgebra K s hs)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (awaySubalgebra K s hs) K))

variable (R) in
/-- **Spreading out the self-cover of `U`** (l.461–473; Stacks `01ZM`, `01ZO`, `07RP`).
Let `X` be separated of finite type over `K = Frac R`, `φ : X → X` a finite `K`-morphism and
`U ⊆ X` open with `φ⁻¹(U) ⊆ U` and `φ` étale at every point of `φ⁻¹(U)`. Then there are
`s ≠ 0` and schemes `𝒰, 𝒰₁` with `𝒰` locally of finite presentation over `Spec R[1/s]`,
a finite étale `Φ : 𝒰₁ → 𝒰`, a morphism `ι₁ : 𝒰₁ → 𝒰`, and `u : U → 𝒰`,
`u₁ : φ⁻¹(U) → 𝒰₁` exhibiting `U = 𝒰 ×_{R[1/s]} K` and `φ⁻¹(U) = 𝒰₁ ×_{R[1/s]} K`, with
`Φ` and `ι₁` restricting to `φ|` and to the inclusion on generic fibres.

Proof. `U` and `φ⁻¹(U)` are quasi-compact and locally of finite type over `K`, so they have
models `𝒰`, `𝒰₁` over some common `R[1/s]` (`exists_spreadModel`, Stacks `01ZM`: affine models
glued one chart at a time). The `K`-morphisms `φ|` and `φ⁻¹(U) ⊆ U` spread out after enlarging
`s` (`SpreadModel.exists_hom`, Mathlib's Stacks `01ZC`), and the extension of the finite étale
`φ|` (`etale_morphismRestrict`) is finite étale after enlarging `s` once more
(`SpreadModel.exists_isFinite_etale`, Stacks `01ZO`, `07RP`). -/
@[stacks 01ZM "with `01ZO` and `07RP`, for the self-cover `φ⁻¹(U) → U`"]
theorem exists_spreadCover {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsSeparated (X ↘ Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [QuasiCompact (X ↘ Spec (.of K))]
    (φ : X ⟶ X) [IsFinite φ] [φ.IsOver (Spec (.of K))]
    (U : X.Opens) (hle : φ ⁻¹ᵁ U ≤ U)
    (hét : ∀ y : X, φ y ∈ U → (φ.stalkMap y).hom.FormallyEtale) :
    ∃ (s : R) (hs : s ≠ 0) (𝒰 𝒰₁ : Scheme.{u})
      (p : 𝒰 ⟶ Spec (.of (awaySubalgebra K s hs))) (Φ ι₁ : 𝒰₁ ⟶ 𝒰) (u : U.toScheme ⟶ 𝒰)
      (u₁ : (φ ⁻¹ᵁ U).toScheme ⟶ 𝒰₁),
      LocallyOfFinitePresentation p ∧ IsFinite Φ ∧ Etale Φ ∧
      IsPullback u (U.ι ≫ X ↘ Spec (.of K)) p (specAwayGeneric K s hs) ∧
      IsPullback u₁ ((φ ⁻¹ᵁ U).ι ≫ X ↘ Spec (.of K)) (Φ ≫ p) (specAwayGeneric K s hs) ∧
      u₁ ≫ Φ = φ ∣_ U ≫ u ∧ u₁ ≫ ι₁ = X.homOfLE hle ≫ u := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  -- the generic fibres `U → Spec K`, `φ⁻¹(U) → Spec K`, and the two maps between them
  let qU := U.ι ≫ X ↘ Spec (.of K)
  let q₁ := (φ ⁻¹ᵁ U).ι ≫ X ↘ Spec (.of K)
  have hφq : φ ∣_ U ≫ qU = q₁ := by
    simp only [qU, q₁, morphismRestrict_ι_assoc, comp_over φ]
  have hιq : X.homOfLE hle ≫ qU = q₁ := by
    simp only [qU, q₁, Scheme.homOfLE_ι_assoc]
  have : Etale (φ ∣_ U) := etale_morphismRestrict φ U hét
  -- models of `U` and `φ⁻¹(U)` over a common `R[1/s]` (`01ZM`)
  obtain ⟨s₁, hs₁, ⟨M⟩⟩ := exists_spreadModel R qU
  obtain ⟨s₂, hs₂, ⟨M₁⟩⟩ := exists_spreadModel R q₁
  have h12 : s₁ * s₂ ≠ 0 := mul_ne_zero hs₁ hs₂
  let A := M.baseChange s₂ h12
  let A₁ := (M₁.baseChange s₁ (mul_ne_zero hs₂ hs₁)).cast h12 (mul_comm _ _)
  -- `φ|` spreads out (`01ZC`)
  obtain ⟨r, hr, F, hFp, hFy⟩ := SpreadModel.exists_hom A₁ A (φ ∣_ U) hφq
  let B := A.baseChange r hr
  let B₁ := A₁.baseChange r hr
  -- the inclusion spreads out (`01ZC`)
  obtain ⟨r', hr', G, hGp, hGy⟩ := SpreadModel.exists_hom B₁ B (X.homOfLE hle) hιq
  let F' := SpreadModel.baseChangeHom F hFp r' hr'
  have hF'p := SpreadModel.baseChangeHom_p F hFp r' hr'
  have hF'y := SpreadModel.baseChangeHom_comm F hFp r' hr' (φ ∣_ U) hφq hFy
  -- `φ|` spreads out to a finite étale morphism (`01ZO`, `07RP`)
  obtain ⟨r'', hr'', hfin, het⟩ :=
    SpreadModel.exists_isFinite_etale F' hF'p (φ ∣_ U) hφq hF'y
  let D := (B.baseChange r' hr').baseChange r'' hr''
  let D₁ := (B₁.baseChange r' hr').baseChange r'' hr''
  let Φ : D₁.obj ⟶ D.obj := SpreadModel.baseChangeHom F' hF'p r'' hr''
  let ι₁ : D₁.obj ⟶ D.obj := SpreadModel.baseChangeHom G hGp r'' hr''
  refine ⟨_, hr'', D.obj, D₁.obj, D.p, Φ, ι₁, D.y, D₁.y, inferInstance, hfin, het,
    D.isPullback, ?_, SpreadModel.baseChangeHom_comm F' hF'p r'' hr'' (φ ∣_ U) hφq hF'y,
    SpreadModel.baseChangeHom_comm G hGp r'' hr'' (X.homOfLE hle) hιq hGy⟩
  rw [SpreadModel.baseChangeHom_p]
  exact D₁.isPullback

/-- **`φ⁻¹(U) = 𝒰₁ ×_{Φ,𝒰,u} U`** (l.471–473), from the generic-fibre squares of `𝒰` and
`𝒰₁` (pasting: both sides are `𝒰₁ ×_{R[1/s]} K`). -/
theorem isPullback_of_spreadCover {X S T : Scheme.{u}} [X.Over T] (φ : X ⟶ X) [φ.IsOver T]
    (U : X.Opens) {𝒰 𝒰₁ : Scheme.{u}} (p : 𝒰 ⟶ S) (Φ : 𝒰₁ ⟶ 𝒰) (g : T ⟶ S)
    (u : U.toScheme ⟶ 𝒰) (u₁ : (φ ⁻¹ᵁ U).toScheme ⟶ 𝒰₁)
    (h : IsPullback u (U.ι ≫ X ↘ T) p g)
    (h₁ : IsPullback u₁ ((φ ⁻¹ᵁ U).ι ≫ X ↘ T) (Φ ≫ p) g)
    (hc : u₁ ≫ Φ = φ ∣_ U ≫ u) :
    IsPullback u₁ (φ ∣_ U) Φ u := by
  refine IsPullback.of_bot ?_ hc h
  have e : (φ ⁻¹ᵁ U).ι ≫ X ↘ T = φ ∣_ U ≫ U.ι ≫ X ↘ T := by
    rw [morphismRestrict_ι_assoc, comp_over φ T]
  rwa [e] at h₁

end PreimageFields
