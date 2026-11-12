/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import PreimageFields.ArithModelDefs
public import PreimageFields.ArithModelLocalize
public import PreimageFields.ArithModelCurve
public import PreimageFields.ArithModelUniform
public import Pcf.Bounding.SchemeExtraction

/-!
# One arithmetic model (`latex/preimage-fields.tex` l.457–496), G2 of the arithmetic core

One `s ≠ 0` (so one finite `S`), chosen before `n`, with a curve model `A ⊆ C` over
`R[1/s]` and, for every `n`, a finite étale model of `Γ(Wₙ)` over `Spec A[1/t]`.

* `exists_curveModel` — the curve `V = Spec C` with `V(t)` spreads out (l.474–481).
* `exists_uniformEtaleModel` (reduced to `exists_spreadData`, open) — after enlarging `s`
  once, the self-cover of `U` and `j|_{V ∖ {a}}` spread out, giving finite étale models of all
  `Wₙ` (l.481–496).
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace PreimageFields

variable (R : Type u) {K : Type u} [CommRing R] [Field K] [Algebra R K]
  [IsDedekindDomain R] [IsFractionRing R K] [CharZero K]

/-- **The curve model** (l.474–481; Stacks `01ZM`, `01ZO`, `07RP` at ring level). For a
finitely generated `K`-domain `C` of dimension one and `t ∈ C` generating a maximal ideal,
there are `s ≠ 0` and a finitely generated `R[1/s]`-subalgebra `A ⊆ C` containing `t`, with
`C` the localization of `A` at `R[1/s] ∖ {0}` and `A/tA` finite étale over `R[1/s]`.

Proof (`exists_curveModel_aux`): `C/tC = K(θ)` is finite separable (char 0); after inverting
one `s`, `A = R[1/s][t, θ̃, generators] ⊆ C` has `A/tA ≅ R[1/s][X]/(f)` with `f` the lifted
minimal polynomial of `θ`, a standard étale algebra since `u f + v f' = 1`. -/
theorem exists_curveModel (C : Type u) [CommRing C] [IsDomain C] [Algebra K C]
    (hCd : ringKrullDim C = 1) (hCf : Algebra.FiniteType K C) (t : C)
    (hmax : (Ideal.span {t}).IsMaximal) :
    ∃ (s : R) (hs : s ≠ 0), Nonempty (CurveModel (awaySubalgebra K s hs) C t) := by
  have _ := hCd -- the dimension hypothesis is not needed
  exact exists_curveModel_aux R C hCf t hmax

/-- **One arithmetic model for all `n`** (l.481–496; Stacks `01ZM`, `01ZO`, `07RP`, `0EUU`).
Given a curve model over `R[1/s₀]`, there are `s ≠ 0` and a curve model over `R[1/s]` such
that for every `n`, `Γ(Wₙ)` has a finite étale model over `Spec A[1/t]`.

Proof (`ArithModelUniform.lean`): lift `j|_{V ∖ {a}}` to `j' : V ∖ {a} → U`
(`exists_lift_puncturedCurve`); spread out the self-cover and `j'` over one `R[1/s]`
(`exists_spreadData`, the EGA IV §8 content, open); then for every `n` the iterated base change
`𝒲ₙ₊₁ = 𝒰₁ ×_𝒰 𝒲ₙ` is finite étale over `Spec A[1/t]` with generic fibre `Wₙ`
(`exists_tower`), and `Γ(𝒲ₙ)` is the required model (`etaleModel_of_isPullback`). -/
theorem exists_uniformEtaleModel {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [Pcf.IsNormalScheme X] [IsSeparated (X ↘ Spec (.of K))]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] [QuasiCompact (X ↘ Spec (.of K))]
    (φ : X ⟶ X) [IsFinite φ] [Surjective φ] [φ.IsOver (Spec (.of K))]
    (U : X.Opens) (hφU : ⇑φ ⁻¹' U ⊆ U)
    (hét : ∀ y : X, φ y ∈ U → (φ.stalkMap y).hom.FormallyEtale)
    (C : Type u) [CommRing C] [IsDomain C] [Algebra K C]
    (hCn : IsIntegrallyClosed C) (hCd : ringKrullDim C = 1) (hCf : Algebra.FiniteType K C)
    (j : Spec (.of C) ⟶ X) (a : PrimeSpectrum C) (t : C)
    (hjK : j ≫ (X ↘ Spec (.of K)) = Spec.map (CommRingCat.ofHom (algebraMap K C)))
    (ha : a.asIdeal.IsMaximal) (hjU : ∀ v : PrimeSpectrum C, v ≠ a → j v ∈ U)
    (hat : a.asIdeal = Ideal.span {t}) (s₀ : R) (hs₀ : s₀ ≠ 0)
    (M₀ : CurveModel (awaySubalgebra K s₀ hs₀) C t) :
    ∃ (s : R) (hs : s ≠ 0) (M : CurveModel (awaySubalgebra K s hs) C t),
      ∀ n : ℕ, Nonempty (M.EtaleModel (curveWRing φ j t n)) := by
  have _ := ha -- `a` is maximal: not needed, only `a = V(t)` is used
  have hle := preimage_le_of_subset φ U hφU
  obtain ⟨j', hj'⟩ := exists_lift_puncturedCurve j U a hat hjU
  obtain ⟨s, hs, M, ⟨D⟩⟩ := exists_spreadData R φ U hle hét C hCn hCd hCf j t hjK j' hj' s₀
    hs₀ M₀
  refine ⟨s, hs, M, fun n ↦ ?_⟩
  obtain ⟨𝒲, q, -, g, -, hq, hq', -, -, hpb⟩ := exists_tower φ U hle j j' hj' D n
  exact etaleModel_of_isPullback (K := K) M φ j n q g hpb

end PreimageFields
