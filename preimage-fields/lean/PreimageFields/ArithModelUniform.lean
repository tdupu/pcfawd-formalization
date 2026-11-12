/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import PreimageFields.ArithModelDefs
public import PreimageFields.ArithModelLocalize
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.RingTheory.Localization.BaseChange
public import Pcf.Bounding.SchemeExtraction
public import PreimageFields.SpreadLimit
public import PreimageFields.SpreadCurve
public import PreimageFields.SpreadCover

/-!
# Uniform finite étale models of all `Wₙ` (`latex/preimage-fields.tex` l.481–496)

Helpers for `exists_uniformEtaleModel`. The source spreads out, over one `R[1/s]`, the finite
étale self-cover `φ : φ⁻¹(U) → U` and `j|_{V ∖ {a}}`, and then obtains the model of `Wₙ` as the
`n`-fold iterated base change `𝒰ₙ ×_𝒰 (𝒱 ∖ 𝒟)`. Here:

* `SpreadData φ U hle j' M` — spread-out data over `O` (`M` a curve model over `O`): a finite
  étale `Φ : 𝒰₁ → 𝒰`, a second map `ι₁ : 𝒰₁ → 𝒰` (the inclusion `𝒰₁ ⊆ 𝒰`), maps
  `u : U → 𝒰`, `u₁ : φ⁻¹(U) → 𝒰₁` exhibiting `φ⁻¹(U) = 𝒰₁ ×_{Φ,𝒰,u} U` (the generic-fibre
  statement, in the only form used below), and `ψ : Spec A[1/t] → 𝒰` extending `j|_{V ∖ {a}}`.
* `exists_spreadData` (proved) — the EGA IV §8 spreading out (l.461–481).
* `exists_lift_puncturedCurve` — `j(V ∖ {a}) ⊆ U` gives `j' : V ∖ {a} → U` (l.451–455).
* `CurveModel.isPushout_punctured` — `C[1/t] = A[1/t] ⊗_O K` (generic fibre of `𝒱 ∖ 𝒟`).
* `exists_tower` — for every `n`, a finite étale `𝒲ₙ → Spec A[1/t]` whose base change along
  `Spec C[1/t] → Spec A[1/t]` is `Wₙ` (l.483–496: `𝒲ₙ₊₁ = 𝒰₁ ×_𝒰 𝒲ₙ`, by induction, with
  `Wₙ → X` landing in `U`).
* `etaleModel_of_isPullback` — such a `𝒲ₙ` gives `M.EtaleModel Γ(Wₙ)` (affine, ring level).
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace PreimageFields

variable {O K C : Type u} [CommRing O] [Field K] [CommRing C] [Algebra O K] [Algebra K C]
  [Algebra O C] [IsScalarTower O K C] {t : C}

theorem CurveModel.isLocalization_away (M : CurveModel O C t) :
    IsLocalization.Away (algebraMap M.A C M.t') (Localization.Away t) :=
  inferInstanceAs (IsLocalization.Away t (Localization.Away t))

/-- The map `A[1/t] → C[1/t]` of a curve model, `Spec C[1/t] = V ∖ {a} → 𝒱 ∖ 𝒟`. -/
noncomputable def CurveModel.puncturedMap (M : CurveModel O C t) :
    Localization.Away M.t' →+* Localization.Away t :=
  haveI := M.isLocalization_away
  IsLocalization.Away.map _ _ (algebraMap M.A C) M.t'

/-- `V ∖ {a} → 𝒱 ∖ 𝒟`. -/
noncomputable abbrev CurveModel.puncturedHom (M : CurveModel O C t) :
    Spec (.of (Localization.Away t)) ⟶ Spec (.of (Localization.Away M.t')) :=
  Spec.map (CommRingCat.ofHom M.puncturedMap)

variable {X : Scheme.{u}}

/-- **The spread-out self-cover and curve** (l.471–481), in the form used by `exists_tower`. -/
structure SpreadData (φ : X ⟶ X) (U : X.Opens) (hle : φ ⁻¹ᵁ U ≤ U)
    (j' : Spec (.of (Localization.Away t)) ⟶ U.toScheme) (M : CurveModel O C t) where
  /-- `𝒰`, a model of `U`. -/
  𝒰 : Scheme.{u}
  /-- `𝒰₁`, a model of `φ⁻¹(U)`. -/
  𝒰₁ : Scheme.{u}
  /-- `Φ : 𝒰₁ → 𝒰`, a model of `φ|_{φ⁻¹(U)}`. -/
  Φ : 𝒰₁ ⟶ 𝒰
  /-- `𝒰₁ → 𝒰`, a model of the inclusion `φ⁻¹(U) ⊆ U`. -/
  ι₁ : 𝒰₁ ⟶ 𝒰
  isFinite : IsFinite Φ
  etale : Etale Φ
  /-- `U → 𝒰`. -/
  u : U.toScheme ⟶ 𝒰
  /-- `φ⁻¹(U) → 𝒰₁`. -/
  u₁ : (φ ⁻¹ᵁ U).toScheme ⟶ 𝒰₁
  /-- `φ⁻¹(U) = 𝒰₁ ×_{Φ, 𝒰, u} U`. -/
  isPullback : IsPullback u₁ (φ ∣_ U) Φ u
  comm_ι : u₁ ≫ ι₁ = X.homOfLE hle ≫ u
  /-- `𝒱 ∖ 𝒟 → 𝒰`, a model of `j|_{V ∖ {a}}`. -/
  ψ : Spec (.of (Localization.Away M.t')) ⟶ 𝒰
  comm_ψ : M.puncturedHom ≫ ψ = j' ≫ u

end PreimageFields

namespace PreimageFields

variable {O K C : Type u} [CommRing O] [Field K] [CommRing C] [Algebra O K] [Algebra K C]
  [Algebra O C] [IsScalarTower O K C] {t : C} {X : Scheme.{u}}

/-- `φ⁻¹(U) ⊆ U` as opens. -/
theorem preimage_le_of_subset (φ : X ⟶ X) (U : X.Opens) (hφU : ⇑φ ⁻¹' U ⊆ U) :
    φ ⁻¹ᵁ U ≤ U := fun _ hx ↦ hφU hx

/-- A point of `Spec C[1/t]` lies over a prime `≠ a = V(t)` of `C`. -/
theorem puncturedCurve_ne (a : PrimeSpectrum C) (hat : a.asIdeal = Ideal.span {t})
    (x : Spec (.of (Localization.Away t))) : puncturedCurve t x ≠ a := by
  intro h
  have ht : t ∈ (puncturedCurve t x).asIdeal := h ▸ hat ▸ Ideal.mem_span_singleton_self t
  rw [puncturedCurve, Spec.map_apply] at ht
  change algebraMap C (Localization.Away t) t ∈ x.asIdeal at ht
  exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ht
    (IsLocalization.Away.algebraMap_isUnit t))

/-- `j(V ∖ {a}) ⊆ U` (l.451): the lift `j' : V ∖ {a} → U` of `j`. -/
theorem exists_lift_puncturedCurve (j : Spec (.of C) ⟶ X) (U : X.Opens) (a : PrimeSpectrum C)
    (hat : a.asIdeal = Ideal.span {t}) (hjU : ∀ v : PrimeSpectrum C, v ≠ a → j v ∈ U) :
    ∃ j' : Spec (.of (Localization.Away t)) ⟶ U.toScheme, j' ≫ U.ι = puncturedCurve t ≫ j := by
  refine ⟨IsOpenImmersion.lift U.ι (puncturedCurve t ≫ j) ?_, IsOpenImmersion.lift_fac _ _ _⟩
  rintro _ ⟨x, rfl⟩
  rw [Scheme.Opens.range_ι]
  exact hjU _ (puncturedCurve_ne a hat x)

/-- **The models `𝒲ₙ`** (l.483–496). Given the spread-out data, for every `n` there is a finite
étale `q : 𝒲ₙ → Spec A[1/t]` with `Wₙ = 𝒲ₙ ×_{Spec A[1/t]} Spec C[1/t]`, together with
`Wₙ → U` lifting `Wₙ → X` and `𝒲ₙ → 𝒰` over it. Induction: `𝒲ₙ₊₁ = 𝒰₁ ×_{Φ,𝒰} 𝒲ₙ`, using
`Wₙ₊₁ = X ×_{φ,X} Wₙ = φ⁻¹(U) ×_U Wₙ` and `φ⁻¹(U) = 𝒰₁ ×_𝒰 U` (pasting of pullbacks). -/
theorem exists_tower (φ : X ⟶ X) (U : X.Opens) (hle : φ ⁻¹ᵁ U ≤ U) (j : Spec (.of C) ⟶ X)
    (j' : Spec (.of (Localization.Away t)) ⟶ U.toScheme) (hj' : j' ≫ U.ι = puncturedCurve t ≫ j)
    {M : CurveModel O C t} (D : SpreadData φ U hle j' M) (n : ℕ) :
    ∃ (𝒲 : Scheme.{u}) (q : 𝒲 ⟶ Spec (.of (Localization.Away M.t'))) (pr : 𝒲 ⟶ D.𝒰)
      (g : pullback (iterHom φ n) (puncturedCurve t ≫ j) ⟶ 𝒲)
      (w : pullback (iterHom φ n) (puncturedCurve t ≫ j) ⟶ U.toScheme),
      IsFinite q ∧ Etale q ∧ w ≫ U.ι = pullback.fst _ _ ∧ g ≫ pr = w ≫ D.u ∧
      IsPullback g (pullback.snd _ _) q M.puncturedHom := by
  have := D.isFinite
  have := D.etale
  induction n with
  | zero =>
    have : IsIso (iterHom φ 0) := by dsimp [iterHom]; infer_instance
    refine ⟨_, 𝟙 _, D.ψ, pullback.snd _ _ ≫ M.puncturedHom, pullback.snd _ _ ≫ j',
      inferInstance, inferInstance, ?_, ?_, ?_⟩
    · rw [Category.assoc, hj', ← pullback.condition]
      exact Category.comp_id _
    · rw [Category.assoc, D.comm_ψ, Category.assoc]
    · exact IsPullback.of_vert_isIso ⟨by rw [Category.comp_id]⟩
  | succ n ih =>
    obtain ⟨𝒲, q, pr, g, w, hq, hq', hw, hgpr, hpb⟩ := ih
    -- `Wₙ₊₁ → Wₙ`
    let π : pullback (iterHom φ (n + 1)) (puncturedCurve t ≫ j) ⟶
        pullback (iterHom φ n) (puncturedCurve t ≫ j) :=
      pullback.lift (pullback.fst _ _ ≫ φ) (pullback.snd _ _) (by
        rw [Category.assoc, ← pullback.condition]; rfl)
    have hπs : π ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
    have hπf : π ≫ pullback.fst _ _ = pullback.fst _ _ ≫ φ := pullback.lift_fst _ _ _
    -- `Wₙ₊₁ = X ×_{φ, X} Wₙ`
    have A0 : IsPullback π (pullback.fst _ _) (pullback.fst _ _) φ := by
      refine IsPullback.of_right ?_ hπf (IsPullback.of_hasPullback _ _).flip
      rw [hπs]
      exact (IsPullback.of_hasPullback (iterHom φ (n + 1)) _).flip
    -- `Wₙ₊₁ = φ⁻¹(U) ×_U Wₙ`
    have B0 := isPullback_morphismRestrict φ U
    have A0' : IsPullback π (pullback.fst _ _) (w ≫ U.ι) φ := hw ▸ A0
    have A := IsPullback.of_bot' A0' B0
    set w' := B0.lift (π ≫ w) (pullback.fst _ _) (by rw [Category.assoc, A0'.w])
    have hw'ι : w' ≫ (φ ⁻¹ᵁ U).ι = pullback.fst _ _ := B0.lift_snd _ _ _
    -- `Wₙ₊₁ = 𝒰₁ ×_{Φ, 𝒰} Wₙ`
    have AB := A.flip.paste_horiz D.isPullback
    rw [← hgpr] at AB
    have P := IsPullback.of_hasPullback D.Φ pr
    have S1 := IsPullback.of_right' AB P
    refine ⟨pullback D.Φ pr, pullback.snd _ _ ≫ q, pullback.fst _ _ ≫ D.ι₁,
      P.lift (w' ≫ D.u₁) (π ≫ g) (by rw [AB.w, Category.assoc]), w' ≫ X.homOfLE hle,
      inferInstance, inferInstance, ?_, ?_, ?_⟩
    · rw [Category.assoc, Scheme.homOfLE_ι, hw'ι]
    · rw [← Category.assoc, P.lift_fst, Category.assoc, D.comm_ι, Category.assoc]
    · have := S1.paste_vert hpb
      rwa [hπs] at this

/-- `A[1/t] ∘ (A → A[1/t]) = (C → C[1/t]) ∘ (A → C)`. -/
theorem CurveModel.puncturedMap_comp (M : CurveModel O C t) :
    M.puncturedMap.comp (algebraMap M.A (Localization.Away M.t')) =
      (algebraMap C (Localization.Away t)).comp (algebraMap M.A C) := by
  have := M.isLocalization_away
  ext x
  simp only [RingHom.comp_apply, CurveModel.puncturedMap, IsLocalization.Away.map]
  exact IsLocalization.map_eq _ _

/-- **The generic fibre of `𝒱 ∖ 𝒟`** (l.474–481): `C[1/t] = A[1/t] ⊗_O K`, as a pushout of
rings. From `C = A ⊗_O K` (`M.isLocalization`) and `C[1/t] = C ⊗_A A[1/t]`. -/
theorem CurveModel.isPushout_punctured [IsFractionRing O K] (M : CurveModel O C t) :
    IsPushout (CommRingCat.ofHom (algebraMap O K))
      (CommRingCat.ofHom ((algebraMap M.A (Localization.Away M.t')).comp (algebraMap O M.A)))
      (CommRingCat.ofHom ((algebraMap C (Localization.Away t)).comp (algebraMap K C)))
      (CommRingCat.ofHom M.puncturedMap) := by
  have : Algebra.IsPushout O M.A K C :=
    (Algebra.isLocalization_iff_isPushout (nonZeroDivisors O) K).mp M.isLocalization
  have Q1 := CommRingCat.isPushout_of_isPushout O M.A K C
  let A' := Localization.Away M.t'
  let D := Localization.Away t
  let _ : Algebra A' D := M.puncturedMap.toAlgebra
  have : IsScalarTower M.A A' D := IsScalarTower.of_algebraMap_eq' M.puncturedMap_comp.symm
  have : IsLocalization (Algebra.algebraMapSubmonoid C (Submonoid.powers M.t')) D := by
    rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers]
    exact inferInstanceAs (IsLocalization (Submonoid.powers t) D)
  have : Algebra.IsPushout M.A C A' D :=
    (Algebra.isLocalization_iff_isPushout (Submonoid.powers M.t') A').mp this
  have Q2 := CommRingCat.isPushout_of_isPushout M.A C A' D
  exact (Q1.paste_horiz Q2.flip).flip

/-- **From a finite étale `𝒲ₙ` with generic fibre `Wₙ` to `M.EtaleModel Γ(Wₙ)`** (l.494–496):
`𝒲ₙ` is affine (finite over the affine `Spec A[1/t]`); take `F = Γ(𝒲ₙ)`. Finiteness and
étaleness are those of `q` on global sections; `Γ(Wₙ) = F ⊗_{A[1/t]} C[1/t] = F ⊗_O K`
(`isPushout_appTop_of_isPullback`, `isPushout_punctured`) is the localization of `F` at
`O ∖ {0}` (`Algebra.isLocalization_iff_isPushout`). -/
theorem etaleModel_of_isPullback [IsFractionRing O K] (M : CurveModel O C t) (φ : X ⟶ X)
    (j : Spec (.of C) ⟶ X) (n : ℕ) {𝒲 : Scheme.{u}}
    (q : 𝒲 ⟶ Spec (.of (Localization.Away M.t'))) [IsFinite q] [Etale q]
    (g : pullback (iterHom φ n) (puncturedCurve t ≫ j) ⟶ 𝒲)
    (h : IsPullback g (pullback.snd _ _) q M.puncturedHom) :
    Nonempty (M.EtaleModel (curveWRing φ j t n)) := by
  have : IsAffine 𝒲 := isAffine_of_isAffineHom q
  have : IsAffine (pullback (iterHom φ n) (puncturedCurve t ≫ j)) := .of_isPullback h
  let A' := Localization.Away M.t'
  let e := (Scheme.ΓSpecIso (.of A')).commRingCatIsoToRingEquiv
  let α : A' →+* Γ(𝒲, ⊤) := ((Scheme.ΓSpecIso (.of A')).inv ≫ q.appTop).hom
  have hαf : α.Finite := RingHom.Finite.comp (q.finite_app ⊤ (isAffineOpen_top _))
    (RingHom.Finite.of_surjective _ e.symm.surjective)
  have hαe : α.Etale := RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.of_bijective e.symm.bijective)
    ((HasRingHomProperty.iff_of_isAffine (P := @Etale)).mp inferInstance)
  let D' := Localization.Away t
  let W := pullback (iterHom φ n) (puncturedCurve t ≫ j)
  -- `Γ(Wₙ) = F ⊗_{A[1/t]} C[1/t]`
  have P2 : IsPushout (CommRingCat.ofHom α) (CommRingCat.ofHom M.puncturedMap) g.appTop
      ((Scheme.ΓSpecIso (.of D')).inv ≫ (pullback.snd _ _ : W ⟶ _).appTop) :=
    (isPushout_appTop_of_isPullback h).of_iso (Scheme.ΓSpecIso _) (Iso.refl _)
      (Scheme.ΓSpecIso _) (Iso.refl _)
      (by rw [Iso.refl_hom, Category.comp_id, CommRingCat.ofHom_hom, Iso.hom_inv_id_assoc])
      (by simp) (by simp) (by simp)
  -- `Γ(Wₙ) = F ⊗_O K`
  have P := (M.isPushout_punctured (K := K)).paste_vert P2.flip
  let ι : Γ(𝒲, ⊤) →+* curveWRing φ j t n := g.appTop.hom
  let κ : K →+* curveWRing φ j t n := (CommRingCat.ofHom ((algebraMap C D').comp
    (algebraMap K C)) ≫ (Scheme.ΓSpecIso (.of D')).inv ≫ (pullback.snd _ _ : W ⟶ _).appTop).hom
  let _ : Algebra A' Γ(𝒲, ⊤) := α.toAlgebra
  let _ : Algebra Γ(𝒲, ⊤) (curveWRing φ j t n) := ι.toAlgebra
  let _ : Algebra O Γ(𝒲, ⊤) :=
    (α.comp ((algebraMap M.A A').comp (algebraMap O M.A))).toAlgebra
  let _ : Algebra K (curveWRing φ j t n) := κ.toAlgebra
  let _ : Algebra O (curveWRing φ j t n) := (κ.comp (algebraMap O K)).toAlgebra
  have : IsScalarTower O K (curveWRing φ j t n) := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower O Γ(𝒲, ⊤) (curveWRing φ j t n) :=
    IsScalarTower.of_algebraMap_eq' congr(CommRingCat.Hom.hom $(P.w))
  have hP : Algebra.IsPushout O K Γ(𝒲, ⊤) (curveWRing φ j t n) :=
    CommRingCat.isPushout_iff_isPushout.mp P
  refine ⟨CurveModel.EtaleModel.mk (F := Γ(𝒲, ⊤)) hαf hαe ι ?_ ?_⟩
  · have key : CommRingCat.ofHom (algebraMap M.A A') ≫ (Scheme.ΓSpecIso (.of A')).inv ≫
        q.appTop ≫ g.appTop = CommRingCat.ofHom (algebraMap M.A C) ≫
        (Scheme.ΓSpecIso (.of C)).inv ≫
          (pullback.snd _ _ ≫ puncturedCurve t : W ⟶ _).appTop := by
      rw [← Scheme.Hom.comp_appTop, h.w, Scheme.Hom.comp_appTop, CurveModel.puncturedHom,
        ← Scheme.ΓSpecIso_inv_naturality_assoc, ← Category.assoc, ← CommRingCat.ofHom_comp,
        M.puncturedMap_comp, CommRingCat.ofHom_comp, Scheme.Hom.comp_appTop,
        Category.assoc]
      exact congrArg (CommRingCat.ofHom (algebraMap M.A C) ≫ ·)
        (Scheme.ΓSpecIso_inv_naturality_assoc _ _)
    exact congr(CommRingCat.Hom.hom $key)
  · exact (Algebra.isLocalization_iff_isPushout (nonZeroDivisors O) K).mpr hP.symm

end PreimageFields

namespace PreimageFields

section SpreadHom

variable {R : Type u} {K : Type u} [CommRing R] [Field K] [Algebra R K]
  [IsDedekindDomain R] [IsFractionRing R K]
  {C : Type u} [CommRing C] [Algebra K C] {t : C} {s : R} {hs : s ≠ 0}

/-- `A[1/t] → C[1/t]` is injective. -/
theorem CurveModel.puncturedMap_injective (M : CurveModel (awaySubalgebra K s hs) C t) :
    Function.Injective M.puncturedMap := by
  have := M.isLocalization_away
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨a, ⟨_, k, rfl⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers M.t') x
  rw [CurveModel.puncturedMap, IsLocalization.Away.map, IsLocalization.map_mk',
    IsLocalization.mk'_eq_zero_iff] at hx
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := hx
  rw [IsLocalization.mk'_eq_zero_iff]
  refine ⟨⟨_, n, rfl⟩, Subtype.ext ?_⟩
  exact hn

/-- `A[1/t] → C[1/t]` on elements of `A`. -/
theorem CurveModel.puncturedMap_algebraMap (M : CurveModel (awaySubalgebra K s hs) C t)
    (a : M.A) : M.puncturedMap (algebraMap M.A _ a) = algebraMap C (Localization.Away t) a :=
  congr($(M.puncturedMap_comp) a)

/-- `C[1/t]` is the localization of `A[1/t]` at the nonzero elements of `R[1/s]`. -/
theorem CurveModel.isLocalization_punctured (M : CurveModel (awaySubalgebra K s hs) C t) :
    let _ := M.puncturedMap.toAlgebra
    IsLocalization ((nonZeroDivisors (awaySubalgebra K s hs)).map
      ((algebraMap M.A (Localization.Away M.t')).comp
        (algebraMap (awaySubalgebra K s hs) M.A))) (Localization.Away t) := by
  let _ := M.puncturedMap.toAlgebra
  have hM := M.isLocalization
  have hO : ∀ o : awaySubalgebra K s hs, algebraMap (Localization.Away M.t') (Localization.Away t)
      (algebraMap M.A (Localization.Away M.t') (algebraMap (awaySubalgebra K s hs) M.A o)) =
        algebraMap C (Localization.Away t) (algebraMap K C o) := fun o ↦
    M.puncturedMap_algebraMap _
  rw [isLocalization_iff]
  refine ⟨?_, fun z ↦ ?_, fun {x y} hxy ↦ ⟨1, by rw [M.puncturedMap_injective hxy]⟩⟩
  · rintro ⟨_, o, ho, rfl⟩
    have h0 : (o : K) ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero ho (Subtype.ext h0)
    change IsUnit (algebraMap (Localization.Away M.t') (Localization.Away t)
      (algebraMap M.A (Localization.Away M.t') (algebraMap (awaySubalgebra K s hs) M.A o)))
    rw [hO]
    exact (h0.isUnit.map (algebraMap K C)).map _
  · obtain ⟨⟨c, ⟨_, k, rfl⟩⟩, hc⟩ := IsLocalization.surj (Submonoid.powers t) z
    obtain ⟨⟨a, ⟨_, o, ho, rfl⟩⟩, ha⟩ :=
      IsLocalization.surj (Algebra.algebraMapSubmonoid M.A
        (nonZeroDivisors (awaySubalgebra K s hs))) c
    have := M.isLocalization_away
    refine ⟨(IsLocalization.mk' (Localization.Away M.t') a
      (⟨M.t' ^ k, k, rfl⟩ : Submonoid.powers M.t'), ⟨_, o, ho, rfl⟩), ?_⟩
    change z * algebraMap (Localization.Away M.t') (Localization.Away t)
      (algebraMap M.A (Localization.Away M.t') (algebraMap (awaySubalgebra K s hs) M.A o)) =
      M.puncturedMap (IsLocalization.mk' (Localization.Away M.t') a
        (⟨M.t' ^ k, k, rfl⟩ : Submonoid.powers M.t'))
    rw [hO, CurveModel.puncturedMap, IsLocalization.Away.map, IsLocalization.map_mk',
      IsLocalization.eq_mk'_iff_mul_eq]
    dsimp only at hc ha ⊢
    have ht' : algebraMap C (Localization.Away t) (algebraMap M.A C (M.t' ^ k)) =
        algebraMap C (Localization.Away t) (t ^ k) := by
      rw [map_pow]
      rfl
    rw [ht', mul_right_comm, hc, ← map_mul, ← ha]
    rfl

-- the instance diamonds of `Localization.Away` over `A[1/t]` make elaboration slow
set_option maxHeartbeats 800000 in
/-- **Spreading out `j|_{V ∖ {a}}`** (l.478–481; Stacks `01ZC`). Given `𝒰` locally of finite
presentation over `R[1/s₁]`, a curve model over `R[1/s]` with `s₁ ∣ s` and an
`R[1/s₁]`-morphism `a : Spec C[1/t] → 𝒰`, after enlarging `s` once more `a` extends to
`ψ : Spec A[1/t] → 𝒰` (as `Spec C[1/t] = lim_{o ≠ 0} Spec A[1/t][1/o]`). -/
theorem exists_spreadHom {s₁ : R} (hs₁ : s₁ ≠ 0) {𝒰 : Scheme.{u}}
    (p : 𝒰 ⟶ Spec (.of (awaySubalgebra K s₁ hs₁))) [LocallyOfFinitePresentation p]
    (hdvd : s₁ ∣ s) (M : CurveModel (awaySubalgebra K s hs) C t)
    (a : Spec (.of (Localization.Away t)) ⟶ 𝒰)
    (ha : a ≫ p = puncturedCurve t ≫ Spec.map (CommRingCat.ofHom (algebraMap K C)) ≫
      specAwayGeneric K s₁ hs₁) :
    ∃ (r : R) (hsr : s * r ≠ 0) (M' : CurveModel (awaySubalgebra K (s * r) hsr) C t)
      (ψ : Spec (.of (Localization.Away M'.t')) ⟶ 𝒰), M'.puncturedHom ≫ ψ = a := by
  classical
  let _ : Algebra (Localization.Away M.t') (Localization.Away t) := M.puncturedMap.toAlgebra
  let S : Submonoid (Localization.Away M.t') := (nonZeroDivisors (awaySubalgebra K s hs)).map
    ((algebraMap M.A (Localization.Away M.t')).comp (algebraMap (awaySubalgebra K s hs) M.A))
  have : IsLocalization S (Localization.Away t) := M.isLocalization_punctured
  have hle := awaySubalgebra_le_of_dvd (K := K) hs₁ hs hdvd
  let b : Spec (.of (Localization.Away M.t')) ⟶ Spec (.of (awaySubalgebra K s₁ hs₁)) :=
    Spec.map (CommRingCat.ofHom ((algebraMap M.A (Localization.Away M.t')).comp
      ((algebraMap (awaySubalgebra K s hs) M.A).comp (Subalgebra.inclusion hle).toRingHom)))
  have ha' : a ≫ p = Spec.map (CommRingCat.ofHom
      (algebraMap (Localization.Away M.t') (Localization.Away t))) ≫ b := by
    rw [ha, puncturedCurve, specAwayGeneric, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext1
    refine RingHom.ext fun o ↦ ?_
    change algebraMap C (Localization.Away t) (algebraMap K C (o : K)) =
      M.puncturedMap (algebraMap M.A (Localization.Away M.t') _)
    rw [M.puncturedMap_algebraMap]
    rfl
  obtain ⟨m, hm, g, hg⟩ := exists_away_lift S (Localization.Away t) p b a ha'
  obtain ⟨o, ho, hmo⟩ := id hm
  have h0 : (o : K) ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero ho (Subtype.ext h0)
  obtain ⟨r, hsr, hinv⟩ := exists_inv_mem_awaySubalgebra hs (o : K) o.2 h0
  obtain ⟨M', hM'⟩ := M.exists_baseChange r hsr
  have hle' := awaySubalgebra_le_mul (K := K) hs r hsr
  have := M.isLocalization_away
  have := M'.isLocalization_away
  -- `A[1/t] → A'[1/t]`
  let ι : M.A →+* M'.A := RingHom.codRestrict (algebraMap M.A C) M'.A fun x ↦ hM' x x.2
  let ιt : (Localization.Away M.t') →+* Localization.Away M'.t' :=
    IsLocalization.Away.lift M.t' (g := (algebraMap M'.A _).comp ι)
      (IsLocalization.Away.algebraMap_isUnit M'.t')
  have hιt : ∀ x : M.A,
      ιt (algebraMap M.A (Localization.Away M.t') x) = algebraMap M'.A _ (ι x) := fun x ↦
    IsLocalization.Away.lift_eq _ _ _
  -- `o` is a unit in `A'[1/t]`
  have hou : IsUnit (ιt m) := by
    rw [← hmo, RingHom.comp_apply, hιt]
    let o' : awaySubalgebra K (s * r) hsr := ⟨o, hle' o.2⟩
    have hu : IsUnit o' :=
      isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩
    have : ι (algebraMap _ M.A o) = algebraMap _ M'.A o' := Subtype.ext rfl
    rw [this]
    exact (hu.map _).map _
  let e : Localization.Away m →+* Localization.Away M'.t' :=
    IsLocalization.Away.lift (S := Localization.Away m) m (g := ιt) hou
  have he : ∀ y, e (algebraMap (Localization.Away M.t') (Localization.Away m) y) = ιt y := fun y ↦
    IsLocalization.Away.lift_eq _ _ _
  clear_value e ιt
  have key : M'.puncturedMap.comp e = awayToLoc S (Localization.Away t) m hm := by
    refine IsLocalization.ringHom_ext (Submonoid.powers m) (S := Localization.Away m) ?_
    refine IsLocalization.ringHom_ext (Submonoid.powers M.t') (S := Localization.Away M.t')
      (RingHom.ext fun x ↦ ?_)
    simp only [RingHom.comp_apply, he, hιt, awayToLoc_algebraMap, M'.puncturedMap_algebraMap]
    exact (M.puncturedMap_algebraMap x).symm
  refine ⟨r, hsr, M', Spec.map (CommRingCat.ofHom e) ≫ g, ?_⟩
  have key' : M'.puncturedHom ≫ Spec.map (CommRingCat.ofHom e) =
      Spec.map (CommRingCat.ofHom (awayToLoc S (Localization.Away t) m hm)) := by
    have keyC : CommRingCat.ofHom e ≫
        CommRingCat.ofHom (R := Localization.Away M'.t') (S := Localization.Away t)
          M'.puncturedMap =
        CommRingCat.ofHom (awayToLoc S (Localization.Away t) m hm) := by
      rw [← key]
      rfl
    rw [CurveModel.puncturedHom, ← Spec.map_comp, keyC]
  rw [← hg, ← key', Category.assoc]

end SpreadHom

variable (R : Type u) {K : Type u} [CommRing R] [Field K] [Algebra R K]
  [IsDedekindDomain R] [IsFractionRing R K] [CharZero K]

/-- **Spreading out the self-cover of `U` and `j|_{V ∖ {a}}`** (l.461–481; Stacks `01ZM`,
`01ZO`, `07RP`, `0EUU`). There are `s ≠ 0` and a curve model `M` over `R[1/s]` with spread-out
data `SpreadData φ U hle j' M`.

Proof: `exists_spreadCover` (the object-level EGA IV §8 content, Stacks `01ZM`, `01ZO`, `07RP`;
proved in `SpreadCover.lean`) gives `s₁`, a model `𝒰` of `U` locally of finite
presentation over `R[1/s₁]` and a finite étale `Φ : 𝒰₁ → 𝒰` with generic fibre `φ|`;
`isPullback_of_spreadCover` gives `φ⁻¹(U) = 𝒰₁ ×_𝒰 U`. Base change `M₀` to `R[1/(s₀ s₁)]`
(`CurveModel.exists_baseChange`), and spread out `j' ≫ u : Spec C[1/t] → 𝒰` to
`ψ : Spec A[1/t] → 𝒰` after enlarging `s` once more (`exists_spreadHom`, by Mathlib's
`01ZC` for `Spec C[1/t] = lim Spec A[1/t][1/o]`, `exists_away_lift`). -/
theorem exists_spreadData {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [Pcf.IsNormalScheme X] [IsSeparated (X ↘ Spec (.of K))]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] [QuasiCompact (X ↘ Spec (.of K))]
    (φ : X ⟶ X) [IsFinite φ] [Surjective φ] [φ.IsOver (Spec (.of K))]
    (U : X.Opens) (hle : φ ⁻¹ᵁ U ≤ U)
    (hét : ∀ y : X, φ y ∈ U → (φ.stalkMap y).hom.FormallyEtale)
    (C : Type u) [CommRing C] [IsDomain C] [Algebra K C]
    (hCn : IsIntegrallyClosed C) (hCd : ringKrullDim C = 1) (hCf : Algebra.FiniteType K C)
    (j : Spec (.of C) ⟶ X) (t : C)
    (hjK : j ≫ (X ↘ Spec (.of K)) = Spec.map (CommRingCat.ofHom (algebraMap K C)))
    (j' : Spec (.of (Localization.Away t)) ⟶ U.toScheme) (hj' : j' ≫ U.ι = puncturedCurve t ≫ j)
    (s₀ : R) (hs₀ : s₀ ≠ 0) (M₀ : CurveModel (awaySubalgebra K s₀ hs₀) C t) :
    ∃ (s : R) (hs : s ≠ 0) (M : CurveModel (awaySubalgebra K s hs) C t),
      Nonempty (SpreadData φ U hle j' M) := by
  have _ : CharZero K := inferInstance
  have _ := hCn -- `C` normal, of dimension one and of finite type: not needed here
  have _ := hCd
  have _ := hCf
  obtain ⟨s₁, hs₁, 𝒰, 𝒰₁, p, Φ, ι₁, u, u₁, hp, hΦf, hΦe, hgen, hgen₁, hcomm, hι⟩ :=
    exists_spreadCover R (K := K) φ U hle hét
  have hpb := isPullback_of_spreadCover φ U p Φ _ u u₁ hgen hgen₁ hcomm
  obtain ⟨M₁, -⟩ := M₀.exists_baseChange s₁ (mul_ne_zero hs₀ hs₁)
  have ha : (j' ≫ u) ≫ p = puncturedCurve t ≫ Spec.map (CommRingCat.ofHom (algebraMap K C)) ≫
      specAwayGeneric K s₁ hs₁ := by
    rw [Category.assoc, hgen.w, ← Category.assoc j', ← Category.assoc j', hj',
      Category.assoc, Category.assoc, ← Category.assoc j, hjK]
  obtain ⟨r, hsr, M, ψ, hψ⟩ := exists_spreadHom hs₁ p (dvd_mul_left s₁ s₀) M₁ (j' ≫ u) ha
  exact ⟨_, hsr, M, ⟨𝒰, 𝒰₁, Φ, ι₁, hΦf, hΦe, u, u₁, hpb, hι, ψ, hψ⟩⟩

end PreimageFields
