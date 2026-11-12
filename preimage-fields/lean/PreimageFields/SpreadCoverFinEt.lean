/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import PreimageFields.SpreadCoverObj
public import PreimageFields.SpreadCoverLoc
public import PreimageFields.SpreadCoverRing

/-!
# Spreading out finite étale morphisms between affine models (Stacks `01ZO`, `07RP`)

* `SpreadModel.exists_isFinite_etale_of_isAffine` — a morphism of affine models whose generic
  fibre is finite étale becomes finite étale over some `R[1/(s r)]`. The generic fibres are
  `Spec (K ⊗ A)`, `Spec (K ⊗ B)` (`exists_iso_spec_tensor`) and the base changes are
  `Spec (R[1/(s r)] ⊗ A)`, `Spec (R[1/(s r)] ⊗ B)`; the ring statement is
  `exists_finite_etale_away`.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace PreimageFields

variable {R : Type u} {K : Type u} [CommRing R] [Field K] [Algebra R K]
  [IsDedekindDomain R] [IsFractionRing R K]

theorem ringMap_finitePresentation {X : Scheme.{u}} [IsAffine X] {S : CommRingCat.{u}}
    (p : X ⟶ Spec S) [LocallyOfFinitePresentation p] : p.ringMap.hom.FinitePresentation :=
  (HasRingHomProperty.appTop (P := @LocallyOfFinitePresentation) p inferInstance).comp
    (RingHom.FinitePresentation.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso S).inv))

namespace SpreadModel

variable {Y Z : Scheme.{u}} {q : Y ⟶ Spec (.of K)} {q' : Z ⟶ Spec (.of K)} {s : R}
  {hs : s ≠ 0}

/-- **Finite étale morphisms of affine models spread out** (Stacks `01ZO`, `07RP`). -/
theorem exists_isFinite_etale_of_isAffine {M : SpreadModel q s hs} {N : SpreadModel q' s hs}
    [IsAffine M.obj] [IsAffine N.obj] (F : M.obj ⟶ N.obj) (hF : F ≫ N.p = M.p) (f : Y ⟶ Z)
    (hf : f ≫ q' = q) (hFf : M.y ≫ F = f ≫ N.y) [IsFinite f] [Etale f] :
    ∃ (r : R) (hsr : s * r ≠ 0),
      IsFinite (baseChangeHom F hF r hsr) ∧ Etale (baseChangeHom F hF r hsr) := by
  classical
  let O := awaySubalgebra K s hs
  let A := Γ(N.obj, ⊤)
  let B := Γ(M.obj, ⊤)
  let _ : Algebra O A := N.p.ringMap.hom.toAlgebra
  let _ : Algebra O B := M.p.ringMap.hom.toAlgebra
  let _ : Algebra A B := F.appTop.hom.toAlgebra
  have hST : IsScalarTower O A B := IsScalarTower.of_algebraMap_eq' (by
    change M.p.ringMap.hom = F.appTop.hom.comp N.p.ringMap.hom
    rw [← CommRingCat.hom_comp, ← hF, Scheme.Hom.ringMap, Scheme.Hom.ringMap,
      Scheme.Hom.comp_appTop, Category.assoc])
  -- the generic fibres
  obtain ⟨eM, eM1, eM2⟩ := exists_iso_spec_tensor M.p M.y q M.isPullback
  obtain ⟨eN, eN1, eN2⟩ := exists_iso_spec_tensor N.p N.y q' N.isPullback
  have hψ := eq_SpecMap_tensor_map M.p N.p F M.y N.y q q' f hFf hf hST eM eN eM1 eM2 eN1 eN2
  let ψ := Algebra.TensorProduct.map (AlgHom.id K K) (IsScalarTower.toAlgHom O A B)
  have hfin : ψ.toRingHom.Finite := by
    have : IsFinite (Spec.map (CommRingCat.ofHom ψ.toRingHom)) := by
      rw [← hψ]; infer_instance
    exact (IsFinite.SpecMap_iff _).mp this
  have het : ψ.toRingHom.Etale := by
    have : Etale (Spec.map (CommRingCat.ofHom ψ.toRingHom)) := by
      rw [← hψ]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp this
  -- the ring statement over `T = (R[1/s] ∖ 0)` (image in `A`)
  let T := Algebra.algebraMapSubmonoid A (nonZeroDivisors O)
  let _ : Algebra A (K ⊗[O] A) := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra B (K ⊗[O] B) := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra (K ⊗[O] A) (K ⊗[O] B) := ψ.toRingHom.toAlgebra
  let _ : Algebra A (K ⊗[O] B) := ((algebraMap B (K ⊗[O] B)).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A (K ⊗[O] A) (K ⊗[O] B) := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change (1 : K) ⊗ₜ[O] (algebraMap A B a) = ψ ((1 : K) ⊗ₜ[O] a)
    rfl
  have : IsScalarTower A B (K ⊗[O] B) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsLocalization T (K ⊗[O] A) := IsLocalization.tensorRight _ (nonZeroDivisors O)
  have hTB :
      Algebra.algebraMapSubmonoid B T = Algebra.algebraMapSubmonoid B (nonZeroDivisors O) := by
    ext x
    constructor
    · rintro ⟨_, ⟨o, ho, rfl⟩, rfl⟩
      exact ⟨o, ho, IsScalarTower.algebraMap_apply O A B o⟩
    · rintro ⟨o, ho, rfl⟩
      exact ⟨algebraMap O A o, ⟨o, ho, rfl⟩, (IsScalarTower.algebraMap_apply O A B o).symm⟩
  have : IsLocalization (Algebra.algebraMapSubmonoid B T) (K ⊗[O] B) := by
    rw [hTB]; exact IsLocalization.tensorRight _ (nonZeroDivisors O)
  have : Module.Finite (K ⊗[O] A) (K ⊗[O] B) := hfin
  have : Algebra.Etale (K ⊗[O] A) (K ⊗[O] B) := het
  have : Algebra.FinitePresentation A B := by
    have h1 : (F.appTop.hom.comp N.p.ringMap.hom).FinitePresentation := by
      have : F.appTop.hom.comp N.p.ringMap.hom = M.p.ringMap.hom :=
        (IsScalarTower.algebraMap_eq O A B).symm
      rw [this]
      exact ringMap_finitePresentation M.p
    exact RingHom.FinitePresentation.of_comp_finiteType _ h1
      (RingHom.FiniteType.of_finitePresentation (ringMap_finitePresentation N.p))
  obtain ⟨u, hu, H⟩ := exists_finite_etale_away (A := A) (B := B) T (LA := K ⊗[O] A)
    (LB := K ⊗[O] B)
  -- `u` comes from some `a ∈ R`, up to a unit of `R[1/s]`
  obtain ⟨o, ho, rfl⟩ := hu
  obtain ⟨a, n, hoa⟩ := (mem_awaySubalgebra_iff hs (o : K)).mp o.2
  have hs0 := algebraMap_ne_zero (K := K) hs
  have ha : a ≠ 0 := by
    rintro rfl
    refine nonZeroDivisors.ne_zero ho (Subtype.ext ?_)
    rw [hoa, map_zero, zero_mul]
    rfl
  have hsa : s * a ≠ 0 := mul_ne_zero hs ha
  let Oa := awaySubalgebra K (s * a) hsa
  let _ : Algebra O Oa :=
    (Subalgebra.inclusion (awaySubalgebra_le_mul (K := K) hs a hsa)).toRingHom.toAlgebra
  have : IsLocalization.Away (algebraMap R O a) Oa := isLocalization_awaySubalgebra_mul hs a hsa
  have hoa' : o * algebraMap R O s ^ n = algebraMap R O a := by
    apply Subtype.ext
    change (o : K) * algebraMap R K s ^ n = algebraMap R K a
    rw [hoa]
    field_simp
  let w : A := algebraMap O A (algebraMap R O s ^ n)
  have huw : algebraMap O A o * w = algebraMap O A (algebraMap R O a) := by
    rw [← map_mul, hoa']
  -- the base changes are `Spec (R[1/(s a)] ⊗ -)`
  obtain ⟨eMa, eMa1, eMa2⟩ := exists_iso_spec_tensor (S' := Oa) M.p
    (pullback.fst M.p (awayIncl K hs a hsa)) (pullback.snd _ _) (IsPullback.of_hasPullback _ _)
  obtain ⟨eNa, eNa1, eNa2⟩ := exists_iso_spec_tensor (S' := Oa) N.p
    (pullback.fst N.p (awayIncl K hs a hsa)) (pullback.snd _ _) (IsPullback.of_hasPullback _ _)
  have hψa := eq_SpecMap_tensor_map M.p N.p F (pullback.fst M.p (awayIncl K hs a hsa))
    (pullback.fst N.p (awayIncl K hs a hsa)) (pullback.snd _ _) (pullback.snd _ _)
    (baseChangeHom F hF a hsa) (pullback.lift_fst _ _ _).symm
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _)) hST eMa eNa eMa1 eMa2 eNa1 eNa2
  let ψa := Algebra.TensorProduct.map (AlgHom.id Oa Oa) (IsScalarTower.toAlgHom O A B)
  let _ : Algebra A (Oa ⊗[O] A) := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra B (Oa ⊗[O] B) := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra (Oa ⊗[O] A) (Oa ⊗[O] B) := ψa.toRingHom.toAlgebra
  let _ : Algebra A (Oa ⊗[O] B) := ((algebraMap B (Oa ⊗[O] B)).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A (Oa ⊗[O] A) (Oa ⊗[O] B) := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change (1 : Oa) ⊗ₜ[O] (algebraMap A B a) = ψa ((1 : Oa) ⊗ₜ[O] a)
    rfl
  have : IsScalarTower A B (Oa ⊗[O] B) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsLocalization.Away (algebraMap O A o * w) (Oa ⊗[O] A) := by
    rw [huw]
    exact IsLocalization.Away.tensorRight _ _
  have : IsLocalization (Algebra.algebraMapSubmonoid B
      (Submonoid.powers (algebraMap O A o * w))) (Oa ⊗[O] B) := by
    rw [huw, Algebra.algebraMapSubmonoid_powers, ← IsScalarTower.algebraMap_apply]
    exact IsLocalization.Away.tensorRight _ _
  obtain ⟨hfa, heta⟩ := H w (Oa ⊗[O] A) (Oa ⊗[O] B)
  have hS : IsFinite (Spec.map (CommRingCat.ofHom ψa.toRingHom)) :=
    (IsFinite.SpecMap_iff _).mpr hfa
  have hE : Etale (Spec.map (CommRingCat.ofHom ψa.toRingHom)) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr heta
  rw [← hψa] at hS hE
  have e : baseChangeHom F hF a hsa =
      eMa.hom ≫ (eMa.inv ≫ baseChangeHom F hF a hsa ≫ eNa.hom) ≫ eNa.inv := by
    simp
  refine ⟨a, hsa, ?_, ?_⟩ <;> rw [e] <;> infer_instance

end SpreadModel

end PreimageFields
