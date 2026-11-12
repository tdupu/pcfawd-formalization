/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.Localization.BaseChange

/-!
# Base change of an affine scheme along `Spec S' ⟶ Spec S`

* `Scheme.Hom.eq_isoSpec_comp_SpecMap` — a morphism from an affine scheme to `Spec S` is
  `Spec` of its ring map.
* `exists_iso_spec_tensor` — if `y : Y' ⟶ X` is the base change of an affine `X ⟶ Spec S` along
  `Spec S' ⟶ Spec S`, then `Y' ≅ Spec (S' ⊗[S] Γ(X))` compatibly.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace AlgebraicGeometry

/-- The ring map `S ⟶ Γ(X)` of a morphism `X ⟶ Spec S`. -/
noncomputable abbrev Scheme.Hom.ringMap {X : Scheme.{u}} {S : CommRingCat.{u}} (p : X ⟶ Spec S) :
    S ⟶ Γ(X, ⊤) :=
  (Scheme.ΓSpecIso S).inv ≫ p.appTop

theorem Scheme.Hom.eq_isoSpec_comp_SpecMap {X : Scheme.{u}} [IsAffine X] {S : CommRingCat.{u}}
    (p : X ⟶ Spec S) : p = X.isoSpec.hom ≫ Spec.map p.ringMap := by
  rw [Scheme.isoSpec_hom, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
    Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

/-- **Base change of an affine scheme.** If `y` exhibits `Y'` as `X ×_{Spec S} Spec S'` with `X`
affine, then `Y' ≅ Spec (S' ⊗[S] Γ(X))` over `X` and `Spec S'`. -/
theorem exists_iso_spec_tensor {X Y' : Scheme.{u}} [IsAffine X] {S S' : Type u} [CommRing S]
    [CommRing S'] [Algebra S S'] (p : X ⟶ Spec (.of S)) (y : Y' ⟶ X) (q : Y' ⟶ Spec (.of S'))
    (h : IsPullback y q p (Spec.map (CommRingCat.ofHom (algebraMap S S')))) :
    letI : Algebra S Γ(X, ⊤) := p.ringMap.hom.toAlgebra
    ∃ e : Y' ≅ Spec (.of (S' ⊗[S] Γ(X, ⊤))),
      e.hom ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) =
        y ≫ X.isoSpec.hom ∧
      e.hom ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) = q := by
  let _ : Algebra S Γ(X, ⊤) := p.ringMap.hom.toAlgebra
  have hpo := CommRingCat.isPushout_tensorProduct S S' Γ(X, ⊤)
  have hpb := (isPullback_SpecMap_of_isPushout _ _ _ _ hpo).flip
  have h' : IsPullback (y ≫ X.isoSpec.hom) q (Spec.map p.ringMap)
      (Spec.map (CommRingCat.ofHom (algebraMap S S'))) := by
    have h1 : IsPullback X.isoSpec.hom p (Spec.map p.ringMap) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, ← p.eq_isoSpec_comp_SpecMap]⟩
    have h3 := h.paste_horiz h1
    rw [Category.comp_id] at h3
    exact h3
  exact ⟨h'.isoIsPullback _ _ hpb, IsPullback.isoIsPullback_hom_fst _ _ _ _,
    IsPullback.isoIsPullback_hom_snd _ _ _ _⟩

theorem isPullback_SpecMap_tensor (S S' C : Type u) [CommRing S] [CommRing S'] [CommRing C]
    [Algebra S S'] [Algebra S C] :
    IsPullback (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom :
        C →+* S' ⊗[S] C)))
      (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
        S' →+* S' ⊗[S] C)))
      (Spec.map (CommRingCat.ofHom (algebraMap S C))) (Spec.map (CommRingCat.ofHom
        (algebraMap S S'))) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct S S' C)).flip

/-- **The base change of a morphism of affine schemes is `Spec` of the tensored ring map.** -/
theorem eq_SpecMap_tensor_map {X₁ X₂ Y₁ Y₂ : Scheme.{u}} [IsAffine X₁] [IsAffine X₂]
    {S S' : Type u} [CommRing S] [CommRing S'] [Algebra S S'] (p₁ : X₁ ⟶ Spec (.of S))
    (p₂ : X₂ ⟶ Spec (.of S)) (F : X₁ ⟶ X₂) (y₁ : Y₁ ⟶ X₁) (y₂ : Y₂ ⟶ X₂)
    (q₁ : Y₁ ⟶ Spec (.of S')) (q₂ : Y₂ ⟶ Spec (.of S')) (f : Y₁ ⟶ Y₂)
    (hfy : y₁ ≫ F = f ≫ y₂) (hfq : f ≫ q₂ = q₁) :
    letI : Algebra S Γ(X₁, ⊤) := p₁.ringMap.hom.toAlgebra
    letI : Algebra S Γ(X₂, ⊤) := p₂.ringMap.hom.toAlgebra
    letI : Algebra Γ(X₂, ⊤) Γ(X₁, ⊤) := F.appTop.hom.toAlgebra
    ∀ (_ : IsScalarTower S Γ(X₂, ⊤) Γ(X₁, ⊤))
      (e₁ : Y₁ ≅ Spec (.of (S' ⊗[S] Γ(X₁, ⊤)))) (e₂ : Y₂ ≅ Spec (.of (S' ⊗[S] Γ(X₂, ⊤)))),
      e₁.hom ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) =
        y₁ ≫ X₁.isoSpec.hom →
      e₁.hom ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) = q₁ →
      e₂.hom ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) =
        y₂ ≫ X₂.isoSpec.hom →
      e₂.hom ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) = q₂ →
      e₁.inv ≫ f ≫ e₂.hom = Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map
        (AlgHom.id S' S') (IsScalarTower.toAlgHom S Γ(X₂, ⊤) Γ(X₁, ⊤))).toRingHom) := by
  let _ : Algebra S Γ(X₁, ⊤) := p₁.ringMap.hom.toAlgebra
  let _ : Algebra S Γ(X₂, ⊤) := p₂.ringMap.hom.toAlgebra
  let _ : Algebra Γ(X₂, ⊤) Γ(X₁, ⊤) := F.appTop.hom.toAlgebra
  intro _ e₁ e₂ h₁ h₁' h₂ h₂'
  refine (isPullback_SpecMap_tensor S S' Γ(X₂, ⊤)).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, h₂, ← Category.assoc f, ← hfy, Category.assoc,
      ← Scheme.isoSpec_hom_naturality, ← Category.assoc y₁, ← h₁, Category.assoc,
      Iso.inv_hom_id_assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
  · rw [Category.assoc, Category.assoc, h₂', hfq, ← h₁', Iso.inv_hom_id_assoc, ← Spec.map_comp]
    congr 1
    ext x
    simp

end AlgebraicGeometry
