/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import PreimageFields.SpreadCoverHom
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

/-!
# Operations on models: restriction, transport, equality descent

* `SpreadModel.restrict` — the restriction of a model to a quasi-compact open.
* `SpreadModel.ofIso` — transport along `Y' ≅ Y`.
* `SpreadModel.baseChangeHom_id`, `baseChangeHom_comp` — functoriality of base change.
* `SpreadModel.exists_baseChangeHom_eq` — two morphisms of models that agree on generic fibres
  agree after enlarging `s` (Stacks `01ZC`, injectivity).
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace PreimageFields

variable {R : Type u} {K : Type u} [CommRing R] [Field K] [Algebra R K]
  [IsDedekindDomain R] [IsFractionRing R K]

namespace SpreadModel

variable {Y Z W : Scheme.{u}} {q : Y ⟶ Spec (.of K)} {q' : Z ⟶ Spec (.of K)}
  {q'' : W ⟶ Spec (.of K)} {s : R} {hs : s ≠ 0}

/-- **Restriction of a model to a quasi-compact open** `V ⊆ 𝒴`: a model of `M.y⁻¹(V)`. -/
noncomputable abbrev restrict (M : SpreadModel q s hs) (V : M.obj.Opens)
    (hV : IsCompact (V : Set M.obj)) : SpreadModel ((M.y ⁻¹ᵁ V).ι ≫ q) s hs where
  obj := V
  p := V.ι ≫ M.p
  y := M.y ∣_ V
  lfp := inferInstance
  qc := by
    have : CompactSpace V := isCompact_iff_compactSpace.mp hV
    exact (quasiCompact_iff_compactSpace _).mpr this
  qs := inferInstance
  isPullback := (isPullback_morphismRestrict M.y V).paste_vert M.isPullback

/-- Transport of a model along an isomorphism `Y' ≅ Y`. -/
noncomputable def ofIso (M : SpreadModel q s hs) {Y' : Scheme.{u}} (e : Y' ≅ Y) :
    SpreadModel (e.hom ≫ q) s hs where
  obj := M.obj
  p := M.p
  y := e.hom ≫ M.y
  lfp := inferInstance
  qc := inferInstance
  qs := inferInstance
  isPullback := by
    have h1 : IsPullback e.hom (e.hom ≫ q) q (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨(Category.comp_id _).symm⟩
    have h2 := h1.paste_horiz M.isPullback
    rw [Category.id_comp] at h2
    exact h2

theorem baseChangeHom_id (M : SpreadModel q s hs) (r : R) (hsr : s * r ≠ 0) :
    baseChangeHom (𝟙 M.obj) (Category.id_comp _) r hsr = 𝟙 _ := by
  apply pullback.hom_ext <;> simp [baseChangeHom]

theorem baseChangeHom_comp {M : SpreadModel q s hs} {N : SpreadModel q' s hs}
    {P : SpreadModel q'' s hs} (F : M.obj ⟶ N.obj) (hF : F ≫ N.p = M.p) (G : N.obj ⟶ P.obj)
    (hG : G ≫ P.p = N.p) (r : R) (hsr : s * r ≠ 0) :
    baseChangeHom (F ≫ G) (by rw [Category.assoc, hG, hF]) r hsr =
      baseChangeHom F hF r hsr ≫ baseChangeHom G hG r hsr := by
  apply pullback.hom_ext <;> simp [baseChangeHom]

theorem isOpenImmersion_baseChangeHom {M : SpreadModel q s hs} {N : SpreadModel q' s hs}
    (F : M.obj ⟶ N.obj) (hF : F ≫ N.p = M.p) (r : R) (hsr : s * r ≠ 0) [IsOpenImmersion F] :
    IsOpenImmersion (baseChangeHom F hF r hsr) :=
  MorphismProperty.of_isPullback (isPullback_baseChangeHom F hF r hsr) inferInstance

theorem baseChangeHom_eq_of_fst {M : SpreadModel q s hs} {N : SpreadModel q' s hs}
    (F G : M.obj ⟶ N.obj) (hF : F ≫ N.p = M.p) (hG : G ≫ N.p = M.p) (r : R)
    (hsr : s * r ≠ 0) (h : pullback.fst M.p (awayIncl K hs r hsr) ≫ F =
      pullback.fst M.p (awayIncl K hs r hsr) ≫ G) :
    baseChangeHom F hF r hsr = baseChangeHom G hG r hsr := by
  apply pullback.hom_ext
  · simpa [baseChangeHom] using h
  · simp [baseChangeHom]

/-- **Equality descent** (Stacks `01ZC`, injectivity). Two morphisms of models over `R[1/s]`
agreeing on the generic fibre agree after base change to some `R[1/(s r)]`. -/
@[stacks 01ZC "injective part, for `Spec K = lim Spec R[1/s]`"]
theorem exists_baseChangeHom_eq {M : SpreadModel q s hs} {N : SpreadModel q' s hs}
    (F G : M.obj ⟶ N.obj) (hF : F ≫ N.p = M.p) (hG : G ≫ N.p = M.p)
    (h : M.y ≫ F = M.y ≫ G) :
    ∃ (r : R) (hsr : s * r ≠ 0), baseChangeHom F hF r hsr = baseChangeHom G hG r hsr := by
  let one : (DvdIdx (nonZeroDivisors R))ᵒᵖ := Opposite.op (DvdIdx.one _)
  obtain ⟨k, hik, hjk, hk⟩ := Scheme.exists_hom_hom_comp_eq_comp_of_locallyOfFiniteType
    M.diagram M.diagramToBase N.p M.cone M.isLimitCone (i := one) (j := one)
    (pullback.fst _ _ ≫ F) (by
      change pullback.fst _ _ ≫ M.p = _
      rw [Category.assoc, hF])
    (pullback.fst _ _ ≫ G) (by
      change pullback.fst _ _ ≫ M.p = _
      rw [Category.assoc, hG])
    (by
      rw [← Category.assoc, ← Category.assoc, cone_π_app_fst]
      exact h)
  refine ⟨k.unop.val, mul_ne_zero_of_dvdIdx hs k.unop,
    baseChangeHom_eq_of_fst F G hF hG _ _ ?_⟩
  have e1 := M.diagram_map_fst hik
  have e2 := M.diagram_map_fst hjk
  rw [← Category.assoc, e1, ← Category.assoc, e2] at hk
  exact hk

end SpreadModel

end PreimageFields
