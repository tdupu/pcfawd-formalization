/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-!
# Pullback squares are local on the top-right corner

* `isPullback_of_iSup_eq_top` — a commutative square `u ≫ p = q ≫ g` is a pullback if its
  restrictions over the members `Vᵢ` of an open cover of the source of `p` are.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

/-- **A square is a pullback if it is so over an open cover of the top-right corner.** -/
theorem isPullback_of_iSup_eq_top {Y 𝒴 T S : Scheme.{u}} {u : Y ⟶ 𝒴} {q : Y ⟶ T}
    {p : 𝒴 ⟶ S} {g : T ⟶ S} (w : u ≫ p = q ≫ g) {ι : Type*} (V : ι → 𝒴.Opens)
    (hV : iSup V = ⊤)
    (h : ∀ i, IsPullback (u ∣_ V i) ((u ⁻¹ᵁ V i).ι ≫ q) ((V i).ι ≫ p) g) :
    IsPullback u q p g := by
  let c : Y ⟶ pullback p g := pullback.lift u q w
  let W (i : ι) : (pullback p g).Opens := pullback.fst p g ⁻¹ᵁ V i
  have hW : iSup W = ⊤ := by
    simp only [W, ← Scheme.Hom.preimage_iSup, hV, Scheme.Hom.preimage_top]
  have hc : IsIso c := by
    refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms _)
      (f := c) W hW).mpr fun i ↦ ?_
    have hWi : IsPullback (pullback.fst p g ∣_ V i) ((W i).ι ≫ pullback.snd p g)
        ((V i).ι ≫ p) g :=
      (isPullback_morphismRestrict (pullback.fst p g) (V i)).paste_vert
        (IsPullback.of_hasPullback p g)
    let e := (h i).isoIsPullback _ _ hWi
    have he : (u ⁻¹ᵁ V i).ι ≫ c = e.hom ≫ (W i).ι := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, Category.assoc,
          ← morphismRestrict_ι (pullback.fst p g) (V i), ← Category.assoc,
          IsPullback.isoIsPullback_hom_fst, morphismRestrict_ι]
      · rw [Category.assoc, pullback.lift_snd, Category.assoc]
        exact (IsPullback.isoIsPullback_hom_snd _ _ (h i) hWi).symm
    have hpre : c ⁻¹ᵁ W i = u ⁻¹ᵁ V i := by
      simp only [W, ← Scheme.Hom.comp_preimage, c, pullback.lift_fst]
    have : c ∣_ W i = (Y.isoOfEq hpre).hom ≫ e.hom := by
      rw [← cancel_mono (W i).ι, morphismRestrict_ι, Category.assoc, ← he,
        Scheme.isoOfEq_hom_ι_assoc]
    change IsIso (c ∣_ W i)
    rw [this]
    infer_instance
  exact IsPullback.of_iso_pullback ⟨w⟩ (asIso c) (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _)

end AlgebraicGeometry
