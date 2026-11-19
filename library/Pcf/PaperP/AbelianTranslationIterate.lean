/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.PaperP.AbelianTranslation

/-!
# Torsion translations for iterated doubling

The manuscript uses multiplication by `m = 2^r` on an abelian threefold.
This module constructs that iterate for any group scheme, computes its action
on test-scheme-valued points, and proves that its preimage sets are invariant
under translation by a rational `2^r`-torsion point when the group scheme is
commutative. It does not count the torsion points or decompose the preimage
of a divisor into their translates.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace Pcf.PaperP.AbelianTranslationIterate

universe u

variable (k : Type u) [Field k]
variable (G : Over (Spec (.of k))) [GrpObj G]

/-- The `r`-fold iterate of the group-scheme doubling morphism. -/
noncomputable def doubleIter : ℕ → (G ⟶ G)
  | 0 => 𝟙 G
  | r + 1 => doubleIter r ≫ AbelianDouble.doubleMap k G

@[simp]
theorem doubleIter_zero : doubleIter k G 0 = 𝟙 G := rfl

@[simp]
theorem doubleIter_succ (r : ℕ) :
    doubleIter k G (r + 1) =
      doubleIter k G r ≫ AbelianDouble.doubleMap k G := rfl

/-- On any test-scheme-valued point, the `r`-fold doubling morphism acts by
the `2^r`-th group power. -/
theorem point_doubleIter {T : Over (Spec (.of k))} (p : T ⟶ G) (r : ℕ) :
    p ≫ doubleIter k G r = p ^ (2 ^ r) := by
  induction r with
  | zero => simp [doubleIter]
  | succ r ih =>
      rw [doubleIter_succ, ← Category.assoc, AbelianDouble.point_double, ih]
      calc
        (p ^ (2 ^ r)) * (p ^ (2 ^ r)) = (p ^ (2 ^ r)) ^ 2 := by rw [pow_two]
        _ = p ^ ((2 ^ r) * 2) := by rw [pow_mul]
        _ = p ^ (2 ^ (r + 1)) := by rw [pow_succ]

/-- On a commutative group scheme, iterated doubling intertwines translation
by `a` with translation by the iterated double of `a`. -/
theorem translate_doubleIter [IsCommMonObj G]
    (a : 𝟙_ (Over (Spec (.of k))) ⟶ G) (r : ℕ) :
    (AbelianTranslation.translate k G a).hom ≫ doubleIter k G r =
      doubleIter k G r ≫
        (AbelianTranslation.translate k G (a ≫ doubleIter k G r)).hom := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [doubleIter_succ]
      calc
        (AbelianTranslation.translate k G a).hom ≫
            (doubleIter k G r ≫ AbelianDouble.doubleMap k G) =
            ((AbelianTranslation.translate k G a).hom ≫ doubleIter k G r) ≫
              AbelianDouble.doubleMap k G := by rw [Category.assoc]
        _ = (doubleIter k G r ≫
              (AbelianTranslation.translate k G (a ≫ doubleIter k G r)).hom) ≫
              AbelianDouble.doubleMap k G := by rw [ih]
        _ = doubleIter k G r ≫
              ((AbelianTranslation.translate k G (a ≫ doubleIter k G r)).hom ≫
                AbelianDouble.doubleMap k G) := by rw [Category.assoc]
        _ = doubleIter k G r ≫
              (AbelianDouble.doubleMap k G ≫
                (AbelianTranslation.translate k G
                  ((a ≫ doubleIter k G r) ≫ AbelianDouble.doubleMap k G)).hom) := by
          rw [AbelianTranslation.translate_double]
        _ = (doubleIter k G r ≫ AbelianDouble.doubleMap k G) ≫
              (AbelianTranslation.translate k G
                (a ≫ (doubleIter k G r ≫ AbelianDouble.doubleMap k G))).hom := by
          rw [Category.assoc, Category.assoc]

/-- A rational `2^r`-torsion translation lies over the `r`-fold doubling
map. -/
theorem translate_doubleIter_of_torsion [IsCommMonObj G]
    (a : 𝟙_ (Over (Spec (.of k))) ⟶ G) (r : ℕ)
    (ha : a ^ (2 ^ r) = 1) :
    (AbelianTranslation.translate k G a).hom ≫ doubleIter k G r =
      doubleIter k G r := by
  rw [translate_doubleIter, point_doubleIter, ha,
    ← MonObj.one_eq_one G]
  simp only [AbelianTranslation.translate, GrpObj.mulRight_one,
    Iso.refl_hom, Category.comp_id]

/-- Every `r`-fold doubling preimage is invariant under translation by a
rational `2^r`-torsion point. -/
theorem torsion_preimage_invariant [IsCommMonObj G]
    (a : 𝟙_ (Over (Spec (.of k))) ⟶ G) (r : ℕ)
    (ha : a ^ (2 ^ r) = 1) (D : Set G.left) :
    (AbelianTranslation.translate k G a).hom.left ⁻¹'
        ((doubleIter k G r).left ⁻¹' D) =
      (doubleIter k G r).left ⁻¹' D := by
  have hm : (AbelianTranslation.translate k G a).hom.left ≫
      (doubleIter k G r).left = (doubleIter k G r).left := by
    simpa only [Over.comp_left] using congrArg (fun q : G ⟶ G ↦ q.left)
      (translate_doubleIter_of_torsion k G a r ha)
  ext x
  have hx := congrArg (fun q : G.left ⟶ G.left ↦ q x) hm
  simp only [Scheme.Hom.comp_apply] at hx
  change (doubleIter k G r).left
    ((AbelianTranslation.translate k G a).hom.left x) ∈ D ↔
      (doubleIter k G r).left x ∈ D
  rw [hx]

/-- The invariant preimage set is also stable under the image of the
torsion translation automorphism. -/
theorem torsion_image_preimage_eq [IsCommMonObj G]
    (a : 𝟙_ (Over (Spec (.of k))) ⟶ G) (r : ℕ)
    (ha : a ^ (2 ^ r) = 1) (D : Set G.left) :
    (AbelianTranslation.translate k G a).hom.left ''
        ((doubleIter k G r).left ⁻¹' D) =
      (doubleIter k G r).left ⁻¹' D := by
  let F := (AbelianTranslation.translate k G a).hom.left
  let S := (doubleIter k G r).left ⁻¹' D
  have hinv : F ⁻¹' S = S := torsion_preimage_invariant k G a r ha D
  have hsurj : Function.Surjective F :=
    (inferInstance : Surjective F).surj
  change F '' S = S
  calc
    F '' S = F '' (F ⁻¹' S) := congrArg (fun T : Set G.left ↦ F '' T) hinv.symm
    _ = S := Set.image_preimage_eq S hsurj

end Pcf.PaperP.AbelianTranslationIterate
