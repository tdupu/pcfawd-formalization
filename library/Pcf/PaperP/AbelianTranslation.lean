/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.PaperP.AbelianDouble
public import Pcf.Bounding.DivisorLift
public import Pcf.Bounding.PcfAllTheWayDownScheme

/-!
# Translation on group schemes and divisor supports

The torsion-translate argument in `paper-p.tex`,
`ex:periodic-curve-no-divisor`, uses translations by rational points of the
abelian product. Mathlib's `GrpObj.mulRight` makes each such translation an
isomorphism. The results here connect that isomorphism to the project's
actual codimension-one divisor supports. They do not yet identify the
torsion subgroup or count its orbits.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open TopologicalSpace

namespace Pcf.PaperP.AbelianTranslation

universe u

variable (k : Type u) [Field k]
variable (G : Over (Spec (.of k))) [GrpObj G]

/-- Translation by a rational point, as an isomorphism of schemes over `k`. -/
noncomputable def translate (a : 𝟙_ (Over (Spec (.of k))) ⟶ G) : G ≅ G :=
  GrpObj.mulRight a

/-- Translation acts on every test-scheme-valued point by right
multiplication with the constant section. -/
theorem point_translate {T : Over (Spec (.of k))}
    (a : 𝟙_ (Over (Spec (.of k))) ⟶ G) (p : T ⟶ G) :
    p ≫ (translate k G a).hom = p * (toUnit T ≫ a) := by
  simp only [translate, GrpObj.mulRight_hom, Hom.mul_def,
    ← Category.assoc, comp_lift, Category.comp_id, comp_toUnit]

/-- On a commutative group scheme, doubling a translated point is the
translation by the doubled point after doubling. -/
theorem translate_double [IsCommMonObj G]
    (a : 𝟙_ (Over (Spec (.of k))) ⟶ G) :
    (translate k G a).hom ≫ AbelianDouble.doubleMap k G =
      AbelianDouble.doubleMap k G ≫
        (translate k G (a ≫ AbelianDouble.doubleMap k G)).hom := by
  let c : G ⟶ G := toUnit G ≫ a
  have htrans : (translate k G a).hom = (𝟙 G) * c := by
    simpa only [Category.id_comp] using point_translate k G a (𝟙 G)
  have hdouble : AbelianDouble.doubleMap k G = (𝟙 G) * (𝟙 G) := by
    simpa only [Category.id_comp] using AbelianDouble.point_double k G (𝟙 G)
  have hc : toUnit G ≫ (a ≫ AbelianDouble.doubleMap k G) = c * c := by
    calc
      toUnit G ≫ (a ≫ AbelianDouble.doubleMap k G) =
          (toUnit G ≫ a) ≫ AbelianDouble.doubleMap k G := by rw [Category.assoc]
      _ = c * c := AbelianDouble.point_double k G c
  calc
    (translate k G a).hom ≫ AbelianDouble.doubleMap k G =
        (translate k G a).hom * (translate k G a).hom :=
      AbelianDouble.point_double k G (translate k G a).hom
    _ = ((𝟙 G) * c) * ((𝟙 G) * c) := by rw [htrans]
    _ = ((𝟙 G) * (𝟙 G)) * (c * c) := by ac_rfl
    _ = AbelianDouble.doubleMap k G ≫
          (translate k G (a ≫ AbelianDouble.doubleMap k G)).hom := by
      rw [← hdouble, ← hc]
      exact (point_translate k G (a ≫ AbelianDouble.doubleMap k G)
        (AbelianDouble.doubleMap k G)).symm

/-- Translation by a two-torsion point lies over the doubling map. -/
theorem translate_double_of_two_torsion [IsCommMonObj G]
    (a : 𝟙_ (Over (Spec (.of k))) ⟶ G) (ha : a ^ 2 = 1) :
    (translate k G a).hom ≫ AbelianDouble.doubleMap k G =
      AbelianDouble.doubleMap k G := by
  rw [translate_double, AbelianDouble.point_double k G a,
    ← pow_two, ha]
  rw [← MonObj.one_eq_one G]
  simp only [translate, GrpObj.mulRight_one, Iso.refl_hom,
    Category.comp_id]

/-- The preimage of any set under doubling is invariant under translation by
a rational two-torsion point. This is the first scheme-level torsion-translate
step toward the manuscript's `[m]⁻¹(D)` decomposition. -/
theorem two_torsion_preimage_invariant [IsCommMonObj G]
    (a : 𝟙_ (Over (Spec (.of k))) ⟶ G) (ha : a ^ 2 = 1)
    (D : Set G.left) :
    (translate k G a).hom.left ⁻¹'
        ((AbelianDouble.doubleMap k G).left ⁻¹' D) =
      (AbelianDouble.doubleMap k G).left ⁻¹' D := by
  have hm : (translate k G a).hom.left ≫
      (AbelianDouble.doubleMap k G).left =
      (AbelianDouble.doubleMap k G).left := by
    simpa only [Over.comp_left] using congrArg (fun q : G ⟶ G ↦ q.left)
      (translate_double_of_two_torsion k G a ha)
  ext x
  have hx := congrArg (fun q : G.left ⟶ G.left ↦ q x) hm
  simp only [Scheme.Hom.comp_apply] at hx
  change (AbelianDouble.doubleMap k G).left
    ((translate k G a).hom.left x) ∈ D ↔
      (AbelianDouble.doubleMap k G).left x ∈ D
  rw [hx]

/-- The same invariance stated as equality of image sets, using that
translation is an isomorphism. -/
theorem two_torsion_image_preimage_eq [IsCommMonObj G]
    (a : 𝟙_ (Over (Spec (.of k))) ⟶ G) (ha : a ^ 2 = 1)
    (D : Set G.left) :
    (translate k G a).hom.left ''
        ((AbelianDouble.doubleMap k G).left ⁻¹' D) =
      (AbelianDouble.doubleMap k G).left ⁻¹' D := by
  let F := (translate k G a).hom.left
  let S := (AbelianDouble.doubleMap k G).left ⁻¹' D
  have hinv : F ⁻¹' S = S := two_torsion_preimage_invariant k G a ha D
  have hsurj : Function.Surjective F :=
    (inferInstance : Surjective F).surj
  change F '' S = S
  calc
    F '' S = F '' (F ⁻¹' S) := congrArg (fun T : Set G.left ↦ F '' T) hinv.symm
    _ = S := Set.image_preimage_eq S hsurj

set_option linter.style.haveILetI false in
/-- Translation of an actual codimension-one integral closed subset is again
the support of such a subset. -/
theorem translate_divisor_support [IsIntegral G.left]
    [LocallyOfFiniteType G.hom]
    (a : 𝟙_ (Over (Spec (.of k))) ⟶ G)
    (P : Pcf.SchemeDivisorPoint G.left) :
    ∃ Q : Pcf.SchemeDivisorPoint G.left,
      (translate k G a).hom.left '' closure ({P.1} : Set G.left) =
        closure ({Q.1} : Set G.left) := by
  letI (U : G.left.affineOpens) := Pcf.schemeAffineAlgebraOfField k G.hom U
  letI (U : G.left.affineOpens) :=
    Pcf.schemeAffineAlgebraOfField_finiteType k G.hom U
  letI : IsFinite (translate k G a).hom.left := inferInstance
  letI : IsDominant (translate k G a).hom.left := inferInstance
  exact ⟨P.mapFiniteDominantFiniteType (translate k G a).hom.left k,
    P.finiteImage_closure (translate k G a).hom.left k⟩

end Pcf.PaperP.AbelianTranslation
