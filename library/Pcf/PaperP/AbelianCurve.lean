/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.PaperP.AbelianDouble
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Constant-coordinate subschemes in a product group scheme

For a group scheme `G` and a separated group scheme `H` over a field, the map
`G → G × H` with second coordinate a fixed rational point is a closed
immersion. The doubling map carries this immersion to the corresponding
immersion at the doubled point. This constructs the closed subscheme behind
the curve in `paper-p.tex`, `ex:periodic-curve-no-divisor`; its dimension and
codimension require additional hypotheses on the factors.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace Pcf.PaperP.AbelianCurve

universe u

variable (k : Type u) [Field k]
variable (G H : Over (Spec (.of k))) [GrpObj G] [GrpObj H]

/-- The constant-second-coordinate copy of `G` in `G × H`. -/
noncomputable def inclusion (t : 𝟙_ (Over (Spec (.of k))) ⟶ H) : G ⟶ G ⊗ H :=
  lift (𝟙 G) (toUnit G ≫ t)

omit [GrpObj G] [GrpObj H] in
@[simp]
theorem inclusion_fst (t : 𝟙_ (Over (Spec (.of k))) ⟶ H) :
    inclusion k G H t ≫ fst G H = 𝟙 G := by
  simp [inclusion]

omit [GrpObj G] [GrpObj H] in
@[simp]
theorem inclusion_snd (t : 𝟙_ (Over (Spec (.of k))) ⟶ H) :
    inclusion k G H t ≫ snd G H = toUnit G ≫ t := by
  simp [inclusion]

omit [GrpObj G] [GrpObj H] in
/-- A constant-coordinate copy is a closed subscheme when `H` is separated
over the base. -/
theorem inclusion_isClosedImmersion [IsSeparated H.hom]
    (t : 𝟙_ (Over (Spec (.of k))) ⟶ H) :
    IsClosedImmersion (inclusion k G H t).left := by
  have hsep : IsSeparated (fst G H).left := by
    simpa only [Over.fst_left] using
      (inferInstance : IsSeparated (pullback.fst G.hom H.hom))
  have hcomp : (inclusion k G H t).left ≫ (fst G H).left = 𝟙 G.left := by
    rw [← Over.comp_left, inclusion_fst]
    rfl
  have hclosed : IsClosedImmersion ((inclusion k G H t).left ≫ (fst G H).left) := by
    rw [hcomp]
    infer_instance
  exact IsClosedImmersion.of_comp (inclusion k G H t).left (fst G H).left

/-- Product doubling sends the constant-coordinate subscheme at `t` to the
one at `2t`, with doubling on the first factor. -/
theorem inclusion_double (t : 𝟙_ (Over (Spec (.of k))) ⟶ H) :
    inclusion k G H t ≫ AbelianDouble.doubleMap k (G ⊗ H) =
      AbelianDouble.doubleMap k G ≫
        inclusion k G H (t ≫ AbelianDouble.doubleMap k H) := by
  apply CartesianMonoidalCategory.hom_ext
  · calc
      (inclusion k G H t ≫ AbelianDouble.doubleMap k (G ⊗ H)) ≫ fst G H =
          (inclusion k G H t ≫ fst G H) ≫ AbelianDouble.doubleMap k G := by
        rw [Category.assoc, AbelianDouble.doubleMap_prod_fst, ← Category.assoc]
      _ = AbelianDouble.doubleMap k G := by rw [inclusion_fst, Category.id_comp]
      _ = (AbelianDouble.doubleMap k G ≫
          inclusion k G H (t ≫ AbelianDouble.doubleMap k H)) ≫ fst G H := by
        rw [Category.assoc, inclusion_fst, Category.comp_id]
  · calc
      (inclusion k G H t ≫ AbelianDouble.doubleMap k (G ⊗ H)) ≫ snd G H =
          (inclusion k G H t ≫ snd G H) ≫ AbelianDouble.doubleMap k H := by
        rw [Category.assoc, AbelianDouble.doubleMap_prod_snd, ← Category.assoc]
      _ = (toUnit G ≫ t) ≫ AbelianDouble.doubleMap k H := by rw [inclusion_snd]
      _ = AbelianDouble.doubleMap k G ≫
          (toUnit G ≫ (t ≫ AbelianDouble.doubleMap k H)) := by simp
      _ = (AbelianDouble.doubleMap k G ≫
          inclusion k G H (t ≫ AbelianDouble.doubleMap k H)) ≫ snd G H := by
        rw [Category.assoc, inclusion_snd]

/-- A nonidentity second coordinate makes the inclusion change after one
doubling. -/
theorem inclusion_ne_double (t : 𝟙_ (Over (Spec (.of k))) ⟶ H)
    (ht : t ≠ 1) :
    inclusion k G H t ≫ AbelianDouble.doubleMap k (G ⊗ H) ≠ inclusion k G H t := by
  intro heq
  have hs := congrArg (fun q : G ⟶ G ⊗ H ↦ q ≫ snd G H) heq
  have hs' : (toUnit G ≫ t) ≫ AbelianDouble.doubleMap k H = toUnit G ≫ t := by
    calc
      (toUnit G ≫ t) ≫ AbelianDouble.doubleMap k H =
          (inclusion k G H t ≫ AbelianDouble.doubleMap k (G ⊗ H)) ≫ snd G H := by
        calc
          (toUnit G ≫ t) ≫ AbelianDouble.doubleMap k H =
              (inclusion k G H t ≫ snd G H) ≫ AbelianDouble.doubleMap k H := by
            rw [inclusion_snd]
          _ = inclusion k G H t ≫ (snd G H ≫ AbelianDouble.doubleMap k H) := by
            rw [Category.assoc]
          _ = inclusion k G H t ≫
                (AbelianDouble.doubleMap k (G ⊗ H) ≫ snd G H) := by
            rw [AbelianDouble.doubleMap_prod_snd]
          _ = (inclusion k G H t ≫ AbelianDouble.doubleMap k (G ⊗ H)) ≫ snd G H := by
            rw [Category.assoc]
      _ = inclusion k G H t ≫ snd G H := hs
      _ = toUnit G ≫ t := inclusion_snd k G H t
  have ht' := congrArg (fun q : G ⟶ H ↦ η[G] ≫ q) hs'
  have ht'' : t ≫ AbelianDouble.doubleMap k H = t := by
    simpa [Category.assoc] using ht'
  exact AbelianDouble.point_double_ne_self k H t ht ht''

/-- The closed subscheme with a three-torsion second coordinate returns to
itself after two doublings, with multiplication by four on its source. -/
theorem inclusion_double_twice (t : 𝟙_ (Over (Spec (.of k))) ⟶ H)
    (h3 : t ^ 3 = 1) :
    inclusion k G H t ≫ AbelianDouble.doubleMap k (G ⊗ H) ≫
      AbelianDouble.doubleMap k (G ⊗ H) =
      AbelianDouble.doubleMap k G ≫ AbelianDouble.doubleMap k G ≫
        inclusion k G H t := by
  calc
    (inclusion k G H t ≫ AbelianDouble.doubleMap k (G ⊗ H)) ≫
        AbelianDouble.doubleMap k (G ⊗ H) =
        (AbelianDouble.doubleMap k G ≫
          inclusion k G H (t ≫ AbelianDouble.doubleMap k H)) ≫
            AbelianDouble.doubleMap k (G ⊗ H) := by rw [inclusion_double]
    _ = AbelianDouble.doubleMap k G ≫
          (inclusion k G H (t ≫ AbelianDouble.doubleMap k H) ≫
            AbelianDouble.doubleMap k (G ⊗ H)) := by rw [Category.assoc]
    _ = AbelianDouble.doubleMap k G ≫
          (AbelianDouble.doubleMap k G ≫
            inclusion k G H
              ((t ≫ AbelianDouble.doubleMap k H) ≫ AbelianDouble.doubleMap k H)) := by
      rw [inclusion_double]
    _ = AbelianDouble.doubleMap k G ≫ AbelianDouble.doubleMap k G ≫
          inclusion k G H t := by
      simp only [Category.assoc, AbelianDouble.point_four_of_three_torsion k H t h3]

/-- The underlying point set of the constant-coordinate closed subscheme. -/
noncomputable def carrier (t : 𝟙_ (Over (Spec (.of k))) ⟶ H) :
    Set (G ⊗ H).left := Set.range (inclusion k G H t).left

omit [GrpObj G] [GrpObj H] in
/-- Every point of the constant-coordinate subscheme projects to its chosen
point of the second factor. -/
theorem snd_of_mem_carrier (t : 𝟙_ (Over (Spec (.of k))) ⟶ H)
    {x : (G ⊗ H).left} (hx : x ∈ carrier k G H t) :
    (snd G H).left x = t.left (IsLocalRing.closedPoint k) := by
  obtain ⟨y, rfl⟩ := hx
  have hm := congrArg (fun q : G ⟶ H ↦ q.left) (inclusion_snd k G H t)
  have h := congrArg (fun q : G.left ⟶ H.left ↦ q y) hm
  simpa only [Over.comp_left, Over.toUnit_left, Scheme.Hom.comp_apply,
    TopCat.coe_comp, Function.comp_apply,
    Subsingleton.elim (G.hom y) (IsLocalRing.closedPoint k)] using h

omit [GrpObj H] in
/-- Distinct chosen geometric points give different underlying image sets. -/
theorem carrier_ne_of_point_ne
    (s t : 𝟙_ (Over (Spec (.of k))) ⟶ H)
    (hst : s.left (IsLocalRing.closedPoint k) ≠
      t.left (IsLocalRing.closedPoint k)) :
    carrier k G H s ≠ carrier k G H t := by
  intro h
  let y : (G ⊗ H).left := (inclusion k G H s).left
    (η[G].left (IsLocalRing.closedPoint k))
  have hys : y ∈ carrier k G H s := ⟨_, rfl⟩
  have hyt : y ∈ carrier k G H t := h ▸ hys
  exact hst ((snd_of_mem_carrier k G H s hys).symm.trans
    (snd_of_mem_carrier k G H t hyt))

/-- Over an algebraically closed field, a nonidentity rational point and its
double define distinct constant-coordinate image sets. -/
theorem carrier_ne_double [IsAlgClosed k] [LocallyOfFiniteType H.hom]
    (t : 𝟙_ (Over (Spec (.of k))) ⟶ H) (ht : t ≠ 1) :
    carrier k G H t ≠ carrier k G H
      (t ≫ AbelianDouble.doubleMap k H) := by
  apply carrier_ne_of_point_ne k G H
  intro heq
  have hleft : t.left = (t ≫ AbelianDouble.doubleMap k H).left :=
    ext_of_apply_closedPoint_eq H.hom (by simp)
      (by simp) heq
  have h : t = t ≫ AbelianDouble.doubleMap k H :=
    Over.OverMorphism.ext hleft
  exact (AbelianDouble.point_double_ne_self k H t ht) h.symm

/-- Surjective doubling on the first factor sends the underlying image of the
constant-coordinate subscheme at `t` onto the one at `2t`. -/
theorem carrier_double (t : 𝟙_ (Over (Spec (.of k))) ⟶ H)
    (h2 : Function.Surjective (AbelianDouble.doubleMap k G).left) :
    (AbelianDouble.doubleMap k (G ⊗ H)).left '' carrier k G H t =
      carrier k G H (t ≫ AbelianDouble.doubleMap k H) := by
  have hm := congrArg (fun q : G ⟶ G ⊗ H ↦ q.left)
    (inclusion_double k G H t)
  have hfunc :
      (AbelianDouble.doubleMap k (G ⊗ H)).left ∘ (inclusion k G H t).left =
        (inclusion k G H (t ≫ AbelianDouble.doubleMap k H)).left ∘
          (AbelianDouble.doubleMap k G).left := by
    funext x
    simpa only [Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp,
      Function.comp_apply] using congrArg (fun q : G.left ⟶ (G ⊗ H).left ↦ q x) hm
  change (AbelianDouble.doubleMap k (G ⊗ H)).left ''
    Set.range (inclusion k G H t).left =
      Set.range (inclusion k G H (t ≫ AbelianDouble.doubleMap k H)).left
  rw [← Set.range_comp, hfunc, Set.range_comp,
    Set.range_eq_univ.mpr h2, Set.image_univ]

/-- If multiplication by four on the first factor is surjective, the
three-torsion constant-coordinate subscheme has a two-step invariant
underlying set. -/
theorem carrier_double_twice (t : 𝟙_ (Over (Spec (.of k))) ⟶ H)
    (h3 : t ^ 3 = 1)
    (h4 : Function.Surjective
      (AbelianDouble.doubleMap k G ≫ AbelianDouble.doubleMap k G).left) :
    (AbelianDouble.doubleMap k (G ⊗ H) ≫
        AbelianDouble.doubleMap k (G ⊗ H)).left '' carrier k G H t =
      carrier k G H t := by
  have hm := congrArg (fun q : G ⟶ G ⊗ H ↦ q.left)
    (inclusion_double_twice k G H t h3)
  have hfunc :
      (AbelianDouble.doubleMap k (G ⊗ H) ≫
          AbelianDouble.doubleMap k (G ⊗ H)).left ∘ (inclusion k G H t).left =
        (inclusion k G H t).left ∘
          (AbelianDouble.doubleMap k G ≫ AbelianDouble.doubleMap k G).left := by
    funext x
    simpa only [Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp,
      Function.comp_apply] using congrArg (fun q : G.left ⟶ (G ⊗ H).left ↦ q x) hm
  change (AbelianDouble.doubleMap k (G ⊗ H) ≫
      AbelianDouble.doubleMap k (G ⊗ H)).left ''
    Set.range (inclusion k G H t).left = Set.range (inclusion k G H t).left
  rw [← Set.range_comp, hfunc, Set.range_comp,
    Set.range_eq_univ.mpr h4, Set.image_univ]

/-- Under the geometric hypotheses needed for the image calculation, the
closed subscheme at a nonidentity three-torsion point has exact period two as
an underlying point set. -/
theorem carrier_exact_period_two [IsAlgClosed k]
    [LocallyOfFiniteType H.hom]
    (t : 𝟙_ (Over (Spec (.of k))) ⟶ H)
    (ht : t ≠ 1) (h3 : t ^ 3 = 1)
    (h2 : Function.Surjective (AbelianDouble.doubleMap k G).left) :
    (AbelianDouble.doubleMap k (G ⊗ H)).left '' carrier k G H t ≠
        carrier k G H t ∧
      (AbelianDouble.doubleMap k (G ⊗ H) ≫
        AbelianDouble.doubleMap k (G ⊗ H)).left '' carrier k G H t =
          carrier k G H t := by
  have h4 : Function.Surjective
      (AbelianDouble.doubleMap k G ≫ AbelianDouble.doubleMap k G).left := by
    simpa only [Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp] using
      h2.comp h2
  constructor
  · rw [carrier_double k G H t h2]
    exact (carrier_ne_double k G H t ht).symm
  · exact carrier_double_twice k G H t h3 h4

end Pcf.PaperP.AbelianCurve
