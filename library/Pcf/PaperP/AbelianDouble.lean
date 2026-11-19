/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Mathlib.AlgebraicGeometry.Group.Abelian
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-!
# Doubling on a group scheme

The multiplication-by-two morphism of any group object over `Spec k` is the
diagonal followed by the group law. On each test-scheme-valued point, it is
the group square. This supplies the categorical `[2]` map needed for
`paper-p.tex`, `ex:periodic-curve-no-divisor`, without asserting its finite
étaleness or identifying a particular abelian variety.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace Pcf.PaperP.AbelianDouble

universe u

variable (k : Type u) [Field k]
variable (G : Over (Spec (.of k))) [GrpObj G]

/-- The scheme-level multiplication-by-two map of a group object over `k`. -/
noncomputable def doubleMap : G ⟶ G := lift (𝟙 G) (𝟙 G) ≫ μ[G]

/-- Doubling on a test-scheme-valued point is the group square. -/
theorem point_double {T : Over (Spec (.of k))} (p : T ⟶ G) :
    p ≫ doubleMap k G = p * p := by
  simp only [doubleMap, Hom.mul_def, ← Category.assoc, comp_lift,
    Category.comp_id]

/-- Doubling commutes with any homomorphism of group objects. -/
theorem doubleMap_natural {H : Over (Spec (.of k))} [GrpObj H]
    (f : G ⟶ H) [IsMonHom f] :
    doubleMap k G ≫ f = f ≫ doubleMap k H := by
  change ((𝟙 G) * (𝟙 G)) ≫ f = f ≫ ((𝟙 H) * (𝟙 H))
  rw [MonObj.mul_comp, MonObj.comp_mul]
  simp

/-- Doubling on a product group scheme projects to doubling on the first
factor. -/
theorem doubleMap_prod_fst (H : Over (Spec (.of k))) [GrpObj H] :
    doubleMap k (G ⊗ H) ≫ fst G H = fst G H ≫ doubleMap k G :=
  doubleMap_natural k (G ⊗ H) (fst G H)

/-- Doubling on a product group scheme projects to doubling on the second
factor. -/
theorem doubleMap_prod_snd (H : Over (Spec (.of k))) [GrpObj H] :
    doubleMap k (G ⊗ H) ≫ snd G H = snd G H ≫ doubleMap k H :=
  doubleMap_natural k (G ⊗ H) (snd G H)

/-- Doubling on a product group scheme is the product of the two doubling
morphisms, as an equality of morphisms over the base. -/
theorem doubleMap_prod (H : Over (Spec (.of k))) [GrpObj H] :
    doubleMap k (G ⊗ H) = doubleMap k G ⊗ₘ doubleMap k H := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [doubleMap_prod_fst, tensorHom_fst]
  · rw [doubleMap_prod_snd, tensorHom_snd]

/-- On a product section, the scheme-level doubling map acts in each
coordinate separately. -/
theorem product_point_double (H : Over (Spec (.of k))) [GrpObj H]
    {T : Over (Spec (.of k))} (e : T ⟶ G) (t : T ⟶ H) :
    lift e t ≫ doubleMap k (G ⊗ H) =
      lift (e ≫ doubleMap k G) (t ≫ doubleMap k H) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, doubleMap_prod_fst, ← Category.assoc, lift_fst]
    simp only [lift_fst]
  · rw [Category.assoc, doubleMap_prod_snd, ← Category.assoc, lift_snd]
    simp only [lift_snd]

/-- Two iterations of the group-scheme doubling map act by the fourth power
on every test-scheme-valued point. -/
theorem point_four {T : Over (Spec (.of k))} (p : T ⟶ G) :
    p ≫ doubleMap k G ≫ doubleMap k G = p ^ 4 := by
  rw [← Category.assoc, point_double k G p, point_double k G (p * p)]
  calc
    (p * p) * (p * p) = (p ^ 2) ^ 2 := by rw [pow_two, pow_two]
    _ = p ^ (2 * 2) := by rw [pow_mul]
    _ = p ^ 4 := by congr 1

/-- A nonidentity test-scheme-valued point is not fixed by doubling. -/
theorem point_double_ne_self {T : Over (Spec (.of k))} (p : T ⟶ G)
    (hp : p ≠ 1) : p ≫ doubleMap k G ≠ p := by
  rw [point_double k G p]
  intro h
  have hp1 : p = 1 := by
    apply mul_left_cancel (a := p)
    calc
      p * p = p := h
      _ = p * 1 := (mul_one p).symm
  exact hp hp1

/-- A three-torsion point returns after two doublings. -/
theorem point_four_of_three_torsion {T : Over (Spec (.of k))} (p : T ⟶ G)
    (h3 : p ^ 3 = 1) :
    p ≫ doubleMap k G ≫ doubleMap k G = p := by
  rw [point_four k G p]
  change p ^ (3 + 1) = p
  rw [pow_succ, h3]
  exact one_mul p

/-- A nonidentity three-torsion section of a group scheme has exact period two
under the scheme-level doubling morphism. -/
theorem point_exact_period_two {T : Over (Spec (.of k))} (p : T ⟶ G)
    (hp : p ≠ 1) (h3 : p ^ 3 = 1) :
    p ≫ doubleMap k G ≠ p ∧
      p ≫ doubleMap k G ≫ doubleMap k G = p :=
  ⟨point_double_ne_self k G p hp, point_four_of_three_torsion k G p h3⟩

/-- For a product section with a three-torsion second coordinate, the
two-step return is fourth power on the first coordinate and identity on
the second. -/
theorem product_point_return (H : Over (Spec (.of k))) [GrpObj H]
    {T : Over (Spec (.of k))} (e : T ⟶ G) (t : T ⟶ H)
    (h3 : t ^ 3 = 1) :
    lift e t ≫ doubleMap k (G ⊗ H) ≫ doubleMap k (G ⊗ H) =
      lift (e ^ 4) t := by
  calc
    (lift e t ≫ doubleMap k (G ⊗ H)) ≫ doubleMap k (G ⊗ H) =
        lift (e ≫ doubleMap k G) (t ≫ doubleMap k H) ≫
          doubleMap k (G ⊗ H) := by rw [product_point_double]
    _ = lift ((e ≫ doubleMap k G) ≫ doubleMap k G)
          ((t ≫ doubleMap k H) ≫ doubleMap k H) :=
      product_point_double k G H (e ≫ doubleMap k G) (t ≫ doubleMap k H)
    _ = lift (e ^ 4) t := by
      rw [Category.assoc, Category.assoc, point_four k G e,
        point_four_of_three_torsion k H t h3]

/-- A product section whose second coordinate is nonidentity three-torsion
has exact period two under product doubling. -/
theorem product_point_exact_period_two (H : Over (Spec (.of k))) [GrpObj H]
    {T : Over (Spec (.of k))} (e : T ⟶ G) (t : T ⟶ H)
    (ht : t ≠ 1) (h3 : t ^ 3 = 1) :
    lift e t ≫ doubleMap k (G ⊗ H) ≠ lift e t ∧
      lift e t ≫ doubleMap k (G ⊗ H) ≫ doubleMap k (G ⊗ H) =
        lift (e ^ 4) t := by
  constructor
  · intro h
    rw [product_point_double] at h
    have hs := congrArg (fun q : T ⟶ G ⊗ H ↦ q ≫ snd G H) h
    simp only [lift_snd] at hs
    exact (point_double_ne_self k H t ht) hs
  · exact product_point_return k G H e t h3

end Pcf.PaperP.AbelianDouble
