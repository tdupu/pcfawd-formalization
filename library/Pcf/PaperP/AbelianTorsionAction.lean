/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.PaperP.AbelianTorsionDecomposition
public import Pcf.PaperP.PeriodicDivisorTorsion
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subgroup.Actions

/-!
# Torsion translations as an action on divisor supports

The source proof of `paper-p.tex`, Example `ex:periodic-curve-no-divisor`,
counts the orbit and stabilizer of a divisor under translations by `X[m]`.
Here rational points of a commutative group scheme act on its underlying
scheme points and hence on subsets. The numerical orbit-stabilizer theorem
can then be applied to the actual torsion-translation action. The required
torsion and orbit cardinalities remain geometric inputs.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open TopologicalSpace
open scoped Pointwise

namespace Pcf.PaperP.AbelianTorsionAction

set_option linter.style.haveILetI false

universe u

variable (k : Type u) [Field k]
variable (G : Over (Spec (.of k))) [GrpObj G] [IsCommMonObj G]

/-- Successive translations compose by multiplication of their rational
points. The order of the factors is immaterial for a commutative group
scheme. -/
theorem translate_mul
    (a b : 𝟙_ (Over (Spec (.of k))) ⟶ G) :
    (AbelianTranslation.translate k G b).hom ≫
      (AbelianTranslation.translate k G a).hom =
        (AbelianTranslation.translate k G (a * b)).hom := by
  have hconst : toUnit G ≫ (a * b) =
      (toUnit G ≫ a) * (toUnit G ≫ b) := comp_mul _ _ _
  calc
    (AbelianTranslation.translate k G b).hom ≫
        (AbelianTranslation.translate k G a).hom =
      (AbelianTranslation.translate k G b).hom * (toUnit G ≫ a) :=
        AbelianTranslation.point_translate k G a _
    _ = ((𝟙 G) * (toUnit G ≫ b)) * (toUnit G ≫ a) := by
      rw [show (AbelianTranslation.translate k G b).hom =
        (𝟙 G) * (toUnit G ≫ b) by
          simpa using AbelianTranslation.point_translate k G b (𝟙 G)]
    _ = (𝟙 G) * (toUnit G ≫ (a * b)) := by
      rw [hconst]
      ac_rfl
    _ = (AbelianTranslation.translate k G (a * b)).hom := by
      simpa using (AbelianTranslation.point_translate k G (a * b) (𝟙 G)).symm

/-- Rational points of a commutative group scheme act on its underlying
scheme points by translation. -/
@[instance_reducible]
noncomputable def translationAction :
    MulAction (𝟙_ (Over (Spec (.of k))) ⟶ G) G.left where
  smul a x := (AbelianTranslation.translate k G a).hom.left x
  one_smul x := by
    have h : (AbelianTranslation.translate k G
        (1 : 𝟙_ (Over (Spec (.of k))) ⟶ G)).hom = 𝟙 G := by
      rw [← MonObj.one_eq_one G]
      simp [AbelianTranslation.translate, GrpObj.mulRight_one]
    change (AbelianTranslation.translate k G
      (1 : 𝟙_ (Over (Spec (.of k))) ⟶ G)).hom.left x = x
    rw [h]
    rfl
  mul_smul a b x := by
    change (AbelianTranslation.translate k G (a * b)).hom.left x =
      (AbelianTranslation.translate k G a).hom.left
        ((AbelianTranslation.translate k G b).hom.left x)
    have hm := translate_mul k G a b
    have hmleft := congrArg (fun f : G ⟶ G ↦ f.left) hm
    have hx := congrArg (fun f : G.left ⟶ G.left ↦ f x) hmleft
    simpa only [Over.comp_left, Scheme.Hom.comp_apply] using hx.symm

/-- The subgroup of rational `2^r`-torsion points acts on subsets of the
underlying scheme by translation. -/
@[instance_reducible]
noncomputable def torsionSetAction (r : ℕ) :
    MulAction
      (powMonoidHom (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)).ker
      (Set G.left) := by
  letI : MulAction (𝟙_ (Over (Spec (.of k))) ⟶ G) G.left :=
    translationAction k G
  infer_instance

/-- The action of a torsion point on a set is the image under its actual
scheme translation automorphism. -/
theorem torsion_smul_set_eq_image (r : ℕ)
    (a : (powMonoidHom
      (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)).ker)
    (D : Set G.left) :
    letI : MulAction
      (powMonoidHom (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)).ker
      (Set G.left) := torsionSetAction k G r
    a • D = (AbelianTranslation.translate k G (a : _)).hom.left '' D := by
  letI : MulAction
      (powMonoidHom (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)).ker
      (Set G.left) := torsionSetAction k G r
  rfl

/-- The stabilizer in the torsion action is exactly the collection of
torsion translations preserving the chosen scheme-point set. -/
theorem mem_torsion_stabilizer_iff (r : ℕ)
    (a : (powMonoidHom
      (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)).ker)
    (D : Set G.left) :
    letI : MulAction
      (powMonoidHom (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)).ker
      (Set G.left) := torsionSetAction k G r
    a ∈ MulAction.stabilizer _ D ↔
      (AbelianTranslation.translate k G (a : _)).hom.left '' D = D := by
  letI : MulAction
      (powMonoidHom (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)).ker
      (Set G.left) := torsionSetAction k G r
  rw [MulAction.mem_stabilizer_iff, torsion_smul_set_eq_image k G r a D]

/-- The manuscript's numerical orbit-stabilizer step, now applied to
the torsion-translation action on actual scheme-point sets. The torsion
and orbit cardinalities are explicit inputs. -/
theorem card_torsion_stabilizer_of_card_orbit (r m : ℕ) (hm : 0 < m)
    [Fintype (powMonoidHom
      (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)).ker]
    (D : Set G.left)
    (hK : Fintype.card (powMonoidHom
      (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)).ker = m ^ 6)
    (hOrbit :
      letI : MulAction
        (powMonoidHom (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)).ker
        (Set G.left) := torsionSetAction k G r
      Nat.card (MulAction.orbit
        (powMonoidHom (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)).ker D) = m ^ 2) :
    letI : MulAction
      (powMonoidHom (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)).ker
      (Set G.left) := torsionSetAction k G r
    Nat.card (MulAction.stabilizer
      (powMonoidHom (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)).ker D) = m ^ 4 := by
  letI : MulAction
      (powMonoidHom (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)).ker
      (Set G.left) := torsionSetAction k G r
  exact PeriodicDivisor.card_stabilizer_of_card_orbit D m hm hK hOrbit

/-- Supports of integral effective divisors on the group scheme. -/
def divisorSupports : Set (Set G.left) :=
  {D | ∃ P : Pcf.SchemeDivisorPoint G.left,
    D = closure ({P.1} : Set G.left)}

/-- The torsion-translation action preserves supports of actual integral
effective divisors when the group scheme is integral and locally of finite
type over the field. -/
theorem torsion_smul_divisor_support [IsIntegral G.left]
    [LocallyOfFiniteType G.hom] (r : ℕ)
    (a : (powMonoidHom
      (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)).ker)
    (D : Set G.left) (hD : D ∈ divisorSupports k G) :
    letI : MulAction
      (powMonoidHom (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)).ker
      (Set G.left) := torsionSetAction k G r
    a • D ∈ divisorSupports k G := by
  letI : MulAction
      (powMonoidHom (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)).ker
      (Set G.left) := torsionSetAction k G r
  obtain ⟨P, hP⟩ := hD
  subst D
  obtain ⟨Q, hQ⟩ := AbelianTranslation.translate_divisor_support k G (a : _) P
  exact ⟨Q, (torsion_smul_set_eq_image k G r a _).trans hQ⟩

end Pcf.PaperP.AbelianTorsionAction
