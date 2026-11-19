/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.PaperP.AbelianTorsionAction
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-!
# Finiteness of rational torsion for finite doubling

For the periodic-divisor example in `paper-p.tex`, finite multiplication by
`2^r` implies its rational torsion subgroup is finite. The proof maps each
torsion section to its closed point in the finite fibre over the identity.
This does not calculate the subgroup's cardinality.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace Pcf.PaperP.AbelianTorsionFinite

set_option linter.style.haveILetI false

universe u

variable (k : Type u) [Field k] [IsAlgClosed k]
variable (G : Over (Spec (.of k))) [GrpObj G] [IsCommMonObj G]

omit [IsAlgClosed k] [IsCommMonObj G] in
/-- Finiteness of doubling is inherited by every iterate. -/
theorem isFinite_doubleIter
    [IsFinite (AbelianDouble.doubleMap k G).left] (r : ℕ) :
    IsFinite (AbelianTranslationIterate.doubleIter k G r).left := by
  induction r with
  | zero =>
      simp only [AbelianTranslationIterate.doubleIter_zero, Over.id_left]
      infer_instance
  | succ r ih =>
      letI : IsFinite (AbelianTranslationIterate.doubleIter k G r).left := ih
      rw [AbelianTranslationIterate.doubleIter_succ, Over.comp_left]
      infer_instance

/-- A finite iterated-doubling morphism has a finite group of rational
`2^r`-torsion points. -/
theorem finite_torsion_of_finite_doubleIter
    [LocallyOfFiniteType G.hom] (r : ℕ)
    [IsFinite (AbelianTranslationIterate.doubleIter k G r).left] :
    Finite (powMonoidHom
      (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)).ker := by
  let F := (AbelianTranslationIterate.doubleIter k G r).left
  let e : G.left := η[G].left (IsLocalRing.closedPoint k)
  have hfinite : (F ⁻¹' {e}).Finite := F.finite_preimage_singleton e
  letI : Finite {x : G.left // x ∈ F ⁻¹' {e}} := hfinite.to_subtype
  let j : (powMonoidHom
      (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)).ker →
      {x : G.left // x ∈ F ⁻¹' {e}} := fun a ↦ ⟨a.1.left (IsLocalRing.closedPoint k), by
    have ha : (a.1 ≫ AbelianTranslationIterate.doubleIter k G r) = 1 := by
      rw [AbelianTranslationIterate.point_doubleIter]
      exact MonoidHom.mem_ker.mp a.property
    have hm := congrArg
      (fun p : 𝟙_ (Over (Spec (.of k))) ⟶ G ↦
        p.left (IsLocalRing.closedPoint k)) ha
    change F (a.1.left (IsLocalRing.closedPoint k)) = e
    calc
      F (a.1.left (IsLocalRing.closedPoint k)) =
          (a.1 ≫ AbelianTranslationIterate.doubleIter k G r).left
            (IsLocalRing.closedPoint k) := by
        exact (Scheme.Hom.comp_apply a.1.left F
          (IsLocalRing.closedPoint k)).symm
      _ = (1 : 𝟙_ (Over (Spec (.of k))) ⟶ G).left
            (IsLocalRing.closedPoint k) := hm
      _ = e := by rw [← MonObj.one_eq_one G]⟩
  apply Finite.of_injective j
  intro a b hab
  apply Subtype.ext
  apply Over.OverMorphism.ext
  apply ext_of_apply_closedPoint_eq G.hom a.1.w b.1.w
  exact congrArg Subtype.val hab

/-- If doubling itself is finite, then every rational `2^r`-torsion
subgroup is finite. -/
theorem finite_torsion_of_finite_double
    [LocallyOfFiniteType G.hom]
    [IsFinite (AbelianDouble.doubleMap k G).left] (r : ℕ) :
    Finite (powMonoidHom
      (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)).ker := by
  letI : IsFinite (AbelianTranslationIterate.doubleIter k G r).left :=
    isFinite_doubleIter k G r
  exact finite_torsion_of_finite_doubleIter k G r

/-- The geometric finiteness of doubling supplies the finite group required
for the torsion orbit-stabilizer calculation. Its cardinality and the orbit
cardinality are still explicit inputs. -/
theorem card_torsion_stabilizer_of_finite_double
    [LocallyOfFiniteType G.hom]
    [IsFinite (AbelianDouble.doubleMap k G).left]
    (r m : ℕ) (hm : 0 < m) (D : Set G.left)
    (hK : Nat.card (powMonoidHom
      (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)).ker = m ^ 6)
    (hOrbit :
      letI : MulAction
        (powMonoidHom (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)).ker
        (Set G.left) := AbelianTorsionAction.torsionSetAction k G r
      Nat.card (MulAction.orbit
        (powMonoidHom (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)).ker D) = m ^ 2) :
    letI : MulAction
      (powMonoidHom (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)).ker
      (Set G.left) := AbelianTorsionAction.torsionSetAction k G r
    Nat.card (MulAction.stabilizer
      (powMonoidHom (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)).ker D) = m ^ 4 := by
  letI : Finite (powMonoidHom
      (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)).ker :=
    finite_torsion_of_finite_double k G r
  letI : Fintype (powMonoidHom
      (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)).ker := Fintype.ofFinite _
  have hK' : Fintype.card (powMonoidHom
      (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)).ker = m ^ 6 := by
    simpa only [Nat.card_eq_fintype_card] using hK
  exact AbelianTorsionAction.card_torsion_stabilizer_of_card_orbit
    k G r m hm D hK' hOrbit

end Pcf.PaperP.AbelianTorsionFinite
