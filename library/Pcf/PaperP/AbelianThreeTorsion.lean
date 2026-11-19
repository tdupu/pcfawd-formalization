/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.PaperP.AbelianCurve

/-!
# Choosing the three-torsion point in the periodic-curve example

In `paper-p.tex`, Example `ex:periodic-curve-no-divisor`, a nonzero point
`t ∈ S[3]` is chosen on a simple abelian surface. This module obtains that
point from the expected torsion cardinality `|S[3]| = 3⁴` and applies the
existing exact-period-two carrier theorem. The torsion count and surjectivity
of doubling on the elliptic factor are explicit geometric inputs.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory MonObj

namespace Pcf.PaperP.AbelianThreeTorsion

set_option linter.style.haveILetI false

universe u

variable (k : Type u) [Field k]
variable (H : Over (Spec (.of k))) [GrpObj H] [IsCommMonObj H]

/-- A rational `3`-torsion group of order `3⁴` contains a nonidentity point. -/
theorem exists_nonidentity_three_torsion
    (hcard : Nat.card (powMonoidHom
      (α := 𝟙_ (Over (Spec (.of k))) ⟶ H) 3).ker = 3 ^ 4) :
    ∃ t : 𝟙_ (Over (Spec (.of k))) ⟶ H, t ≠ 1 ∧ t ^ 3 = 1 := by
  haveI : Finite (powMonoidHom
      (α := 𝟙_ (Over (Spec (.of k))) ⟶ H) 3).ker :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  haveI : Nontrivial (powMonoidHom
      (α := 𝟙_ (Over (Spec (.of k))) ⟶ H) 3).ker :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; norm_num)
  obtain ⟨t, ht, hne⟩ := Subgroup.exists_ne_one_of_nontrivial
    (powMonoidHom (α := 𝟙_ (Over (Spec (.of k))) ⟶ H) 3).ker
  exact ⟨t, hne, by simpa only [MonoidHom.mem_ker, powMonoidHom_apply] using ht⟩

variable (G : Over (Spec (.of k))) [GrpObj G]

/-- A three-torsion count on the second factor supplies a closed
constant-coordinate subscheme with exact period two under product doubling.
This is a conditional part of `ex:periodic-curve-no-divisor`: the count and
surjectivity of first-factor doubling are not established here. -/
theorem exists_exact_period_two_carrier [IsAlgClosed k]
    [LocallyOfFiniteType H.hom]
    (hcard : Nat.card (powMonoidHom
      (α := 𝟙_ (Over (Spec (.of k))) ⟶ H) 3).ker = 3 ^ 4)
    (h2 : Function.Surjective (AbelianDouble.doubleMap k G).left) :
    ∃ t : 𝟙_ (Over (Spec (.of k))) ⟶ H,
      t ≠ 1 ∧ t ^ 3 = 1 ∧
      (AbelianDouble.doubleMap k (G ⊗ H)).left '' AbelianCurve.carrier k G H t ≠
        AbelianCurve.carrier k G H t ∧
      (AbelianDouble.doubleMap k (G ⊗ H) ≫
        AbelianDouble.doubleMap k (G ⊗ H)).left '' AbelianCurve.carrier k G H t =
          AbelianCurve.carrier k G H t := by
  obtain ⟨t, ht, h3⟩ := exists_nonidentity_three_torsion k H hcard
  obtain ⟨hfirst, hsecond⟩ := AbelianCurve.carrier_exact_period_two k G H t ht h3 h2
  exact ⟨t, ht, h3, hfirst, hsecond⟩

end Pcf.PaperP.AbelianThreeTorsion
