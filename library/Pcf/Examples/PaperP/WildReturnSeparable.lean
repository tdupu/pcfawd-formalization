/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.Examples.PaperP.WildNotAllTheWayDown
public import Pcf.Examples.PaperP.WildGlobalPCF

/-!
# Generic separability of the wild example's line return

`paper-p.tex`, `rem:sharpness` item (2) and `ex:wild`: in the coordinate
`t = y/z` on `H₀` the restriction is `h(t) = t^(p+1) + c`, "a separable map
with `h'(t) = t^p`".  Only `p + 1 ≠ 0` in `k` is used (no condition on `c`;
transcendence of `c` is needed only for the non-PCF assertion).
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MvPolynomial
namespace Pcf.Examples.PaperP.Wild
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
attribute [local instance] MvPolynomial.gradedAlgebra
variable (k : Type*) [Field k] (p : ℕ) (c : k)

local instance lineReturnFiniteS : IsFinite (lineReturnMap k p c) :=
  Pcf.paperPFormsProjective_isFinite _ _ _ _ _
local instance lineReturnDominantS : IsDominant (lineReturnMap k p c) := by
  unfold lineReturnMap
  infer_instance

theorem lineGenericPoint_ideal :
    (genericPoint (Proj (lineGrading k))).asHomogeneousIdeal = ⊥ := by
  have : genericPoint (Proj (lineGrading k)) =
      Pcf.paperPProjectiveGenericPoint (K := k) (n := 1) := by
    apply (genericPoint_spec (Proj (lineGrading k))).eq
    exact Pcf.paperPProjectiveGenericPoint_closure (K := k) (n := 1)
  rw [this]
  rfl

/-- The line return `h(t) = t^(p+1) + c` on `H₀ ≅ ℙ¹` is generically separable.

`paper-p.tex` correspondence: Remark 1.3 (`rem:sharpness`) item (2) and
Example 4.5 (`ex:wild`). -/
theorem lineReturnMap_isGenericallySeparable [Fact p.Prime] [CharP k p] :
    Pcf.IsGenericallySeparable (lineReturnMap k p c) := by
  apply Pcf.isGenericallySeparable_of_formallyEtale_generic
  have hd : ((p + 1 : ℕ) : k) ≠ 0 := by simp [CharP.cast_eq_zero]
  apply (Pcf.paperPFormsProjective_stalk_formallyEtale_iff (lineForms k p c) (p + 1) (by omega)
    (lineForms_homogeneous k p c) (lineForms_cover k p c) hd _).mpr
  rw [lineGenericPoint_ideal]
  change Matrix.det (fun i j => pderiv j (lineForms k p c i)) ∉ (⊥ : Ideal (LineCoords k))
  rw [lineJacobian_det]
  have hd' : (p + 1 : k) ≠ 0 := by exact_mod_cast hd
  simp only [Submodule.mem_bot, smul_eq_C_mul, mul_eq_zero, map_eq_zero, hd', false_or,
    pow_eq_zero_iff', lu, lv]
  simp [X_ne_zero, Fact.out (p := p.Prime) |>.ne_zero]

#print axioms lineReturnMap_isGenericallySeparable

end Pcf.Examples.PaperP.Wild
