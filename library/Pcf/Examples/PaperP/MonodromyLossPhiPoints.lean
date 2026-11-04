/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.Examples.PaperP.MonodromyLossPhiScheme
public import Pcf.Examples.PaperP.MonodromyLossElliptic

/-!
# The scheme-level `φ` agrees with `P + ιP` on `k`-points (`ex:monodromy-loss`)

For `latex/paper-p.tex`, Example `ex:monodromy-loss`: the scheme morphism `phi : E ⟶ E`
(`MonodromyLossPhiScheme`) sends the `k`-point attached to an affine Weierstrass point `P = (x,y)`
with `x ≠ 0` to the `k`-point attached to the Weierstrass point `phi hi P = P + ιP`
(`MonodromyLossElliptic`), and the latter has the coordinates of the chart formula.

Bridge: the `k`-point `kpt` of the scheme `E` attached to an affine point is defined as
`Spec k ⟶ Spec A ⟶ E`. The converse identification (every `k`-point of `E` is of this form) is
not formalised; the points `O` and `(0,0)` (outside `D(x)`) are also not treated.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
namespace Pcf.Examples.PaperP.MonodromyLossCurve
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
universe u

section
variable (k : Type u) [Field k] [CharP k 3]

/-- The `k`-point of the scheme `E` attached to a nonsingular affine Weierstrass point. -/
noncomputable def kpt (x y : k)
    (h : (MonodromyLossElliptic.curve k).toAffine.Nonsingular x y) : Spec (.of k) ⟶ E k :=
  Spec.map (CommRingCat.ofHom
    (liftA k x y ((MonodromyLossElliptic.curve_nonsingular_iff k x y).mp h))) ≫ ιA k

variable (i : k) (hi : i ^ 2 = -1)

/-- **Point-level `φ` is the chart formula.** For `x ≠ 0`, `P + ιP = (i(x²-1)/x,
-(1+i) y (x²+1)/x²)`. -/
theorem phi_point_formula [DecidableEq k] (x y : k)
    (h : (MonodromyLossElliptic.curve k).toAffine.Nonsingular x y) (hx : x ≠ 0) :
    ∃ h' : (MonodromyLossElliptic.curve k).toAffine.Nonsingular (i * (x ^ 2 - 1) / x)
        (-(1 + i) * y * (x ^ 2 + 1) / x ^ 2),
      MonodromyLossElliptic.phi hi (.some x y h) = .some _ _ h' := by
  have hi0 := MonodromyLossElliptic.i_ne_zero hi
  have h2 := MonodromyLossElliptic.two_ne_zero' k
  have h3 := MonodromyLossElliptic.three_eq_zero k
  have hne : x ≠ -x := by
    intro e
    apply hx
    have : (2 : k) * x = 0 := by linear_combination e
    exact (mul_eq_zero.mp this).resolve_left h2
  have heq := (MonodromyLossElliptic.curve_nonsingular_iff k x y).mp h
  have hsum := WeierstrassCurve.Affine.Point.add_of_X_ne (h₁ := h)
    (h₂ := MonodromyLossElliptic.iota_nonsingular hi h) hne
  have hL : (MonodromyLossElliptic.curve k).toAffine.slope x (-x) y (i * y) =
      (y - i * y) / (x - -x) :=
    WeierstrassCurve.Affine.slope_of_X_ne hne
  have hx2 : x - -x ≠ 0 := sub_ne_zero.mpr hne
  have hX : (MonodromyLossElliptic.curve k).toAffine.addX x (-x)
      ((MonodromyLossElliptic.curve k).toAffine.slope x (-x) y (i * y)) =
      i * (x ^ 2 - 1) / x := by
    rw [hL]
    simp only [WeierstrassCurve.Affine.addX, MonodromyLossElliptic.curve]
    have : x - -x = 2 * x := by ring
    rw [this] at hx2 ⊢
    field_simp
    linear_combination (1 - i) ^ 2 * heq + (x ^ 3 - x) * hi - 2 * i * (x ^ 3 - x) * h3
  have hY : (MonodromyLossElliptic.curve k).toAffine.addY x (-x) y
      ((MonodromyLossElliptic.curve k).toAffine.slope x (-x) y (i * y)) =
      -(1 + i) * y * (x ^ 2 + 1) / x ^ 2 := by
    rw [WeierstrassCurve.Affine.addY, MonodromyLossElliptic.negY_eq,
      WeierstrassCurve.Affine.negAddY, hX, hL]
    have : x - -x = 2 * x := by ring
    rw [this]
    field_simp
    linear_combination y * (x ^ 2 - 1) * hi + y * (1 + i) * h3
  obtain ⟨hs, e⟩ : ∃ hs, MonodromyLossElliptic.phi hi (.some x y h) = .some _ _ hs :=
    ⟨_, hsum⟩
  exact ⟨_, e.trans (MonodromyLossElliptic.some_congr k hs hX hY)⟩

omit [CharP k 3] in
theorem liftA_algebraMap_self (x y : k) (h : y ^ 2 = x ^ 3 - x) (a : k) :
    liftA k x y h (algebraMap k (A k) a) = a := by
  rw [liftA_algebraMap]; rfl

/-- **The scheme-level `φ` agrees on `k`-points with `P ↦ P + ιP`.** For a nonsingular affine
point `P = (x,y)` with `x ≠ 0`, the Weierstrass point `phi hi P = P + ιP` is an affine point
`(x',y')`, and `kpt P ≫ phi = kpt (phi P)` as `k`-points of the scheme `E`. -/
theorem phi_kpt [DecidableEq k] (x y : k)
    (h : (MonodromyLossElliptic.curve k).toAffine.Nonsingular x y) (hx : x ≠ 0) :
    ∃ (x' y' : k) (h' : (MonodromyLossElliptic.curve k).toAffine.Nonsingular x' y'),
      MonodromyLossElliptic.phi hi (.some x y h) = .some x' y' h' ∧
        kpt k x y h ≫ phi k i hi = kpt k x' y' h' := by
  obtain ⟨h', hP⟩ := phi_point_formula k i hi x y h hx
  refine ⟨_, _, h', hP, ?_⟩
  have heq := (MonodromyLossElliptic.curve_nonsingular_iff k x y).mp h
  set ev := liftA k x y heq with hev
  have hu : IsUnit (ev (xA k)) := by
    rw [hev, liftA_x]; exact hx.isUnit
  set L : Ax k →+* k := IsLocalization.Away.lift (xA k) hu with hL
  have hLc : L.comp (algebraMap (A k) (Ax k)) = ev := by
    exact RingHom.ext fun a => IsLocalization.lift_eq _ a
  have hLx : L (algebraMap (A k) (Ax k) (xA k)) = x := by
    rw [← RingHom.comp_apply, hLc, hev, liftA_x]
  have hLy : L (algebraMap (A k) (Ax k) (yA k)) = y := by
    rw [← RingHom.comp_apply, hLc, hev, liftA_y]
  have hLu : L (invX k) = x⁻¹ := by
    have : L (invX k) * x = 1 := by
      rw [← hLx, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
    exact eq_inv_of_mul_eq_one_left this
  have hLk : ∀ a : k, L (algebraMap k (Ax k) a) = a := by
    intro a
    rw [IsScalarTower.algebraMap_apply k (A k) (Ax k), ← RingHom.comp_apply, hLc, hev]
    exact liftA_algebraMap_self k x y heq a
  have hLi := hLk i
  have key : L.comp (phi1 k i hi) =
      liftA k (i * (x ^ 2 - 1) / x) (-(1 + i) * y * (x ^ 2 + 1) / x ^ 2)
        ((MonodromyLossElliptic.curve_nonsingular_iff k _ _).mp h') := by
    apply A_ringHom_ext k
    · intro a
      refine ⟨?_, liftA_algebraMap_self k _ _ _ a⟩
      rw [RingHom.comp_apply, phi1_algebraMap]
      exact hLk a
    · rw [RingHom.comp_apply, liftA_x]
      simp only [phi1, liftA_x, map_mul, map_sub, map_pow, map_one, hLx, hLu, hLi]
      field_simp
    · rw [RingHom.comp_apply, liftA_y]
      simp only [phi1, liftA_y, map_mul, map_neg, map_add, map_pow, map_one, hLx, hLy,
        hLu, hLi]
      field_simp
  have hk : kpt k x y h = Spec.map (CommRingCat.ofHom L) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (A k) (Ax k))) ≫ ιA k := by
    rw [kpt, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hLc]
  rw [hk, Category.assoc, Category.assoc, phi_D_x, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, key]
  rfl

#print axioms phi_point_formula
#print axioms phi_kpt

end
end Pcf.Examples.PaperP.MonodromyLossCurve
