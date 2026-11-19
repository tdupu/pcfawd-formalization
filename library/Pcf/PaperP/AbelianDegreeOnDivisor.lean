/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.Tactic.Ring

/-!
# Degree of multiplication on a periodic divisor

For `paper-p.tex`, Example `ex:periodic-curve-no-divisor`, lines 1144–1148:
for a symmetric ample `L`, `[m]^*L ≃ L^{⊗ m²}`, and the projection formula
gives `deg([m]|_D) (D · L²) = D · ([m]^*L)² = m⁴ (D · L²)`; positivity of
`D · L²` yields `deg([m]|_D) = m⁴`.

This module proves that deduction with the geometric inputs abstracted.
The Picard group is an additive group `P`, the pairing `L, L' ↦ D · L · L'`
is a `ℤ`-bilinear form `β` on `P`, and `[m]^*` is a map `φ` on `P`. The
theorem of the cube (`φ L = m² • L`), the projection formula and positivity
are explicit hypotheses. Nothing here constructs line bundles, ampleness or
intersection numbers on an abelian threefold.
-/

@[expose] public section

namespace Pcf.PaperP.AbelianDegreeOnDivisor

variable {P : Type*} [AddCommGroup P]

/-- If `φ L = m² • L`, then `β (φ L) (φ L) = m⁴ β L L` for a bilinear `β`. -/
theorem bilin_pullback_square (β : LinearMap.BilinForm ℤ P) (L : P) (m : ℕ)
    (φL : P) (hcube : φL = ((m : ℤ) ^ 2) • L) :
    β φL φL = (m : ℤ) ^ 4 * β L L := by
  subst hcube
  rw [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
  ring

/-- Source lines 1144–1148, with the geometric inputs explicit: the theorem
of the cube `hcube`, the projection formula `hproj` for `[m] : D → D`, and
positivity `hpos` of `D · L²` give `deg([m]|_D) = m⁴`. -/
theorem degree_eq_pow_four (β : LinearMap.BilinForm ℤ P) (L φL : P)
    (m deg : ℕ)
    (hcube : φL = ((m : ℤ) ^ 2) • L)
    (hproj : β φL φL = (deg : ℤ) * β L L)
    (hpos : 0 < β L L) :
    deg = m ^ 4 := by
  have h := bilin_pullback_square β L m φL hcube
  rw [hproj] at h
  have h' : (deg : ℤ) = (m : ℤ) ^ 4 := mul_right_cancel₀ hpos.ne' h
  exact_mod_cast h'

end Pcf.PaperP.AbelianDegreeOnDivisor
