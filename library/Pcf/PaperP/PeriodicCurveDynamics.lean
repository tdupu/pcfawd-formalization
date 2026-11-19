/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Set.Image

/-!
# Group-theoretic dynamics of the periodic curve example

These lemmas isolate the elementary dynamics of `E × {t}` under doubling.
They do not assert that an abstract group is an abelian variety or classify
its integral effective divisors. That geometric classification is the
remaining unformalized part of `ex:periodic-curve-no-divisor`.
-/

@[expose] public section

namespace Pcf.PaperP.PeriodicCurve

variable (E S : Type*) [AddCommGroup E] [AddCommGroup S]

def double (p : E × S) : E × S := (2 • p.1, 2 • p.2)

def curve (t : S) : Set (E × S) := {p | p.2 = t}

def horizontal (e : E) : Set (E × S) := {p | p.1 = e}

theorem curve_eq_iff (s t : S) : curve E S s = curve E S t ↔ s = t := by
  constructor
  · intro h
    have hs : (0, s) ∈ curve E S s := rfl
    rw [h] at hs
    exact hs
  · rintro rfl
    rfl

theorem image_curve (t : S)
    (hsurj : Function.Surjective (fun e : E ↦ 2 • e)) :
    double E S '' curve E S t = curve E S (2 • t) := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact congrArg (fun s : S ↦ 2 • s) hq
  · intro hp
    obtain ⟨e, he⟩ := hsurj p.1
    refine ⟨(e, t), rfl, ?_⟩
    apply Prod.ext
    · exact he
    · exact hp.symm

theorem iterate_image_curve (t : S)
    (hsurj : Function.Surjective (fun e : E ↦ 2 • e)) (n : ℕ) :
    (double E S)^[n] '' curve E S t =
      curve E S ((fun s : S ↦ 2 • s)^[n] t) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ', Set.image_comp, ih, image_curve E S _ hsurj]
      rw [← Nat.succ_eq_add_one, Function.iterate_succ_apply']

theorem four_nsmul_eq_self_of_three_nsmul_eq_zero (t : S)
    (h3 : 3 • t = 0) : 4 • t = t := by
  change (3 + 1 : ℕ) • t = t
  rw [add_nsmul, one_nsmul, h3, zero_add]

theorem curve_period_two (t : S)
    (hsurj : Function.Surjective (fun e : E ↦ 2 • e))
    (h3 : 3 • t = 0) :
    (double E S)^[2] '' curve E S t = curve E S t := by
  rw [iterate_image_curve E S t hsurj]
  change curve E S (2 • (2 • t)) = curve E S t
  rw [← mul_nsmul, show (2 * 2 : ℕ) = 4 by decide,
    four_nsmul_eq_self_of_three_nsmul_eq_zero S t h3]

/-- A nonzero 3-torsion curve is not fixed by the first doubling iterate. -/
theorem curve_not_fixed_after_one (t : S) (ht : t ≠ 0)
    (hsurj : Function.Surjective (fun e : E ↦ 2 • e)) :
    double E S '' curve E S t ≠ curve E S t := by
  rw [image_curve E S t hsurj]
  intro h
  have h2 : 2 • t = t := (curve_eq_iff E S (2 • t) t).mp h
  have hzero : t = 0 := by
    apply add_left_cancel (a := t)
    simpa only [two_nsmul, add_zero] using h2
  exact ht hzero

/-- The two-step return on the curve is multiplication by four on its
elliptic-coordinate factor. -/
theorem double_twice_on_curve (e : E) (t : S) (h3 : 3 • t = 0) :
    (double E S)^[2] (e, t) = (4 • e, t) := by
  change (2 • (2 • e), 2 • (2 • t)) = (4 • e, t)
  rw [← mul_nsmul, ← mul_nsmul, show (2 * 2 : ℕ) = 4 by decide,
    four_nsmul_eq_self_of_three_nsmul_eq_zero S t h3]

/-- The full set-theoretic return assertion for a nonzero 3-torsion point. -/
theorem curve_exact_period_two (t : S) (ht : t ≠ 0) (h3 : 3 • t = 0)
    (hsurj : Function.Surjective (fun e : E ↦ 2 • e)) :
    double E S '' curve E S t ≠ curve E S t ∧
      (double E S)^[2] '' curve E S t = curve E S t :=
  ⟨curve_not_fixed_after_one E S t ht hsurj, curve_period_two E S t hsurj h3⟩

theorem curve_not_subset_horizontal [Nontrivial E] (t : S) (e : E) :
    ¬ curve E S t ⊆ horizontal E S e := by
  intro h
  obtain ⟨e', hne⟩ := exists_ne e
  exact hne (h (show (e', t) ∈ curve E S t by rfl))

/-- A periodic set for the doubling map. -/
def IsPeriodic (D : Set (E × S)) : Prop :=
  ∃ p : ℕ, 0 < p ∧ (double E S)^[p] '' D = D

/-- A set whose image becomes periodic under doubling. -/
def IsPreperiodic (D : Set (E × S)) : Prop :=
  ∃ n p : ℕ, 0 < p ∧
    (double E S)^[p] '' ((double E S)^[n] '' D) =
      (double E S)^[n] '' D

/-- The no-containment deduction, conditional on the geometric classification
of periodic divisors and stability of integral effective divisors under images.
The two hypotheses are the exact remaining abelian-variety obligations. -/
theorem no_preperiodic_divisor_contains_curve [Nontrivial E]
    (t : S) (hsurj : Function.Surjective (fun e : E ↦ 2 • e))
    (Divisor : Set (Set (E × S)))
    (himage : ∀ D ∈ Divisor, ∀ n : ℕ, (double E S)^[n] '' D ∈ Divisor)
    (hclass : ∀ D ∈ Divisor, IsPeriodic E S D →
      ∃ e : E, D = horizontal E S e)
    (D : Set (E × S)) (hD : D ∈ Divisor)
    (hpre : IsPreperiodic E S D) :
    ¬ curve E S t ⊆ D := by
  intro hcontain
  obtain ⟨n, p, hp, hperiodic⟩ := hpre
  let Dn := (double E S)^[n] '' D
  have hDn : Dn ∈ Divisor := himage D hD n
  obtain ⟨e, he⟩ := hclass Dn hDn ⟨p, hp, hperiodic⟩
  have hcurve : curve E S ((fun s : S ↦ 2 • s)^[n] t) ⊆ Dn := by
    rw [← iterate_image_curve E S t hsurj n]
    exact Set.image_mono hcontain
  rw [he] at hcurve
  exact curve_not_subset_horizontal E S _ e hcurve

end Pcf.PaperP.PeriodicCurve
