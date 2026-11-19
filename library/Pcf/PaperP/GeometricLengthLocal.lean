/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.RingTheory.TensorProduct.Nontrivial

/-!
# Purely inseparable base change of a residue extension is local

The paragraph following `def:geometric-length` in `paper-p.tex` reads the
geometric length as the length of a fibre after base change to a perfect
closure `Ω` of `κ(E)`. Because `Ω/κ(E)` is purely inseparable, this base
change does not split a residue extension `L/K` into several local factors:
`L ⊗[K] Ω` is a local ring. Every element is nilpotent or a unit, since some
positive power of it lies in `L`
(`IsPurelyInseparable.exists_pow_mem_range_tensorProduct`).

This is one step toward the source's local-factor reading. Computing the
length of the local ring as `[L : K]₍insep₎`, and including the
ramification index `e`, remain open.
-/

@[expose] public section

open scoped TensorProduct

namespace Pcf.PaperP.GeometricLengthLocal

variable (K L Ω : Type*) [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]
variable [IsPurelyInseparable K Ω]

/-- After purely inseparable base change, each element of `L ⊗[K] Ω` is
nilpotent or a unit. -/
theorem isNilpotent_or_isUnit (x : L ⊗[K] Ω) : IsNilpotent x ∨ IsUnit x := by
  obtain ⟨n, hn, a, ha⟩ := IsPurelyInseparable.exists_pow_mem_range_tensorProduct
    (k := K) (K := Ω) (R := L) x
  by_cases h0 : a = 0
  · left
    exact ⟨n, by rw [← ha, h0, map_zero]⟩
  · right
    have hu : IsUnit (x ^ n) := ha ▸ (isUnit_iff_ne_zero.mpr h0).map _
    exact (isUnit_pow_iff (Nat.pos_iff_ne_zero.mp hn)).mp hu

/-- Base change of a field extension along a purely inseparable extension
(for instance a perfect closure) is a local ring: the geometric fibre of a
residue extension has exactly one local factor. -/
theorem isLocalRing_tensor : IsLocalRing (L ⊗[K] Ω) := by
  have : Nontrivial (L ⊗[K] Ω) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain K L Ω
      (algebraMap K L).injective (algebraMap K Ω).injective
  refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
  have hna : IsNilpotent a := (isNilpotent_or_isUnit K L Ω a).resolve_right ha
  have hnb : IsNilpotent b := (isNilpotent_or_isUnit K L Ω b).resolve_right hb
  exact ((Commute.all a b).isNilpotent_add hna hnb).not_isUnit

end Pcf.PaperP.GeometricLengthLocal
