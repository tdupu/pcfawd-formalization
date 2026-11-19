/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Mathlib.FieldTheory.PurelyInseparable.Tower
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Total length of a base-changed residue extension

The paragraph following `def:geometric-length` in `paper-p.tex` interprets
`e · [L : K]₍insep₎` as a length after geometric base change. This module
proves a preliminary identity: for a finite residue-field extension `L/K`,
the **whole** base-changed algebra `Ω ⊗[K] L` has length over `Ω` equal to
`[L : K]₍sep₎ · [L : K]₍insep₎`. It holds over any extension field `Ω`.

The source's geometric length is the length of one **local factor**, not this
total length. Decomposing the tensor algebra and computing each factor's
length remain separate obligations.
-/

@[expose] public section

open scoped TensorProduct

namespace Pcf.PaperP.GeometricLengthTensor

set_option linter.style.haveILetI false

universe u

variable (K L Ω : Type u) [Field K] [Field L] [Field Ω]
variable [Algebra K L] [Algebra K Ω] [Module.Finite K L]

/-- The total length of a finite field extension after scalar extension is
its original degree. -/
theorem length_tensor_eq_finrank :
    Module.length Ω (Ω ⊗[K] L) = (Module.finrank K L : ℕ∞) := by
  letI : Module.Finite Ω (Ω ⊗[K] L) := Module.Finite.base_change K Ω L
  rw [Module.length_eq_finrank, Module.finrank_baseChange]

/-- The total base-changed length is the product of the separable and
inseparable residue degrees. This is a preliminary step toward, rather than
the full local geometric-length statement in `paper-p.tex`. -/
theorem length_tensor_eq_finSep_mul_finInsep :
    Module.length Ω (Ω ⊗[K] L) =
      ((Field.finSepDegree K L * Field.finInsepDegree K L : ℕ) : ℕ∞) := by
  simpa only [Field.finSepDegree_mul_finInsepDegree] using
    length_tensor_eq_finrank K L Ω

end Pcf.PaperP.GeometricLengthTensor
