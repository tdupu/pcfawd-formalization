/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.PaperP.SixLociExact
public import Pcf.PaperP.SixLociActualBranch

/-!
# All six branch-locus values in the product example

The three closures are the cusp, node and cone-vertex cylinders under the
proved product-coordinate presentation in SixLociRings.
-/

@[expose] public section

universe u

open AlgebraicGeometry

namespace Pcf.PaperP.SixLoci

variable (k : Type u) [Field k] [CharZero k]

local instance : IsDominant (gMap k) := gMapDominant k
local instance : IsLocallyNoetherian (Spec (.of (Src k))) := sourceLocallyNoetherian k
local instance : IsLocallyNoetherian (Spec (.of (Base k))) := targetLocallyNoetherian k
local instance : IsFinite (Palomar.normalizationMap (Spec (.of (Src k)))) :=
  sourceNormalizationFinite k
local instance : IsFinite (Palomar.normalizationMap (Spec (.of (Base k)))) :=
  targetNormalizationFinite k

theorem six_loci_exact :
    weightedBranchLocus (gMap k) = ∅ ∧
    branch0Nu k = closure {pO k} ∧
    branch0Div k = closure {pC k} ∧
    branch1Div k = closure {pC k} ∪ closure {pN k} ∧
    branch0 k = closure {pC k} ∪ closure {pO k} ∧
    branch1 k = closure {pC k} ∪ closure {pN k} ∪ closure {pO k} :=
  ⟨actual_weightedBranchLocus_empty k, branch0Nu_eq_closure k,
    branch0Div_eq_closure k, branch1Div_eq_closure_union k,
    branch0_eq_closure_union k, branch1_eq_closure_union k⟩

#print axioms six_loci_exact

end Pcf.PaperP.SixLoci
