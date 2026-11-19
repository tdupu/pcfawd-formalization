/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.PaperP.SixLociFactors
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# The rings of `ex:six-loci` (`paper-p.tex`): `𝒪(B)`, its normalization, and `k[t,s,u,v]`

`Base k = k[t², t³, s² - 1, s³ - s, u², uv, v²] ⊆ k[t,s,u,v]` and
`Norm k = k[t, s, u², uv, v²]`, as used in `Pcf.PaperP.SixLoci`. Proved here:

* `presEquiv : ProdCoord k ≃ₐ[k] Base k` — `g^*` identifies
  `𝒪(C) ⊗ 𝒪(N) ⊗ 𝒪(W) = k[x,y]/(y²-x³) ⊗ k[x,y]/(y²-x²(x+1)) ⊗ k[p,q,r]/(pr-q²)` with `Base k`
  (`gPres_injective`, `gPres_range`);
* `norm_isIntegralClosure`, `norm_isFractionRing`: `Norm k` is the integral closure of `Base k`
  in their common fraction field (integral: `norm_isIntegral`; integrally closed as the invariants
  of `(u, v) ↦ (-u, -v)`: `mem_norm_iff`, `norm_isIntegrallyClosed`; birational via the conductor
  element `t²(s² - 1)`: `conductor_mul_mem`).
-/

@[expose] public section

universe u

open MvPolynomial

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

namespace Pcf.PaperP.SixLoci

variable (k : Type u) [Field k]

/-- The source coordinate ring `k[t, s, u, v]` of `𝔸⁴`. -/
abbrev Src : Type u := MvPolynomial (Fin 4) k

/-- The coordinate `t`. -/
abbrev tX : Src k := X 0
/-- The coordinate `s`. -/
abbrev sX : Src k := X 1
/-- The coordinate `u`. -/
abbrev uX : Src k := X 2
/-- The coordinate `v`. -/
abbrev vX : Src k := X 3

/-- The pulled-back coordinates of `B = C × N × W`:
`x = t², y = t³`, `x' = s² - 1`, `y' = s³ - s`, `p = u²`, `q = uv`, `r = v²`. -/
def baseGens : Set (Src k) :=
  {tX k ^ 2, tX k ^ 3, sX k ^ 2 - 1, sX k ^ 3 - sX k, uX k ^ 2, uX k * vX k, vX k ^ 2}

/-- The pulled-back coordinates of the normalization `𝔸¹ × 𝔸¹ × W`: `t, s, p, q, r`. -/
def normGens : Set (Src k) :=
  {tX k, sX k, uX k ^ 2, uX k * vX k, vX k ^ 2}

/-- The coordinate ring of `B`, realized as the image `g^*(𝒪(B)) ⊆ k[t,s,u,v]`. -/
irreducible_def Base : Subalgebra k (Src k) := Algebra.adjoin k (baseGens k)

/-- The coordinate ring of the normalization `B^ν = 𝔸¹_t × 𝔸¹_s × W`, as the image of
`g̃^*` in `k[t,s,u,v]`. -/
irreducible_def Norm : Subalgebra k (Src k) := Algebra.adjoin k (normGens k)

theorem gen_mem_base {f : Src k} (hf : f ∈ baseGens k) : f ∈ Base k := by
  rw [Base_def]; exact Algebra.subset_adjoin hf

theorem gen_mem_norm {f : Src k} (hf : f ∈ normGens k) : f ∈ Norm k := by
  rw [Norm_def]; exact Algebra.subset_adjoin hf

theorem base_le_norm : Base k ≤ Norm k := by
  rw [Base_def]
  refine Algebra.adjoin_le ?_
  have ht : tX k ∈ Norm k := gen_mem_norm k (by simp [normGens])
  have hs : sX k ∈ Norm k := gen_mem_norm k (by simp [normGens])
  have hu : uX k ^ 2 ∈ Norm k := gen_mem_norm k (by simp [normGens])
  have huv : uX k * vX k ∈ Norm k := gen_mem_norm k (by simp [normGens])
  have hv : vX k ^ 2 ∈ Norm k := gen_mem_norm k (by simp [normGens])
  intro f hf
  simp only [baseGens, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pow_mem ht 2
  · exact pow_mem ht 3
  · exact sub_mem (pow_mem hs 2) (one_mem _)
  · exact sub_mem (pow_mem hs 3) hs
  · exact hu
  · exact huv
  · exact hv

instance : Algebra (Base k) (Norm k) := (Subalgebra.inclusion (base_le_norm k)).toRingHom.toAlgebra

theorem algebraMap_comp_norm :
    (algebraMap (Norm k) (Src k)).comp (algebraMap (Base k) (Norm k)) =
      algebraMap (Base k) (Src k) :=
  RingHom.ext fun b ↦ by
    rw [RingHom.comp_apply, RingHom.algebraMap_toAlgebra]
    exact Subalgebra.coe_inclusion (base_le_norm k) b

theorem isIntegral_of_sq_mem (A : Subalgebra k (Src k)) (f : Src k) (hf : f ^ 2 ∈ A) :
    IsIntegral A f :=
  IsIntegral.of_pow (n := 2) (by norm_num)
    (by simpa using isIntegral_algebraMap (R := A) (A := Src k) (x := ⟨f ^ 2, hf⟩))

theorem isIntegral_of_forall (A : Subalgebra k (Src k)) (h : ∀ i, IsIntegral A (X i : Src k)) :
    Algebra.IsIntegral A (Src k) := by
  refine ⟨fun f ↦ ?_⟩
  induction f using MvPolynomial.induction_on with
  | C a => simpa using isIntegral_algebraMap (R := A) (A := Src k) (x := algebraMap k A a)
  | add p q hp hq => exact hp.add hq
  | mul_X p i hp => exact hp.mul (h i)


instance : Algebra.IsIntegral (Base k) (Src k) := by
  apply isIntegral_of_forall
  intro i
  apply isIntegral_of_sq_mem
  fin_cases i
  · exact gen_mem_base k (by simp [baseGens])
  · have : (X 1 : Src k) ^ 2 = (sX k ^ 2 - 1) + 1 := by ring
    simp only [Fin.mk_one, Fin.isValue]
    rw [this]
    exact add_mem (gen_mem_base k (by simp [baseGens])) (one_mem _)
  · exact gen_mem_base k (by simp [baseGens])
  · exact gen_mem_base k (by simp [baseGens])

instance : Algebra.IsIntegral (Norm k) (Src k) := by
  apply isIntegral_of_forall
  intro i
  apply isIntegral_of_sq_mem
  fin_cases i
  · exact pow_mem (gen_mem_norm k (by simp [normGens])) 2
  · exact pow_mem (gen_mem_norm k (by simp [normGens])) 2
  · exact gen_mem_norm k (by simp [normGens])
  · exact gen_mem_norm k (by simp [normGens])

instance : FaithfulSMul (Base k) (Src k) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective

instance : FaithfulSMul (Norm k) (Src k) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective

/-- The involution `(u, v) ↦ (-u, -v)`, fixing `𝒪(B)`. -/
def invol : Src k →ₐ[k] Src k := aeval ![X 0, X 1, -X 2, -X 3]

/-! ### The coordinate ring of `B`: `Base k ≅ 𝒪(C) ⊗ 𝒪(N) ⊗ 𝒪(W)` -/

theorem range_liftₐ {n : ℕ} (I : Ideal (MvPolynomial (Fin n) k)) (v : Fin n → Src k)
    (h : ∀ a ∈ I, aeval v a = 0) :
    (Ideal.Quotient.liftₐ I (aeval v) h).range = Algebra.adjoin k (Set.range v) := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨Ideal.Quotient.mk I z, rfl⟩

/-- The image of `g^*` is `Base k`. -/
theorem gPres_range : (gPres k).range = Base k := by
  rw [gPres, Algebra.TensorProduct.productMap_range, Algebra.TensorProduct.productMap_range,
    Base_def, cuspPull, nodePull, conePull, range_liftₐ, range_liftₐ, range_liftₐ,
    ← Algebra.adjoin_union, ← Algebra.adjoin_union]
  congr 1
  ext f
  simp only [baseGens, Set.mem_insert_iff, Set.mem_singleton_iff]
  simp [Matrix.range_cons]
  tauto

/-- **`ex:six-loci`, the coordinate ring of `B`.** `g^*` identifies
`𝒪(C) ⊗ 𝒪(N) ⊗ 𝒪(W) = k[x,y]/(y²-x³) ⊗ k[x,y]/(y²-x²(x+1)) ⊗ k[p,q,r]/(pr-q²)` with
`Base k ⊆ k[t,s,u,v]`. -/
def presEquiv [CharZero k] : ProdCoord k ≃ₐ[k] Base k :=
  (AlgEquiv.ofInjective (gPres k) (gPres_injective k)).trans
    (Subalgebra.equivOfEq _ _ (gPres_range k))

theorem presEquiv_apply [CharZero k] (x : ProdCoord k) : (presEquiv k x : Src k) = gPres k x := rfl

/-! Shortcut instances: the default search for these takes close to a second each. -/

set_option synthInstance.maxHeartbeats 400000 in
-- the search through the `OreLocalization` instances is slow for subalgebras
instance (priority := high) smulNormFrac : SMul (Norm k) (FractionRing (Norm k)) :=
  inferInstance

set_option synthInstance.maxHeartbeats 400000 in
-- the search through the `OreLocalization` instances is slow for subalgebras
instance (priority := high) algebraNormFrac : Algebra (Norm k) (FractionRing (Norm k)) :=
  inferInstance

set_option synthInstance.maxHeartbeats 400000 in
-- the search through the `OreLocalization` instances is slow for subalgebras
instance (priority := high) smulBaseFrac : SMul (Base k) (FractionRing (Norm k)) :=
  inferInstance

set_option synthInstance.maxHeartbeats 400000 in
-- the search through the `OreLocalization` instances is slow for subalgebras
instance (priority := high) algebraBaseFrac : Algebra (Base k) (FractionRing (Norm k)) :=
  inferInstance

set_option synthInstance.maxHeartbeats 400000 in
-- the search through the `OreLocalization` instances is slow for subalgebras
instance (priority := high) isScalarTowerBaseNormFrac :
    IsScalarTower (Base k) (Norm k) (FractionRing (Norm k)) :=
  inferInstance

/-! ### The normalization: `Norm k` is the integral closure of `Base k` -/

theorem invol_fix_norm {f : Src k} (hf : f ∈ Norm k) : invol k f = f := by
  have : Norm k ≤ AlgHom.equalizer (invol k) (AlgHom.id k (Src k)) := by
    rw [Norm_def]
    refine Algebra.adjoin_le fun f hf ↦ ?_
    simp only [normGens, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    change invol k f = f
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp [invol]
  exact this hf

/-- Even/odd decomposition for `(u, v) ↦ (-u, -v)`: `f + σf`, `u(f - σf)`, `v(f - σf)` lie in
`k[t, s, u², uv, v²]`. -/
theorem even_odd_mem_norm (f : Src k) :
    f + invol k f ∈ Norm k ∧ uX k * (f - invol k f) ∈ Norm k ∧
      vX k * (f - invol k f) ∈ Norm k := by
  have ht : tX k ∈ Norm k := gen_mem_norm k (by simp [normGens])
  have hs : sX k ∈ Norm k := gen_mem_norm k (by simp [normGens])
  have hu : uX k ^ 2 ∈ Norm k := gen_mem_norm k (by simp [normGens])
  have huv : uX k * vX k ∈ Norm k := gen_mem_norm k (by simp [normGens])
  have hv : vX k ^ 2 ∈ Norm k := gen_mem_norm k (by simp [normGens])
  induction f using MvPolynomial.induction_on with
  | C a =>
    have hC : invol k (C a) = C a := by simp [invol]
    rw [hC, sub_self, mul_zero, mul_zero]
    exact ⟨add_mem (Subalgebra.algebraMap_mem _ a) (Subalgebra.algebraMap_mem _ a), zero_mem _,
      zero_mem _⟩
  | add p q hp hq =>
    obtain ⟨h1, h2, h3⟩ := hp
    obtain ⟨h1', h2', h3'⟩ := hq
    refine ⟨?_, ?_, ?_⟩
    · convert add_mem h1 h1' using 1; rw [map_add]; ring
    · convert add_mem h2 h2' using 1; rw [map_add]; ring
    · convert add_mem h3 h3' using 1; rw [map_add]; ring
  | mul_X p i hp =>
    obtain ⟨h1, h2, h3⟩ := hp
    fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, map_mul]
    · have hX : invol k (X 0) = X 0 := by simp [invol]
      rw [hX]
      refine ⟨?_, ?_, ?_⟩
      · convert mul_mem h1 ht using 1; ring
      · convert mul_mem h2 ht using 1; ring
      · convert mul_mem h3 ht using 1; ring
    · have hX : invol k (X 1) = X 1 := by simp [invol]
      rw [hX]
      refine ⟨?_, ?_, ?_⟩
      · convert mul_mem h1 hs using 1; ring
      · convert mul_mem h2 hs using 1; ring
      · convert mul_mem h3 hs using 1; ring
    · have hX : invol k (X 2) = -X 2 := by simp [invol]
      rw [hX]
      refine ⟨?_, ?_, ?_⟩
      · convert h2 using 1; ring
      · convert mul_mem h1 hu using 1; ring
      · convert mul_mem h1 huv using 1; ring
    · have hX : invol k (X 3) = -X 3 := by simp [invol]
      rw [hX]
      refine ⟨?_, ?_, ?_⟩
      · convert h3 using 1; ring
      · convert mul_mem h1 huv using 1; ring
      · convert mul_mem h1 hv using 1; ring

/-- `k[t, s, u², uv, v²]` is exactly the ring of invariants of `(u, v) ↦ (-u, -v)`. -/
theorem mem_norm_iff [CharZero k] (f : Src k) : f ∈ Norm k ↔ invol k f = f := by
  refine ⟨invol_fix_norm k, fun hf ↦ ?_⟩
  have h := (even_odd_mem_norm k f).1
  rw [hf] at h
  have hinv : C (2⁻¹ : k) * (f + f) = f := by
    rw [← two_mul, ← mul_assoc, ← map_ofNat C 2, ← C_mul, inv_mul_cancel₀ two_ne_zero, C_1,
      one_mul]
  rw [← hinv]
  exact mul_mem (Subalgebra.algebraMap_mem _ _) h

/-- `k[t, s, u², uv, v²]` is integrally closed (invariants of `±1` acting on `k[t,s,u,v]`). -/
theorem norm_isIntegrallyClosed [CharZero k] : IsIntegrallyClosed (Norm k) := by
  let R := Norm k
  let S := Src k
  let K := FractionRing R
  let L := FractionRing S
  letI : Algebra K L := FractionRing.liftAlgebra R L
  letI : IsScalarTower R K L := FractionRing.isScalarTower_liftAlgebra R L
  apply (isIntegrallyClosed_iff K).mpr
  intro x hx
  have hxL : IsIntegral R (algebraMap K L x) := hx.map (IsScalarTower.toAlgHom R K L)
  have hxS : IsIntegral S (algebraMap K L x) := hxL.tower_top
  obtain ⟨p, hp⟩ := (isIntegrallyClosed_iff L).mp (inferInstance : IsIntegrallyClosed S) hxS
  obtain ⟨a, b, hb, hxfrac⟩ := IsFractionRing.div_surjective R x
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hab : p * algebraMap R S b = algebraMap R S a := by
    apply IsFractionRing.injective S L
    rw [map_mul, ← IsScalarTower.algebraMap_apply R S L,
      ← IsScalarTower.algebraMap_apply R S L, hp, IsScalarTower.algebraMap_apply R K L,
      IsScalarTower.algebraMap_apply R K L, ← map_mul]
    congr 1
    rw [← hxfrac]
    exact div_mul_cancel₀ _ (by simpa only [map_zero] using (IsFractionRing.injective R K).ne hb0)
  have hbS : algebraMap R S b ≠ 0 := (FaithfulSMul.algebraMap_injective R S).ne hb0
  have hfix : invol k p = p := by
    apply mul_right_cancel₀ hbS
    have hneg := congrArg (invol k) hab
    have ha' : invol k (algebraMap R S a) = algebraMap R S a := invol_fix_norm k a.2
    have hb' : invol k (algebraMap R S b) = algebraMap R S b := invol_fix_norm k b.2
    rw [map_mul, ha', hb'] at hneg
    exact hneg.trans hab.symm
  refine ⟨⟨p, (mem_norm_iff k p).mpr hfix⟩, ?_⟩
  apply (algebraMap K L).injective
  rw [← IsScalarTower.algebraMap_apply R K L, IsScalarTower.algebraMap_apply R S L, ← hp]
  rfl

instance : IsScalarTower (Base k) (Norm k) (Src k) :=
  IsScalarTower.of_algebraMap_eq' (algebraMap_comp_norm k).symm

/-- `k[t, s, u², uv, v²]` is integral over `𝒪(B)`. -/
instance norm_isIntegral : Algebra.IsIntegral (Base k) (Norm k) := by
  refine ⟨fun x ↦ ?_⟩
  have hx : IsIntegral (Base k) (algebraMap (Norm k) (Src k) x) :=
    Algebra.IsIntegral.isIntegral _
  exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom (Base k) (Norm k) (Src k))
    Subtype.val_injective).mp hx

/-- `Norm k` is spanned over `Base k` by `1, t, s, ts`. -/
theorem norm_decomp {f : Src k} (hf : f ∈ Norm k) :
    ∃ a ∈ Base k, ∃ b ∈ Base k, ∃ c ∈ Base k, ∃ d ∈ Base k,
      f = a + b * tX k + c * sX k + d * (tX k * sX k) := by
  have hT : tX k ^ 2 ∈ Base k := gen_mem_base k (by simp [baseGens])
  have hS1 : sX k ^ 2 - 1 ∈ Base k := gen_mem_base k (by simp [baseGens])
  have hS : sX k ^ 2 ∈ Base k := by simpa using add_mem hS1 (one_mem (Base k))
  have hu : uX k ^ 2 ∈ Base k := gen_mem_base k (by simp [baseGens])
  have huv : uX k * vX k ∈ Base k := gen_mem_base k (by simp [baseGens])
  have hv : vX k ^ 2 ∈ Base k := gen_mem_base k (by simp [baseGens])
  have z := zero_mem (Base k)
  have o := one_mem (Base k)
  rw [Norm_def] at hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    simp only [normGens, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, z, 1, o, 0, z, 0, z, by ring⟩
    · exact ⟨0, z, 0, z, 1, o, 0, z, by ring⟩
    · exact ⟨_, hu, 0, z, 0, z, 0, z, by ring⟩
    · exact ⟨_, huv, 0, z, 0, z, 0, z, by ring⟩
    · exact ⟨_, hv, 0, z, 0, z, 0, z, by ring⟩
  | algebraMap r => exact ⟨_, Subalgebra.algebraMap_mem _ r, 0, z, 0, z, 0, z, by ring⟩
  | add f g _ _ hf hg =>
    obtain ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩ := hf
    obtain ⟨a', ha', b', hb', c', hc', d', hd', rfl⟩ := hg
    exact ⟨_, add_mem ha ha', _, add_mem hb hb', _, add_mem hc hc', _, add_mem hd hd', by ring⟩
  | mul f g _ _ hf hg =>
    obtain ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩ := hf
    obtain ⟨a', ha', b', hb', c', hc', d', hd', rfl⟩ := hg
    refine ⟨a * a' + b * b' * tX k ^ 2 + c * c' * sX k ^ 2 + d * d' * tX k ^ 2 * sX k ^ 2, ?_,
      a * b' + b * a' + (c * d' + d * c') * sX k ^ 2, ?_,
      a * c' + c * a' + (b * d' + d * b') * tX k ^ 2, ?_,
      a * d' + d * a' + b * c' + c * b', ?_, by ring⟩
    all_goals
      repeat first | assumption | apply add_mem | apply mul_mem

/-- The conductor element `t²(s² - 1)` multiplies `Norm k` into `Base k`. -/
theorem conductor_mul_mem {f : Src k} (hf : f ∈ Norm k) :
    tX k ^ 2 * (sX k ^ 2 - 1) * f ∈ Base k := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩ := norm_decomp k hf
  have hT : tX k ^ 2 ∈ Base k := gen_mem_base k (by simp [baseGens])
  have hT3 : tX k ^ 3 ∈ Base k := gen_mem_base k (by simp [baseGens])
  have hS1 : sX k ^ 2 - 1 ∈ Base k := gen_mem_base k (by simp [baseGens])
  have hS3 : sX k ^ 3 - sX k ∈ Base k := gen_mem_base k (by simp [baseGens])
  have e : tX k ^ 2 * (sX k ^ 2 - 1) * (a + b * tX k + c * sX k + d * (tX k * sX k)) =
      a * tX k ^ 2 * (sX k ^ 2 - 1) + b * tX k ^ 3 * (sX k ^ 2 - 1) +
        c * tX k ^ 2 * (sX k ^ 3 - sX k) + d * tX k ^ 3 * (sX k ^ 3 - sX k) := by ring
  rw [e]
  repeat first | assumption | apply add_mem | apply mul_mem

theorem algebraMap_base_norm_val (b : Base k) :
    ((algebraMap (Base k) (Norm k) b : Norm k) : Src k) = b := rfl

theorem algebraMap_base_norm_injective :
    Function.Injective (algebraMap (Base k) (Norm k)) := fun _ _ h ↦
  Subtype.ext (congrArg Subtype.val h :)

theorem div_eq_mul_div_mul (x y w : FractionRing (Norm k)) (hw : w ≠ 0) :
    x / y = w * x / (w * y) :=
  (mul_div_mul_left x y hw).symm

/-- **Birationality of `ν_B`.** The fraction field of `Norm k` is a fraction field of `Base k`. -/
instance norm_isFractionRing : IsFractionRing (Base k) (FractionRing (Norm k)) := by
  have hinj : Function.Injective (algebraMap (Base k) (FractionRing (Norm k))) := by
    rw [IsScalarTower.algebraMap_eq (Base k) (Norm k)]
    exact (IsFractionRing.injective (Norm k) _).comp (algebraMap_base_norm_injective k)
  have : FaithfulSMul (Base k) (FractionRing (Norm k)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  refine IsFractionRing.of_field (surj := fun z ↦ ?_)
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (Norm k) z
  have hc : tX k ^ 2 * (sX k ^ 2 - 1) ∈ Base k := mul_mem
    (gen_mem_base k (by simp [baseGens])) (gen_mem_base k (by simp [baseGens]))
  obtain ⟨c, hcv⟩ : ∃ c : Base k, (c : Src k) = tX k ^ 2 * (sX k ^ 2 - 1) := ⟨⟨_, hc⟩, rfl⟩
  have hc0 : algebraMap (Base k) (FractionRing (Norm k)) c ≠ 0 := by
    rw [map_ne_zero_iff _ hinj]
    intro h
    have h' := congrArg Subtype.val h
    rw [hcv, ZeroMemClass.coe_zero] at h'
    rcases mul_eq_zero.mp h' with h | h
    · exact X_ne_zero _ (pow_eq_zero_iff two_ne_zero |>.mp h)
    · have := congrArg (MvPolynomial.eval (fun _ ↦ (0 : k))) h
      simp at this
  refine ⟨⟨_, conductor_mul_mem k a.2⟩, ⟨_, conductor_mul_mem k b.2⟩, ?_⟩
  have key : ∀ f : Norm k, algebraMap (Base k) (FractionRing (Norm k))
      ⟨_, conductor_mul_mem k f.2⟩ =
        algebraMap (Base k) (FractionRing (Norm k)) c * algebraMap (Norm k) _ f := by
    intro f
    rw [IsScalarTower.algebraMap_eq (Base k) (Norm k) (FractionRing (Norm k)),
      RingHom.comp_apply, RingHom.comp_apply, ← map_mul]
    congr 1
    apply Subtype.ext
    rw [MulMemClass.coe_mul, algebraMap_base_norm_val, algebraMap_base_norm_val, hcv]
  exact (div_eq_mul_div_mul k _ _ _ hc0).trans (congrArg₂ (· / ·) (key a).symm (key b).symm)

/-- **`ex:six-loci`, the normalization of `B`.** `Norm k = k[t, s, u², uv, v²]` is the integral
closure of `Base k = 𝒪(B)` in their common fraction field (`norm_isFractionRing`). -/
theorem norm_isIntegralClosure [CharZero k] :
    IsIntegralClosure (Norm k) (Base k) (FractionRing (Norm k)) :=
  have := norm_isIntegrallyClosed k
  IsIntegralClosure.of_isIntegrallyClosed _ _ _

end Pcf.PaperP.SixLoci

end
