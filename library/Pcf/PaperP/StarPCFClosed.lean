/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.PaperP.FullLoci

/-!
# `*`-PCF means closed: the converse direction

`latex/paper-p.tex`, Lemma `lem:star-pcf-closed` (working copy of 2026-11-11): `f` is `*`-PCF iff
`PC_*(f) = ⋃ₙ fⁿ(B)` is closed, and then `PC_*(f)` has finitely many irreducible components. The
forward direction is `isClosed_schemePostcriticalFull_of_isStarPCF` in `Pcf.PaperP.FullLoci`.

The manuscript runs a descending induction on `dim W`, using that a finite morphism preserves the
dimension of closed irreducible sets. Here the dimension is replaced by a purely topological
input: `F` does not collapse a specialization (`x ⤳ y`, `F x = F y` imply `x = y`), which holds
for a finite morphism (`Pcf.schemeHom_strictMono_of_locallyQuasiFinite`). Then a strict inclusion
`S ⊂ T` of closed irreducible sets maps to a strict inclusion `F(S) ⊂ F(T)`
(`image_ssubset_image_of_ssubset`), so `Fᵏ(W) ⊂ W` would give an infinite strictly descending
chain of closed sets, impossible in a Noetherian space (`iterate_image_eq_of_subset`). The
induction runs on the number of components of `PC_*` that some iterate of `W` lands in. No
finite-dimensionality, surjectivity or characteristic hypothesis is needed.

Not imported by `Pcf.lean`. Build with `lake build Pcf.PaperP.StarPCFClosed`.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace Pcf.PaperP

section Topology

variable {α : Type*} [TopologicalSpace α]

/-- In a Noetherian space, an irreducible subset of a closed set `Z` lies in a component of `Z`. -/
theorem exists_mem_componentsOf_of_subset [TopologicalSpace.NoetherianSpace α] {Z t : Set α}
    (hZ : IsClosed Z) (ht : IsIrreducible t) (htZ : t ⊆ Z) : ∃ V ∈ componentsOf Z, t ⊆ V := by
  obtain ⟨hCf, hCc, hZC⟩ := componentsOf_props hZ
  have hZC' := hZC
  generalize componentsOf Z = S at hCf hCc hZC ⊢
  lift S to Finset (Set α) using hCf
  obtain ⟨V, hV, htV⟩ := isIrreducible_iff_sUnion_isClosed.1 ht S
    (fun z hz ↦ hCc z (Finset.mem_coe.2 hz)) (hZC ▸ htZ)
  exact ⟨V, Finset.mem_coe.2 hV, htV⟩

/-- A map that does not collapse specializations has iterates with the same property. -/
theorem iterate_eq_of_specializes {F : α → α} (hFc : Continuous F)
    (hF : ∀ x y, x ⤳ y → F x = F y → x = y) (n : ℕ) :
    ∀ x y, x ⤳ y → F^[n] x = F^[n] y → x = y := by
  induction n with
  | zero => exact fun x y _ h ↦ h
  | succ n ih =>
    intro x y hxy h
    simp only [Function.iterate_succ_apply] at h
    exact hF x y hxy (ih (F x) (F y) (hxy.map hFc) h)

/-- A continuous closed map that does not collapse specializations preserves strict inclusions of
closed irreducible sets (in a sober space): compare generic points. This replaces "a finite
morphism preserves the dimension of closed irreducible sets". -/
theorem image_ssubset_image_of_ssubset [QuasiSober α] [T0Space α] {F : α → α}
    (hFc : Continuous F) (hFcl : IsClosedMap F) (hF : ∀ x y, x ⤳ y → F x = F y → x = y)
    {S T : Set α} (hS : IsIrreducible S) (hSc : IsClosed S) (hT : IsIrreducible T)
    (hTc : IsClosed T) (hST : S ⊂ T) : F '' S ⊂ F '' T := by
  obtain ⟨s, hs⟩ := QuasiSober.sober hS hSc
  obtain ⟨t, ht⟩ := QuasiSober.sober hT hTc
  refine ⟨Set.image_mono hST.1, fun hTS ↦ hST.2 ?_⟩
  have hFS : IsGenericPoint (F s) (F '' S) := by
    simpa [(hFcl _ hSc).closure_eq] using hs.image hFc
  have hFT : IsGenericPoint (F t) (F '' T) := by
    simpa [(hFcl _ hTc).closure_eq] using ht.image hFc
  have heq : F '' S = F '' T := (Set.image_mono hST.1).antisymm hTS
  have hts : t = s := hF t s (ht.specializes (hST.1 hs.mem)) (hFT.eq (heq ▸ hFS))
  rw [← ht.def, ← hs.def, hts]

/-- In a Noetherian sober space, an iterate of a continuous closed map that does not collapse
specializations cannot map a closed irreducible set strictly into itself. -/
theorem iterate_image_eq_of_subset [TopologicalSpace.NoetherianSpace α] [QuasiSober α]
    [T0Space α] {F : α → α} (hFc : Continuous F) (hFcl : IsClosedMap F)
    (hF : ∀ x y, x ⤳ y → F x = F y → x = y) {W : Set α} (hW : IsIrreducible W)
    (hWc : IsClosed W) (k : ℕ) (hk : F^[k] '' W ⊆ W) : F^[k] '' W = W := by
  by_contra hne
  set G := F^[k] with hG
  have hGc : Continuous G := hFc.iterate k
  have hGcl : IsClosedMap G := isClosedMap_iterate hFcl k
  have hGs := iterate_eq_of_specializes hFc hF k
  have hirr : ∀ j : ℕ, IsIrreducible (G^[j] '' W) := fun j ↦
    hW.image _ (hGc.iterate j).continuousOn
  have hcl : ∀ j : ℕ, IsClosed (G^[j] '' W) := fun j ↦ isClosedMap_iterate hGcl j _ hWc
  have hstep : ∀ j : ℕ, G^[j + 1] '' W ⊂ G^[j] '' W := by
    intro j
    induction j with
    | zero => simpa using Set.ssubset_iff_subset_ne.2 ⟨hk, hne⟩
    | succ j ih =>
      have := image_ssubset_image_of_ssubset hGc hGcl hGs (hirr _) (hcl _) (hirr _) (hcl _) ih
      rwa [← Set.image_comp, ← Set.image_comp, ← Function.iterate_succ',
        ← Function.iterate_succ'] at this
  let c : ℕ → TopologicalSpace.Closeds α := fun j ↦ ⟨G^[j] '' W, hcl j⟩
  exact not_strictAnti_of_wellFoundedLT c (strictAnti_nat_of_succ_lt fun j ↦ hstep j)

/-- **`lem:star-pcf-closed`, ⇐ (set level).** In a Noetherian sober space, let `F` be continuous
and closed and not collapse specializations, and let `B` be closed. If the postcritical set
`P = ⋃ₙ Fⁿ(B)` is closed, the `*`-PCF condition holds.

Proof as in the manuscript: each component `W` of `P` is some `Fᶜ(E)`, `E` a component of `B`
(generic points). For each component `W` of `P` there are a component `W'` of `P` with finite
forward orbit and `N` with `Fⁿ(W) ⊆ Fᵐ(W')` for `n ≥ N`: if all `Fⁿ(W)` are components take
`W' = W`; otherwise some `Fᵃ(W) ⊂ V`, `V` a component, and the set of components reached by
iterates of `V` is strictly smaller than that of `W` (it omits `W` by
`iterate_image_eq_of_subset`), so induction applies to `V`. -/
theorem starPCF_of_isClosed_iUnion_iterate_image [TopologicalSpace.NoetherianSpace α]
    [QuasiSober α] [T0Space α] {F : α → α} (hFc : Continuous F) (hFcl : IsClosedMap F)
    (hF : ∀ x y, x ⤳ y → F x = F y → x = y) {B : Set α} (hB : IsClosed B)
    (hP : IsClosed (⋃ n : ℕ, F^[n] '' B)) :
    ∀ D ∈ componentsOf B, ∃ E ∈ componentsOf B,
      (Set.range fun m : ℕ ↦ F^[m] '' E).Finite ∧
        ∃ N : ℕ, ∀ n ≥ N, ∃ m : ℕ, F^[n] '' D ⊆ F^[m] '' E := by
  set P := ⋃ n : ℕ, F^[n] '' B with hPdef
  obtain ⟨hCf, hCc, -⟩ := componentsOf_props hP
  obtain ⟨-, hCc', hBC⟩ := componentsOf_props hB
  have hirr : ∀ (n : ℕ) {S : Set α}, IsIrreducible S → IsIrreducible (F^[n] '' S) :=
    fun n S hS ↦ hS.image _ (hFc.iterate n).continuousOn
  have hcl : ∀ (n : ℕ) {S : Set α}, IsClosed S → IsClosed (F^[n] '' S) :=
    fun n S hS ↦ isClosedMap_iterate hFcl n _ hS
  have hBP : B ⊆ P := fun x hx ↦ Set.mem_iUnion.2 ⟨0, x, hx, rfl⟩
  have hPinv : ∀ a : ℕ, F^[a] '' P ⊆ P := by
    rintro a _ ⟨x, hx, rfl⟩
    obtain ⟨n, b, hb, rfl⟩ := Set.mem_iUnion.1 hx
    exact Set.mem_iUnion.2 ⟨a + n, b, hb, by rw [Function.iterate_add_apply]⟩
  have himg : ∀ (a b : ℕ) (S : Set α), F^[b + a] '' S = F^[b] '' (F^[a] '' S) := by
    intro a b S
    rw [Function.iterate_add, Set.image_comp]
  -- Each component of `P` is an iterate of a component of `B`.
  have hform : ∀ W ∈ componentsOf P, ∃ c : ℕ, ∃ E ∈ componentsOf B, W = F^[c] '' E := by
    intro W hW
    obtain ⟨w, hw⟩ := QuasiSober.sober hW.1.2 (hCc W hW)
    obtain ⟨n, b, hb, hbw⟩ := Set.mem_iUnion.1 (hW.1.1 hw.mem)
    rw [hBC] at hb
    obtain ⟨E, hE, hbE⟩ := hb
    have hTP : F^[n] '' E ⊆ P := (Set.image_mono (hE.1.1.trans hBP)).trans (hPinv n)
    have hWT : W ⊆ F^[n] '' E := (hw.mem_closed_set_iff (hcl n (hCc' E hE))).1 ⟨b, hbE, hbw⟩
    exact ⟨n, E, hE, hWT.antisymm (hW.2 ⟨hTP, hirr n hE.1.2⟩ hWT)⟩
  -- Descending induction, on the number of components reached by iterates of `W`.
  let R : Set α → Set (Set α) := fun W ↦ {V ∈ componentsOf P | ∃ a : ℕ, F^[a] '' W ⊆ V}
  have hclaim : ∀ k : ℕ, ∀ W ∈ componentsOf P, (R W).ncard = k → ∃ W' ∈ componentsOf P,
      (Set.range fun m : ℕ ↦ F^[m] '' W').Finite ∧
        ∃ N : ℕ, ∀ n ≥ N, ∃ m : ℕ, F^[n] '' W ⊆ F^[m] '' W' := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro W hW hk
    by_cases hall : ∀ n : ℕ, F^[n] '' W ∈ componentsOf P
    · refine ⟨W, hW, hCf.subset ?_, 0, fun n _ ↦ ⟨n, le_rfl⟩⟩
      rintro _ ⟨m, rfl⟩
      exact hall m
    push Not at hall
    obtain ⟨a, ha⟩ := hall
    have hTP : F^[a] '' W ⊆ P := (Set.image_mono hW.1.1).trans (hPinv a)
    obtain ⟨V, hV, hTV⟩ := exists_mem_componentsOf_of_subset hP (hirr a hW.1.2) hTP
    have hTV' : F^[a] '' W ⊂ V := Set.ssubset_iff_subset_ne.2 ⟨hTV, fun h ↦ ha (h ▸ hV)⟩
    have hsub : R V ⊂ R W := by
      refine (Set.ssubset_iff_of_subset ?_).2 ⟨W, ⟨hW, 0, by simp⟩, ?_⟩
      · rintro U ⟨hU, b, hb⟩
        exact ⟨hU, b + a, by rw [himg]; exact (Set.image_mono hTV).trans hb⟩
      · rintro ⟨-, b, hb⟩
        have h1 : F^[b] '' (F^[a] '' W) ⊂ F^[b] '' V :=
          image_ssubset_image_of_ssubset (hFc.iterate b) (isClosedMap_iterate hFcl b)
            (iterate_eq_of_specializes hFc hF b) (hirr a hW.1.2) (hcl a (hCc W hW)) hV.1.2
            (hCc V hV) hTV'
        rw [← himg] at h1
        have h2 := iterate_image_eq_of_subset hFc hFcl hF hW.1.2 (hCc W hW) (b + a)
          (h1.subset.trans hb)
        exact (h1.trans_subset hb).ne h2
    have hfin : (R W).Finite := hCf.subset fun U hU ↦ hU.1
    obtain ⟨W', hW', hfin', N, hN⟩ := ih _ (hk ▸ Set.ncard_lt_ncard hsub hfin) V hV rfl
    refine ⟨W', hW', hfin', N + a, fun n hn ↦ ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, n = j + a := ⟨n - a, by omega⟩
    obtain ⟨m, hm⟩ := hN j (by omega)
    exact ⟨m, by rw [himg]; exact (Set.image_mono hTV).trans hm⟩
  intro D hD
  obtain ⟨W, hW, hDW⟩ := exists_mem_componentsOf_of_subset hP hD.1.2 (hD.1.1.trans hBP)
  obtain ⟨W', hW', hfin, N, hN⟩ := hclaim _ W hW rfl
  obtain ⟨c, E, hE, rfl⟩ := hform W' hW'
  refine ⟨E, hE, ?_, N, fun n hn ↦ ?_⟩
  · refine ((Set.finite_range fun m : Fin c ↦ F^[m] '' E).union hfin).subset ?_
    rintro _ ⟨m, rfl⟩
    by_cases hm : m < c
    · exact Or.inl ⟨⟨m, hm⟩, rfl⟩
    · obtain ⟨j, rfl⟩ : ∃ j, m = j + c := ⟨m - c, by omega⟩
      exact Or.inr ⟨j, (himg c j E).symm⟩
  · obtain ⟨m, hm⟩ := hN n hn
    exact ⟨m + c, (Set.image_mono hDW).trans (hm.trans (himg c m E).symm.subset)⟩

/-- **`lem:star-pcf-closed` (set level).** Under the hypotheses of
`starPCF_of_isClosed_iUnion_iterate_image`, the `*`-PCF condition holds iff `⋃ₙ Fⁿ(B)` is
closed. -/
theorem starPCF_iff_isClosed_iUnion_iterate_image [TopologicalSpace.NoetherianSpace α]
    [QuasiSober α] [T0Space α] {F : α → α} (hFc : Continuous F) (hFcl : IsClosedMap F)
    (hF : ∀ x y, x ⤳ y → F x = F y → x = y) {B : Set α} (hB : IsClosed B) :
    (∀ D ∈ componentsOf B, ∃ E ∈ componentsOf B,
      (Set.range fun m : ℕ ↦ F^[m] '' E).Finite ∧
        ∃ N : ℕ, ∀ n ≥ N, ∃ m : ℕ, F^[n] '' D ⊆ F^[m] '' E) ↔
      IsClosed (⋃ n : ℕ, F^[n] '' B) :=
  ⟨isClosed_iUnion_iterate_image_of_starPCF hFcl hB,
    starPCF_of_isClosed_iUnion_iterate_image hFc hFcl hF hB⟩

end Topology

variable {X Y : Scheme.{u}}

/-- A finite morphism does not collapse a specialization: `x ⤳ y` and `g x = g y` force `x = y`
(fibres of a finite morphism are discrete; `Pcf.schemeHom_strictMono_of_locallyQuasiFinite`). -/
theorem eq_of_specializes_of_map_eq (g : X ⟶ Y) [IsFinite g] {x y : X} (hxy : x ⤳ y)
    (h : g x = g y) : x = y := by
  let := specializationOrder X
  let := specializationOrder Y
  by_contra hne
  have hlt : y < x := lt_of_le_of_ne hxy (Ne.symm hne)
  exact (schemeHom_strictMono_of_locallyQuasiFinite g hlt).ne h.symm

/-- **`lem:star-pcf-closed`, ⇐.** Let `X` be a scheme whose underlying space is Noetherian, `f` a
finite endomorphism and `B` a closed subset (e.g. `B = Branch_*(f)`). If `PC_*(f) = ⋃ₙ fⁿ(B)` is
closed, then `f` is `*`-PCF for `B`.

Hypotheses vs the manuscript ("finite surjective morphism of a variety over a field of
characteristic zero", `B = Branch_*(f)`): a variety is Noetherian, `f` finite is kept; surjectivity,
irreducibility, finite type, the characteristic and the specific choice of `B` are not used —
only that `B` is closed (`isClosed_schemeBranchZeroFull`, `isClosed_schemeBranchOneFull`). -/
theorem isStarPCF_of_isClosed_schemePostcriticalFull [TopologicalSpace.NoetherianSpace X]
    (f : X ⟶ X) [IsFinite f] {B : Set X} (hB : IsClosed B)
    (h : IsClosed (schemePostcriticalFull B f)) : IsStarPCF B f :=
  starPCF_of_isClosed_iUnion_iterate_image f.continuous f.isClosedMap
    (fun _ _ hxy ↦ eq_of_specializes_of_map_eq f hxy) hB h

/-- **`lem:star-pcf-closed`.** For a finite endomorphism `f` of a scheme with Noetherian
underlying space and a closed locus `B`, `f` is `*`-PCF iff `PC_*(f)` is closed (same hypotheses
as `isStarPCF_of_isClosed_schemePostcriticalFull`). -/
theorem isStarPCF_iff_isClosed_schemePostcriticalFull [TopologicalSpace.NoetherianSpace X]
    (f : X ⟶ X) [IsFinite f] {B : Set X} (hB : IsClosed B) :
    IsStarPCF B f ↔ IsClosed (schemePostcriticalFull B f) :=
  ⟨isClosed_schemePostcriticalFull_of_isStarPCF f hB,
    isStarPCF_of_isClosed_schemePostcriticalFull f hB⟩

/-- **`lem:star-pcf-closed`, last clause.** If `PC_*(f)` is closed (equivalently `f` is `*`-PCF),
it has finitely many irreducible components, all closed, and is their union. -/
theorem componentsOf_schemePostcriticalFull_props [TopologicalSpace.NoetherianSpace X]
    (f : X ⟶ X) {B : Set X} (h : IsClosed (schemePostcriticalFull B f)) :
    (componentsOf (schemePostcriticalFull B f)).Finite ∧
      (∀ D ∈ componentsOf (schemePostcriticalFull B f), IsClosed D) ∧
        schemePostcriticalFull B f = ⋃₀ componentsOf (schemePostcriticalFull B f) :=
  componentsOf_props h

/-- **`lem:star-pcf-closed`, last clause, from `*`-PCF.** A `*`-PCF finite endomorphism of a
scheme with Noetherian underlying space, for a closed locus `B`, has `PC_*(f)` with finitely many
irreducible components. -/
theorem finite_componentsOf_schemePostcriticalFull_of_isStarPCF
    [TopologicalSpace.NoetherianSpace X] (f : X ⟶ X) [IsFinite f] {B : Set X} (hB : IsClosed B)
    (h : IsStarPCF B f) : (componentsOf (schemePostcriticalFull B f)).Finite :=
  (componentsOf_props (isClosed_schemePostcriticalFull_of_isStarPCF f hB h)).1

end Pcf.PaperP
