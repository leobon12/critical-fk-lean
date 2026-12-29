import CriticalFK.P38LocalCollection
import Mathlib.Topology.MetricSpace.Thickening

/-! Exact local agreement is closed in the matching topology. Restriction itself
need not be continuous when a loop touches the edge of the window. The closed
relation is enough to pass agreement probabilities to weak coupling limits. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical

namespace CriticalFK.P38
open ST3

theorem isOpen_trace_subset {U : Set Sphere} (hU : IsOpen U) :
    IsOpen {a : Loop | a.trace ⊆ U} := by
  apply Metric.isOpen_iff.2
  intro a ha
  obtain ⟨δ, hδ, hd⟩ := (isCompact_range (Quot.out a).continuous).exists_thickening_subset_open hU ha
  refine ⟨δ, hδ, ?_⟩
  intro b hb x hx
  obtain ⟨t, rfl⟩ := hx
  have hb' : P12.frechet (Quot.out b) (Quot.out a) < δ := hb
  obtain ⟨e, he⟩ := P12.frechet_exists_lt hb'
  apply hd
  apply Metric.mem_thickening_iff.2
  refine ⟨(Quot.out a) (e t), mem_range_self _, ?_⟩
  exact (ContinuousMap.dist_apply_le_dist
    (f := Quot.out b) (g := P12.reparam (Quot.out a) e) t).trans_lt he

theorem collection_matches_of_dist_lt {Γ Δ : LoopCollection} {ε : ℝ}
    (h : dist Γ Δ < ε) :
    P12.Matches (fun a : NonconstantLoop => a.val.diameter) ε
      Γ.multiplicity Δ.multiplicity := by
  change collectionDist Γ Δ < ε at h
  rw [P12.collectionDist_eq] at h
  obtain ⟨δ, _, hδε, hM⟩ := P12.bdist_exists_lt
    (show 0 ≤ Metric.diam (univ : Set Sphere) / 2 by positivity)
    P12.diameter_bound h
  exact P12.matches_mono hM hδε.le

theorem multiplicity_le_of_approx_local_agreement
    {A : Set NonconstantLoop} (hA : IsOpen A) {Γ Δ : LoopCollection}
    (happrox : ∀ ε > (0 : ℝ), ∃ Γ' Δ' : LoopCollection,
      dist Γ Γ' < ε ∧ dist Δ' Δ < ε ∧
        ∀ b ∈ A, Γ'.multiplicity b = Δ'.multiplicity b)
    {a : NonconstantLoop} (ha : a ∈ A) : Γ.multiplicity a ≤ Δ.multiplicity a := by
  let w : NonconstantLoop → ℝ := fun b => b.val.diameter
  have hwa : 0 < w a := a.property
  let S : Set NonconstantLoop := {b | w a / 2 < w b ∧ Δ.multiplicity b ≠ 0} \ {a}
  have hS : S.Finite := (Δ.locallyFinite (w a / 2) (by positivity)).sdiff
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hS.isClosed.isOpen_compl a
    (by simp [S])
  obtain ⟨η, hη, hηA⟩ := Metric.isOpen_iff.mp hA a ha
  let ε := min (w a / 16) (min (δ / 4) (η / 2))
  have hε : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hεw : ε ≤ w a / 16 := min_le_left _ _
  have hεδ : ε ≤ δ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hεη : ε ≤ η / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨Γ', Δ', hΓ', hΔ', heq⟩ := happrox ε hε
  obtain ⟨M, hM⟩ := collection_matches_of_dist_lt hΓ'
  obtain ⟨N, hN⟩ := collection_matches_of_dist_lt hΔ'
  let src (i : Fin (Γ.multiplicity a)) : P12.Occ Γ.multiplicity := ⟨(a, i.val), i.isLt⟩
  have hex (i : Fin (Γ.multiplicity a)) :
      ∃ (j : P12.Occ Γ'.multiplicity) (j' : P12.Occ Δ'.multiplicity)
        (k : P12.Occ Δ.multiplicity),
        M.rel (src i) j ∧ j.val = j'.val ∧ N.rel j' k ∧ k.val.1 = a := by
    obtain ⟨j, hj⟩ := hM.2.1 (src i) (by change ε < w a / 2; linarith)
    have hdj := hM.1 (src i) j hj
    change dist a j.val.1 ≤ ε at hdj
    have hjA : j.val.1 ∈ A := hηA (by
      rw [Metric.mem_ball, dist_comm]
      linarith)
    let j' : P12.Occ Δ'.multiplicity := ⟨j.val, by rw [← heq _ hjA]; exact j.property⟩
    obtain ⟨k, hk⟩ := hN.2.1 j' (by
      change ε < w j.val.1 / 2
      have hl := le_abs_self (w a - w j.val.1)
      have hb : |w a - w j.val.1| ≤ 2 * dist a j.val.1 := diameter_lipschitz _ _
      linarith)
    refine ⟨j, j', k, hj, rfl, hk, ?_⟩
    have hdk := hN.1 j' k hk
    change dist j.val.1 k.val.1 ≤ ε at hdk
    have hdak : dist a k.val.1 ≤ 2 * ε := by
      linarith [dist_triangle a j.val.1 k.val.1]
    by_contra hne
    have hb : |w a - w k.val.1| ≤ 2 * dist a k.val.1 := diameter_lipschitz _ _
    have hmem : k.val.1 ∈ S :=
      ⟨⟨by linarith [le_abs_self (w a - w k.val.1)],
        Nat.ne_zero_of_lt k.property⟩, by simpa using hne⟩
    exact hball (by rw [Metric.mem_ball, dist_comm]; linarith) hmem
  choose j j' k hj he hk hka using hex
  let f : Fin (Γ.multiplicity a) → Fin (Δ.multiplicity a) := fun i =>
    ⟨(k i).val.2, by rw [← hka i]; exact (k i).property⟩
  have hf : Function.Injective f := by
    intro i l hil
    have hkl : k i = k l := Subtype.ext
      (Prod.ext ((hka i).trans (hka l).symm) (congrArg Fin.val hil))
    have hj'l : j' i = j' l := N.left_unique (hk i) (hkl ▸ hk l)
    have hjl : j i = j l := Subtype.ext
      ((he i).trans ((congrArg Subtype.val hj'l).trans (he l).symm))
    have hs : src i = src l := M.left_unique (hj i) (hjl ▸ hj l)
    exact Fin.ext (congrArg (fun p : P12.Occ Γ.multiplicity => p.val.2) hs)
  simpa using Fintype.card_le_of_injective f hf

theorem isClosed_filterCollection_agreement {A : Set Loop} (hA : IsOpen A) :
    IsClosed {p : LoopCollection × LoopCollection |
      filterCollection A p.1 = filterCollection A p.2} := by
  apply IsSeqClosed.isClosed
  intro p q hp hq
  apply (filterCollection_eq_iff A q.1 q.2).2
  intro a ha
  have happrox : ∀ ε > (0 : ℝ), ∃ Γ' Δ' : LoopCollection,
      dist q.1 Γ' < ε ∧ dist Δ' q.2 < ε ∧
        ∀ b : NonconstantLoop, b.val ∈ A → Γ'.multiplicity b = Δ'.multiplicity b := by
    intro ε hε
    have he₁ := Metric.tendsto_nhds.1 (continuous_fst.tendsto q |>.comp hq) ε hε
    have he₂ := Metric.tendsto_nhds.1 (continuous_snd.tendsto q |>.comp hq) ε hε
    obtain ⟨n, hn₁, hn₂⟩ := (he₁.and he₂).exists
    exact ⟨(p n).1, (p n).2, by rwa [dist_comm], hn₂,
      (filterCollection_eq_iff A _ _).1 (hp n)⟩
  have hopen := hA.preimage (continuous_subtype_val : Continuous (Subtype.val : NonconstantLoop → Loop))
  apply Nat.le_antisymm (multiplicity_le_of_approx_local_agreement hopen happrox ha)
  apply multiplicity_le_of_approx_local_agreement hopen ?_ ha
  intro ε hε
  obtain ⟨Γ', Δ', hΓ', hΔ', he⟩ := happrox ε hε
  exact ⟨Δ', Γ', by rwa [dist_comm], by rwa [dist_comm], fun b hb => (he b hb).symm⟩

theorem isClosed_localCollection_agreement {U : Set Sphere} (hU : IsOpen U) :
    IsClosed {p : LoopCollection × LoopCollection |
      localCollection U p.1 = localCollection U p.2} :=
  isClosed_filterCollection_agreement (isOpen_trace_subset hU)

theorem isOpen_local_discrepancy {U : Set Sphere} (hU : IsOpen U) :
    IsOpen {p : LoopCollection × LoopCollection |
      ∃ a : NonconstantLoop, a.val.trace ⊆ U ∧ p.1.multiplicity a ≠ p.2.multiplicity a} := by
  have he : {p : LoopCollection × LoopCollection |
      ∃ a : NonconstantLoop, a.val.trace ⊆ U ∧ p.1.multiplicity a ≠ p.2.multiplicity a} =
      {p | localCollection U p.1 = localCollection U p.2}ᶜ := by
    ext p
    exact (localCollection_ne_iff U _ _).symm
  rw [he]
  exact (isClosed_localCollection_agreement hU).isOpen_compl

#print axioms isClosed_localCollection_agreement
#print axioms isOpen_local_discrepancy

end CriticalFK.P38
