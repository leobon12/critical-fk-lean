import CriticalFK.P1692
import CriticalFK.P1587Limit
import CriticalFK.P1587Ring
import CriticalFK.P1587Descend

/-! P1761: the source of a positive disk of the limit is not zero: the seeds of new disks stay away from zero (`P1692.seeds_ok`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1761
open I01 P1587

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- Sets which happen from some size on have small measure if infinitely many of the sets are small. -/
theorem tail_small {μ : Measure Ω} {S : ℕ → Set Ω} {ε : ℝ≥0∞} (h : ∀ᶠ j in atTop, μ (S j) ≤ ε) : μ {ω | ∀ᶠ j in atTop, ω ∈ S j} ≤ ε := by
  have e : {ω | ∀ᶠ j in atTop, ω ∈ S j} = ⋃ N : ℕ, ⋂ j ≥ N, S j := by
    ext ω; simp only [mem_ofPred_eq, eventually_atTop, mem_iUnion, mem_iInter]
  have hmono : Monotone fun N : ℕ => ⋂ j ≥ N, S j := fun M N hMN =>
    subset_iInter₂ fun j hj => iInter₂_subset j (le_trans hMN hj)
  rw [e, hmono.measure_iUnion]
  refine iSup_le fun N => ?_
  obtain ⟨j, hj, h1⟩ := (h.and (eventually_ge_atTop N)).exists
  exact (measure_mono (iInter₂_subset j h1)).trans hj

/-- For almost every sample the seeds at an address stay away from zero for infinitely many sizes. -/
theorem gap_ae (h : P560.Kind p) : ∀ᵐ ω ∂p.law, ∀ a, ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ j in atTop, P560.SeedGap (p.finite j ω) a δ := by
  refine ae_all_iff.2 fun a => ?_
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (zero_le)
  obtain ⟨δ, hδ, h1⟩ := P1692.seeds_ok h a hε
  rw [zero_add]
  refine (measure_mono fun ω hω => ?_).trans (tail_small h1)
  by_contra hn
  exact hω ⟨δ, hδ, fun h2 => hn h2⟩

/-- Positive callers below the roots are fresh. -/
theorem positive_fresh {x : PalmSample} {a : S12.Address} (h1 : a ≠ []) (h2 : a ≠ [0]) {d}
    (hd : finiteCaller x a = some d) (hp : d.positive = true) : d.fresh = true := by
  obtain ⟨b, i, rfl⟩ := child_name h1 h2
  rw [P873.finiteCaller_child] at hd
  obtain ⟨c, -, hd⟩ := Option.bind_eq_some_iff.1 hd
  have hm : (∃ e ∈ callerTrace x.2.1 c, detachedCaller x.2.1 c e = d) ∨ terminalCaller x.2.1 c = some d := by
    simpa [callerChildren] using List.mem_of_getElem? hd
  rcases hm with ⟨e, -, rfl⟩ | ht
  · cases hs : e.step with
    | face _ _ => simp only [detachedCaller, hs]; rfl
    | bridge _ _ =>
      simp only [detachedCaller, hs] at hp
      split_ifs at hp
      cases hp
  · exfalso
    unfold terminalCaller at ht
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    revert ht
    grind [freshCaller]

theorem source_ne (H : Fine p ω) (hg : ∀ a, ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ j in atTop, P560.SeedGap (p.finite j ω) a δ)
    {a : S12.Address} {v : S12.PrimaryNode} (h1 : a ≠ []) (h2 : a ≠ [0]) (hv : (p.limit ω).tree a = .inr v) (hs : v.2.1 = true) :
    P598.sourceOf v ≠ 0 := by
  obtain ⟨δ, hδ, hf⟩ := hg a
  have hl := H.base.node a
  obtain ⟨h3, -⟩ := P874.node_limit hv hl
  have hc : Continuous fun v : S12.PrimaryNode => P598.sourceOf v := by unfold P598.sourceOf; fun_prop
  refine (hδ.trans_le ?_).ne'
  refine ge_of_tendsto_of_frequently ((hc.tendsto _).comp h3) ?_
  refine (hf.and_eventually ((H.full a).and (signs_ev hv hl))).mono fun j ⟨h4, ⟨d, hd, hp⟩, h5⟩ => ?_
  have h6 := positive_fresh h1 h2 hd ((h5 d hd).1.trans hs)
  have h7 := h4 d hd h6
  simp only [Function.comp, finitePrimary, hd, Sum.elim_inr, id, P598.sourceOf, callerNode, h6, hp, and_self, ite_true]
  exact h7

end CriticalFK.P1761
#print axioms CriticalFK.P1761.gap_ae
#print axioms CriticalFK.P1761.source_ne
