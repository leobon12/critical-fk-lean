import CriticalFK.P1697Route
import CriticalFK.P1697Cases
import CriticalFK.P1696Tree
import CriticalFK.P964

/-! P1697: all label coordinates of a node follow from the positions; the number of the target of an explored caller; a caller which is
stopped at its start. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1697
open I01 S08 P1153 P1159 P1163 P560 P594
open P1696 (V V_le along reqs piece)

variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}

theorem label_le (h : Run c P x m t C) (a : S12.Address) (j : ℕ) : labelAt t a j ≤ 1 := by
  refine le_of_tendsto (label_lim h a j) ?_
  filter_upwards [caller_ev h a] with n ⟨d, h1, h2, h3, _⟩
  obtain ⟨u, hu, -⟩ := all_targets (x := x n) h3 j
  rw [label_fin h1 hu, div_le_one (by exact_mod_cast h2), ← P656.boundary_length]
  exact_mod_cast List.idxOf_le_length

/-- **The positions give all label coordinates.** -/
theorem labels_form (h : Run c P x m t C) (hA : Aimed t) {a : S12.Address} {v} (hv : t a = .inr v) :
    v.2.2.2.2.2.2.2 = (fun j => .inr (labelAt t a j),
      fun i => .inr (if labelAt t a i.unpair.1 ≤ labelAt t a i.unpair.2 then 0 else 1)) := by
  obtain ⟨H, g, -⟩ := h.base
  have hn := (P873.node_limit (p := seqData P x t H) (ω := ()) hv (h.seq.node a)).1
  have hn : Tendsto (fun n => Sum.elim (fun _ => v) id (fin P x n a)) atTop (𝓝 v) := hn
  refine Prod.ext (funext fun j => ?_) (funext fun i => ?_)
  · have h1 : Tendsto (fun n => (Sum.elim (fun _ => v) id (fin P x n a)).2.2.2.2.2.2.2.1 j) atTop (𝓝 (v.2.2.2.2.2.2.2.1 j)) :=
      ((show Continuous fun v : S12.PrimaryNode => v.2.2.2.2.2.2.2.1 j by fun_prop).tendsto _).comp hn
    have h2 : v.2.2.2.2.2.2.2.1 j ∈ range (Sum.inr : ℝ → Unit ⊕ ℝ) := by
      refine isClosed_range_inr.mem_of_tendsto h1 ?_
      filter_upwards [caller_ev h a] with n ⟨d, q1, q2, q3, _⟩
      obtain ⟨u, hu, -⟩ := all_targets (x := x n) q3 j
      simp only [fin, finitePrimary, q1, Sum.elim_inr, id, callerNode, hu]
      exact ⟨_, rfl⟩
    obtain ⟨r, hr⟩ := h2
    have h3 : labelAt t a j = r := by simp only [labelAt, hv, Sum.elim_inr, ← hr, id]
    dsimp only
    rw [h3, hr]
  · set i₁ := i.unpair.1
    set i₂ := i.unpair.2
    have h1 : Tendsto (fun n => (Sum.elim (fun _ => v) id (fin P x n a)).2.2.2.2.2.2.2.2 i) atTop (𝓝 (v.2.2.2.2.2.2.2.2 i)) :=
      ((show Continuous fun v : S12.PrimaryNode => v.2.2.2.2.2.2.2.2 i by fun_prop).tendsto _).comp hn
    have form : ∀ᶠ n in atTop, ∃ k₁ k₂ : ℕ, ∃ l : ℝ, 0 < l ∧ labelAt (fin P x n) a i₁ = k₁ / l ∧ labelAt (fin P x n) a i₂ = k₂ / l ∧ (i₁ = i₂ → k₁ = k₂) ∧
        (Sum.elim (fun _ => v) id (fin P x n a)).2.2.2.2.2.2.2.2 i = .inr (if k₁ ≤ k₂ then 0 else 1) := by
      filter_upwards [caller_ev h a] with n ⟨d, q1, q2, q3, _⟩
      obtain ⟨u, hu, -⟩ := all_targets (x := x n) q3 i₁
      obtain ⟨w, hw, -⟩ := all_targets (x := x n) q3 i₂
      refine ⟨_, _, d.disk.filling.1, by exact_mod_cast q2, label_fin q1 hu, label_fin q1 hw, fun h => ?_, ?_⟩
      · rw [h] at hu; cases hu.symm.trans hw; rfl
      · simp only [fin, finitePrimary, q1, Sum.elim_inr, id, callerNode]
        rw [show d.targetAt (x n).2.1 i.unpair.1 = some u from hu, show d.targetAt (x n).2.1 i.unpair.2 = some w from hw]
    have h2 : v.2.2.2.2.2.2.2.2 i ∈ range (Sum.inr : ℕ → Unit ⊕ ℕ) := by
      refine isClosed_range_inr.mem_of_tendsto h1 ?_
      filter_upwards [form] with n ⟨_, _, _, _, _, _, _, q⟩
      exact ⟨_, q.symm⟩
    obtain ⟨r, hr⟩ := h2
    rw [← hr] at h1
    have h3 := P964.eq_inr h1
    dsimp only
    rw [← hr]
    congr 1
    rcases lt_trichotomy (labelAt t a i₁) (labelAt t a i₂) with hl | hl | hl
    · rw [ite_eq_left hl.le]
      obtain ⟨n, ⟨k₁, k₂, l, hl0, q1, q2, -, q3⟩, q4, q5⟩ := (form.and (h3.and ((label_lim h a i₁).eventually_lt (label_lim h a i₂) hl))).exists
      rw [q1, q2, div_lt_div_iff_of_pos_right hl0] at q5
      rw [q3, ite_eq_left (by exact_mod_cast q5.le)] at q4
      exact (Sum.inr.inj q4).symm
    · rw [ite_eq_left hl.le]
      by_cases hp : Present t a i₁
      · have hij := h.fine.extra.labels.inj a i₁ i₂ hp hl
        obtain ⟨n, ⟨k₁, k₂, l, hl0, -, -, q2, q3⟩, q4⟩ := (form.and h3).exists
        rw [q3, ite_eq_left (q2 hij).le] at q4
        exact (Sum.inr.inj q4).symm
      · have h4 := hA.outside a i₁ i₂ hp (by unfold Present at hp ⊢; rwa [← hl])
        simp only [orderAt, hv, Sum.elim_inr, i₁, i₂, Nat.pair_unpair, ← hr, id] at h4
        exact h4
    · rw [ite_eq_right (not_le.2 hl)]
      obtain ⟨n, ⟨k₁, k₂, l, hl0, q1, q2, -, q3⟩, q4, q5⟩ := (form.and (h3.and ((label_lim h a i₂).eventually_lt (label_lim h a i₁) hl))).exists
      rw [q1, q2, div_lt_div_iff_of_pos_right hl0] at q5
      rw [q3, ite_eq_right (not_le.2 (by exact_mod_cast q5))] at q4
      exact (Sum.inr.inj q4).symm

theorem below_nil (a : S12.Address) : below a [] = a := by unfold below; split_ifs with h <;> simp [h]

theorem labelsOf_subtree (t : S12.PrimaryInput) {a : S12.Address} {v} (hv : t a = .inr v) : labelsOf (subtree a t) = v.2.2.2.2.2.2.2 := by
  simp only [labelsOf, subtree, below_nil, hv, rekey, Sum.map_inr, Sum.elim_inr]

/-- From some size on every explored caller has a target. -/
theorem aims_ev (h : Run c P x m t C) : ∀ᶠ n in atTop, Aims c (x n) := by
  obtain ⟨H, g, -⟩ := h.base
  have key : ∀ e ∈ ((mosaicRequests c.key.requests).filterMap explores).toFinset, ∀ᶠ n in atTop,
      ∃ d u, mosaicCaller (x n) e = some d ∧ d.target (x n).2.1 = some u := by
    intro e he
    obtain ⟨r, hr, hr'⟩ := List.mem_filterMap.1 (List.mem_toFinset.1 he)
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
    obtain ⟨a, v, -, hf⟩ := follow_at g h.real hi
    rw [(explores_some hr').1] at hf
    filter_upwards [hf, caller_ev h a] with n h1 ⟨d, h2, _, _, u, h3⟩
    exact ⟨d, u, h1.trans h2, h3⟩
  filter_upwards [(eventually_all_finset _).2 key] with n hn e he using hn e (List.mem_toFinset.2 he)

/-- **The number of the target** is the same in both runs. -/
theorem number_ev {P' x' m' t' C'} (h : Run c P x m t C) (h' : Run c P' x' m' t' C') {e : S12.Address} (he : Explored c e) :
    ∃ N, (∀ᶠ n in atTop, ∀ d, mosaicCaller (x n) e = some d → d.target (x n).2.1 = d.targetAt (x n).2.1 N) ∧
      ∀ᶠ n in atTop, ∀ d, mosaicCaller (x' n) e = some d → d.target (x' n).2.1 = d.targetAt (x' n).2.1 N := by
  obtain ⟨n₀, h0⟩ := (aims_ev h).exists
  refine ⟨(targetPoolIndex (x n₀) e).getD 0, ?_, ?_⟩
  · filter_upwards [aims_ev h] with n h1 d hd
    obtain ⟨d', u, h2, h3⟩ := h1 e he
    cases hd.symm.trans h2
    obtain ⟨N, h4, h5⟩ := P1337.index_of h2 h3
    rw [← same_target (h.real n) h1 (h.real n₀) h0 he, h4, Option.getD_some, h3, h5]
  · filter_upwards [aims_ev h'] with n h1 d hd
    obtain ⟨d', u, h2, h3⟩ := h1 e he
    cases hd.symm.trans h2
    obtain ⟨N, h4, h5⟩ := P1337.index_of h2 h3
    rw [← same_target (h'.real n) h1 (h.real n₀) h0 he, h4, Option.getD_some, h3, h5]

/-- **A caller which is stopped at its start** has the labels of the entry of the terminal. -/
theorem start_case (h : Run c P x m t C) {e a : S12.Address} (hf : ∀ᶠ n in atTop, mosaicCaller (x n) e = finiteCaller (x n) a)
    {i : ℕ} {b ι} (hb : TermIndex c b ι) (hent : ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks),
      cutEntry c x P m b ι = terminalEntry x (piece c x P m i (.terminal e .start))) : labelsOf (subtree a t) = labelsOf (C.2.2 b ι) := by
  have hc : Continuous labelsOf := (continuous_const.sumElim (by fun_prop)).comp (continuous_apply _)
  have h1 := (hc.tendsto _).comp (P1696.entry_lim h b ι)
  have h2 := (hc.tendsto _).comp (((continuous_subtree a).tendsto _).comp ((tendsto_pi_nhds.2 h.seq.node).mono_left V_le))
  refine tendsto_nhds_unique h2 (h1.congr' ?_)
  obtain ⟨δ, hδ, hl⟩ := h.long
  filter_upwards [along hl, along hf, along (caller_ev h a)] with n h3 h4 ⟨d, h5, h6, _⟩
  obtain ⟨d', h7, -⟩ := P1696.entry_long (h.big n) hδ (h3.2 b ι hb)
  simp only [Function.comp, h7, Option.map_some, Option.getD_some]
  rw [subtree_finitePrimary _ _ _ h5]
  rw [hent] at h7
  exact start_labels h7 (h4.trans h5) h6 _ _ _

end CriticalFK.P1697
