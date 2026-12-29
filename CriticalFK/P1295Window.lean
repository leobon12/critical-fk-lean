import CriticalFK.P1295Defs
import CriticalFK.P958Main
import CriticalFK.P562StageTape
import CriticalFK.P843Entries
import CriticalFK.P1289PlanDefs

/-! P1295: one of finitely many windows, and its target. A window of length 1/M inside the
interval of length 2η around s has a target on the dense birth list. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1295
open I01 P559

theorem window_index {η s : ℝ} (hη : 0 < η) (h1 : 2 * η ≤ s) (h2 : s ≤ 1) {M : ℕ}
    (hM : 1 / η ≤ M) : ∃ m : ℕ, 1 ≤ m ∧ m < M ∧ (m : ℝ) / M ≤ s ∧ s ≤ ((m : ℝ) + 1) / M := by
  have hM0 : (0 : ℝ) < M := (by positivity : 0 < 1 / η).trans_le hM
  have hηM : 1 ≤ η * M := by rwa [div_le_iff₀ hη, mul_comm] at hM
  have hs : 2 ≤ s * M := by nlinarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ⌈s * M⌉₊ = m + 1 :=
    ⟨⌈s * M⌉₊ - 1, by have : 0 < ⌈s * M⌉₊ := Nat.ceil_pos.2 (by linarith); omega⟩
  have hu : s * M ≤ (m : ℝ) + 1 := by have := Nat.le_ceil (s * M); rw [hm] at this; exact_mod_cast this
  have hl : (m : ℝ) < s * M := by
    have := Nat.ceil_lt_add_one (show 0 ≤ s * M by linarith)
    rw [hm] at this; push_cast at this; linarith
  refine ⟨m, ?_, ?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  · have : (m : ℝ) < M := hl.trans_le (by nlinarith)
    exact_mod_cast this
  · rw [div_le_iff₀ hM0]; exact hl.le
  · rw [le_div_iff₀ hM0]; exact hu

theorem slot_in_window {m M p : ℕ} (hm : 1 ≤ m) (hmM : m < M) (hp : M ≤ p) :
    ∃ n : ℕ, 1 ≤ n ∧ n < p ∧ (m : ℝ) / M ≤ (n : ℝ) / p ∧ (n : ℝ) / p ≤ ((m : ℝ) + 1) / M := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hpM : (M : ℝ) ≤ p := by exact_mod_cast hp
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hq : (0 : ℝ) < m * p / M := by positivity
  have hu := Nat.ceil_lt_add_one hq.le
  have hstep : (m : ℝ) * p / M + 1 ≤ (m + 1) * p / M := by
    rw [add_mul, add_div, one_mul]
    have : 1 ≤ (p : ℝ) / M := by rwa [one_le_div hM0]
    linarith
  refine ⟨⌈(m : ℝ) * p / M⌉₊, Nat.ceil_pos.2 hq, ?_, ?_, ?_⟩
  · have h : ((m : ℝ) + 1) * p / M ≤ p := by
      rw [div_le_iff₀ hM0]
      have : (m : ℝ) + 1 ≤ M := by exact_mod_cast hmM
      nlinarith
    exact_mod_cast (hu.trans_le (hstep.trans h))
  · rw [le_div_iff₀ hp0]
    calc (m : ℝ) / M * p = m * p / M := by ring
      _ ≤ _ := Nat.le_ceil _
  · rw [div_le_iff₀ hp0]
    calc (⌈(m : ℝ) * p / M⌉₊ : ℝ) ≤ (m + 1) * p / M := (hu.trans_le hstep).le
      _ = _ := by ring

theorem target_some {k : ℕ} {x : FiniteSample k} (hx : P657.DenseSeeds x.2)
    (c : FanCaller (ST1.representative x.1.1)) {g : ℕ} (h1 : g ∈ c.originalRim)
    (h2 : g ∈ c.eligible) (h3 : g ≠ c.active) : ∃ t, c.target x = some t ∧ t ∈ c.eligible := by
  obtain ⟨j, hj⟩ := (P843.targetAt_hits hx c h1).nonempty
  have h : ∃ j, ∃ t, c.targetAt x j = some t ∧ t ∈ c.eligible ∧ t ≠ c.active := ⟨j, g, hj, h2, h3⟩
  obtain ⟨t, ht, hm, -⟩ := Nat.find_spec h
  exact ⟨t, by unfold FanCaller.target; rw [dite_eq_left h]; exact ht, hm⟩

/-- The query with source zero and the window [m/M,(m+1)/M] has a target in the window. -/
theorem window_target {k : ℕ} {x : FiniteSample k} (hx : P657.DenseSeeds x.2)
    {D : EmbeddedDisk (ST1.representative x.1.1)} (hD : D.boundary.Nodup) {m M : ℕ} (hm : 1 ≤ m)
    (hmM : m < M) (hp : M ≤ D.filling.1) {q : DiskEntry} (hq : q.1 = 0)
    (hl : q.2 = [((m : ℝ) / M, ((m : ℝ) + 1) / M)]) :
    ∃ g, (mapQuery x D q).target x = some g ∧ g ∈ (mapQuery x D q).eligible := by
  obtain ⟨n, h1, h2, h3, h4⟩ := slot_in_window hm hmM hp
  have hlen : D.boundary.length = D.filling.1 := P656.boundary_length D
  have hn : n < D.boundary.length := by omega
  have hidx : D.boundary.idxOf D.boundary[n] = n := hD.idxOf_getElem n hn
  have hmem : D.boundary[n] ∈ D.boundary := List.getElem_mem hn
  refine target_some hx _ (g := D.boundary[n]) hmem ?_ ?_
  · refine List.mem_filter.2 ⟨hmem, ?_⟩
    simp only [decide_eq_true_eq]
    have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have hmM' : (m : ℝ) + 1 ≤ M := by exact_mod_cast hmM
    rw [hidx, DiskEntry.Asks, hl]
    exact ⟨_, List.mem_singleton_self _, by positivity, div_lt_div_of_pos_right (lt_add_one _) hM0, (div_le_one hM0).2 hmM', h3, h4⟩
  · have hs : (mapQuery x D q).sourceIndex = 0 := by
      change ((cyclicSlot D.filling.1 q.1).map Fin.val).getD 0 = 0
      exact P1289.zeroSlot_of_nonpos hq.le _
    unfold FanCaller.active
    rw [hs]
    change D.boundary[n] ≠ D.boundary[0]?.getD 0
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    intro h
    have := (hD.getElem_inj_iff).1 h
    omega

theorem dense_ae {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} (hp : IsPrimaryExtraction p)
    (c : FiniteChartCode) (bound j : ℕ) :
    ∀ᵐ z ∂finiteChartMeasure p c bound j, P657.DenseSeeds (p.finite j z.1).2.1.2 := by
  have h0 : ∀ᵐ u ∂seedsLaw, P657.DenseSeeds u := P958.Gap4_of.mono fun _ h => h.1
  have h1 : ∀ᵐ u ∂(pairLaw (p.scale j)).map P562.palmTape, P657.DenseSeeds u :=
    (P562.pairLaw_tape_ac (p.scale j)).ae_le h0
  have hm : Measurable P562.palmTape := P562.palmTape_measurable
  have h2 : ∀ᵐ x ∂pairLaw (p.scale j), P657.DenseSeeds x.2.1.2 := ae_of_ae_map hm.aemeasurable h1
  rw [← (hp.2.1 j).2.2] at h2
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have h3 := ae_of_ae_map (hp.2.1 j).2.1.aemeasurable h2
  exact ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae h3)

end CriticalFK.P1295
