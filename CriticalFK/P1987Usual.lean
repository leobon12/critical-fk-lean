import CriticalFK.P1987Defs

/-! P1987: countably many usual events hold together from some index on (diagonal choice), and the quiet keys. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1987
open I01 P1402 P1893

variable {c : FiniteChartCode} {P : ℕ → ℝ}

theorem usual_mono {ok ok' : ℕ → RawChartKey c → Prop} (h : Usual c P ok) (hi : ∀ j k, ok j k → ok' j k) : Usual c P ok' := by
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => ?_) h
  have := reference_probability c (P j)
  exact measureReal_mono fun k hk h' => hk (hi j k h')

/-- **Diagonal choice.** -/
theorem usual_all (ok : ℕ → ℕ → RawChartKey c → Prop) (h : ∀ n, Usual c P (ok n)) :
    ∃ o : ℕ → RawChartKey c → Prop, Usual c P o ∧ ∀ n, ∀ᶠ j in atTop, ∀ k, o j k → ok n j k := by
  have h1 : ∀ n, Usual c P fun j k => ∀ i ≤ n, ok i j k := by
    intro n
    induction n with
    | zero => exact usual_mono (h 0) fun j k hk i hi => by obtain rfl := Nat.le_zero.1 hi; exact hk
    | succ n ih =>
      refine usual_mono (ih.and (h (n+1))) fun j k hk i hi => ?_
      rcases Nat.le_succ_iff.1 hi with hi | rfl
      · exact hk.1 i hi
      · exact hk.2
  have h2 : ∀ n : ℕ, ∃ t : ℕ, ∀ j ≥ t, (completedReferenceLaw c (P j)).real {k | ¬ ∀ i ≤ n, ok i j k} < 1 / ((n : ℝ) + 1) := fun n =>
    eventually_atTop.1 ((h1 n).eventually (gt_mem_nhds Nat.one_div_pos_of_nat))
  choose t ht using h2
  let T : ℕ → ℕ := fun n => n + ∑ i ∈ Finset.range (n+1), t i
  have hT : ∀ n, n ≤ T n ∧ t n ≤ T n := fun n => ⟨Nat.le_add_right _ _,
    (Finset.single_le_sum (f := t) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ n)).trans (Nat.le_add_left _ _)⟩
  have hmono : Monotone T := monotone_nat_of_le_succ fun n => by
    simp only [T]; rw [Finset.sum_range_succ _ (n+1)]; omega
  refine ⟨fun j k => ∀ n, T n ≤ j → ok n j k, ?_, fun n => (eventually_ge_atTop (T n)).mono fun j hj k hk => hk n hj⟩
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨T N, fun j hj => ?_⟩
  have := reference_probability c (P j)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  -- the last index which is in force at j
  let n := Nat.findGreatest (fun n => T n ≤ j) j
  have hn : T n ≤ j := Nat.findGreatest_spec (P := fun n => T n ≤ j) ((hT N).1.trans hj) hj
  have hNn : N ≤ n := Nat.le_findGreatest ((hT N).1.trans hj) hj
  have hsub : {k | ¬ ∀ n, T n ≤ j → ok n j k} ⊆ {k | ¬ ∀ i ≤ n, ok i j k} := fun k hk h' => hk fun i hi =>
    h' i (Nat.le_findGreatest ((hT i).1.trans hi) hi)
  refine (measureReal_mono hsub).trans_lt ((ht n j ((hT n).2.trans hn)).trans_le (le_trans ?_ hN.le))
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hNn)

/-- The two statements on the discrepancies of the reference keys which the surgery needs beyond `KeyTypical`. -/
def QuietKeys : Prop := OnScales fun c _ P =>
  Usual c P (fun j k => ∀ i, |(keyDiscrepancy c k i : ℝ)| ≤ P j ^ (5/8 : ℝ)) ∧
    ∀ v : Fin c.key.schema.chunks → ℤ, v ≠ 0 → ∀ q : ℤ, Usual c P fun _ k => ∑ i, v i * keyDiscrepancy c k i ≠ q

theorem quiet_of (h : QuietKeys) : OnScales fun c _ P => ∃ ok, Usual c P ok ∧ Quiet c P ok := by
  intro c hc bound P hP hlim
  obtain ⟨h1, h2⟩ := h c hc bound P hP hlim
  let ι := {v : Fin c.key.schema.chunks → ℤ // v ≠ 0} × ℤ
  obtain ⟨o, ho, h3⟩ := usual_all (c := c) (P := P) (fun n j k => (∀ i, |(keyDiscrepancy c k i : ℝ)| ≤ P j ^ (5/8 : ℝ)) ∧
    ∀ z : ι, Encodable.encode z = n → ∑ i, z.1.1 i * keyDiscrepancy c k i ≠ z.2) fun n => by
      by_cases hz : ∃ z : ι, Encodable.encode z = n
      · obtain ⟨z, rfl⟩ := hz
        refine usual_mono (h1.and (h2 z.1.1 z.1.2 z.2)) fun j k hk => ⟨hk.1, fun z' hz' => ?_⟩
        rw [Encodable.encode_injective hz']; exact hk.2
      · exact usual_mono h1 fun j k hk => ⟨hk, fun z hz' => (hz ⟨z, hz'⟩).elim⟩
  refine ⟨o, ho, ⟨(h3 0).mono fun j hj k hk => (hj k hk).1, fun v hv q => ?_⟩⟩
  exact (h3 (Encodable.encode ((⟨v, hv⟩, q) : ι))).mono fun j hj k hk => (hj k hk).2 (⟨v, hv⟩, q) rfl

end CriticalFK.P1987
