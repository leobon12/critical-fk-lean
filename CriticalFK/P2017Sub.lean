import CriticalFK.P2017Seq

/-! P2017. Subsequences of a run: hits come from subsequences, and on a subsequence the targets of all loose callers are sharp (`sharp_ex`). -/
noncomputable section
open Set Filter Topology
open scoped Classical NNReal BigOperators
namespace CriticalFK.P2017
open I01 P1402 P1923 P1893 P1957 P1986
open P1302 (callers readsTarget)
open P965 (Fixed Sharp)

variable {c : FiniteChartCode} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {s : ChartScales} {w : ℕ → ℕ} {φ : ℕ → ℕ}

theorem run_sub (H : Run c Q M X s) (h : StrictMono φ) : Run c (fun j => Q (φ j)) (fun j => M (φ j)) (fun j => X (φ j)) s :=
  ⟨H.sep, H.scale.comp h.tendsto_atTop, fun j => H.one _, fun j => H.draft _, fun i j => H.kind _ _, fun j => H.typ _, H.gen, H.near.comp h.tendsto_atTop⟩

theorem hit_sub (h : StrictMono φ) (H : Hit c (fun j => Q (φ j)) (fun j => M (φ j)) (fun j => X (φ j)) fun j => w (φ j)) : Hit c Q M X w := by
  obtain ⟨A, v, q, H⟩ := H
  exact ⟨A, v, q, h.tendsto_atTop.frequently H⟩

/-- A place which is infinitely often a reading is a hit. -/
theorem hit_seen (H : Run c Q M X s) {a : S12.Address} (ha : a ∈ callers c) {y : ℕ → ℤ} (hy : Seen c Q M X a y) (h : ∃ᶠ j in atTop, (w j : ℤ) = y j) :
    Hit c Q M X w := by
  obtain ⟨v, -, q, h1⟩ := seen_cb H hy a ha (.of_forall fun _ => rfl)
  exact ⟨_, v, q, (h.and_eventually h1).mono fun j hj => hj.1.trans hj.2⟩

/-- Integers whose values converge in the extended line. -/
theorem sharp_of {y : ℕ → ℤ} {l : EReal} (h : Tendsto (fun j => ((y j : ℝ) : EReal)) atTop (𝓝 l)) : Sharp y := by
  induction l using EReal.rec with
  | bot =>
    refine .inr (.inr (tendsto_atBot.2 fun b => ?_))
    filter_upwards [h.eventually (gt_mem_nhds (EReal.bot_lt_coe (b : ℝ)))] with j hj
    have : (y j : ℝ) < b := by exact_mod_cast hj
    exact_mod_cast this.le
  | top =>
    refine .inr (.inl (tendsto_atTop.2 fun b => ?_))
    filter_upwards [h.eventually (lt_mem_nhds (EReal.coe_lt_top (b : ℝ)))] with j hj
    have : (b : ℝ) < y j := by exact_mod_cast hj
    exact_mod_cast this.le
  | coe r =>
    have h1 : Tendsto (fun j => (y j : ℝ)) atTop (𝓝 r) := by exact_mod_cast h
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually (Metric.ball_mem_nhds r (show (0:ℝ) < 1/2 by norm_num)))
    refine .inl ⟨y N, eventually_atTop.2 ⟨N, fun j hj => ?_⟩⟩
    have a1 := hN j hj; have a2 := hN N le_rfl
    simp only [Metric.mem_ball, Real.dist_eq, abs_lt] at a1 a2
    have e1 : (y j : ℝ) < y N + 1 := by linarith
    have e2 : (y N : ℝ) < y j + 1 := by linarith
    have e1 : y j < y N + 1 := by exact_mod_cast e1
    have e2 : y N < y j + 1 := by exact_mod_cast e2
    omega

/-- Countably many sequences of integers are sharp on one subsequence. -/
theorem sharp_all {ι : Type} [Countable ι] (y : ι → ℕ → ℤ) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, Sharp fun j => y i (φ j) := by
  obtain ⟨l, φ, h1, h2⟩ := CompactSpace.tendsto_subseq fun j => (fun i => ((y i j : ℝ) : EReal) : ι → EReal)
  exact ⟨φ, h1, fun i => sharp_of ((tendsto_pi_nhds.1 h2) i)⟩

/-- **On a subsequence the targets of the loose callers are sharp.** -/
theorem sharp_ex (H : Run c Q M X s) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ LooseSharp c (fun j => Q (φ j)) (fun j => M (φ j)) (fun j => X (φ j)) := by
  obtain ⟨φ, h1, h2⟩ := sharp_all fun (i : S12.Address × Dat c) j =>
    P965.targetAt (X j) i.1 - (∑ k, i.2.2.1 k * RR c Q M X (i.2.1 : Set ℕ) k j + i.2.2.2)
  refine ⟨φ, h1, fun a ha y hy => ?_⟩
  obtain ⟨v, -, q, h3⟩ := seen_cb (run_sub H h1) hy a ha.1 (.of_forall fun _ => rfl)
  set A := I0 c (fun j => Q (φ j)) (fun j => M (φ j)) (fun j => X (φ j)) a
  have h4 := h2 (a, (Finset.range c.key.schema.chunks).filter (· ∈ A), v, q)
  have e : ∀ᶠ j in atTop, P965.targetAt (X (φ j)) a - y j = P965.targetAt (X (φ j)) a -
      (∑ k, v k * RR c Q M X (((Finset.range c.key.schema.chunks).filter (· ∈ A) : Finset ℕ) : Set ℕ) k (φ j) + q) := by
    filter_upwards [h3] with j hj
    rw [hj]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    exact rawOf_congr (fun l hl => by simp [hl]) k
  rcases h4 with ⟨q', h4⟩ | h4 | h4
  · exact .inl ⟨q', (e.and h4).mono fun j hj => hj.1.trans hj.2⟩
  · exact .inr (.inl (h4.congr' (e.mono fun j hj => hj.symm)))
  · exact .inr (.inr (h4.congr' (e.mono fun j hj => hj.symm)))

end CriticalFK.P2017
