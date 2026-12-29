import CriticalFK.P1885Good
import CriticalFK.P1338Inner

/-! P1939 (`P1885.Gap8`): **a slice of a designated ring is long**, outside and inside (`ring_long`), whether or not a consumer sees it. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1939
open I01 S08 P799 P965 P1153 P1374 P1645 P1647 P872 P1648 P1338 P1680 P1885
open P1884 (Smp Op)
open P1801 (Work prts IsEnd)
open P866 (rim)
open P873 (child)
open P865 (firstAt firstAt_eq isRing Under Occurs)
open P1514 (lastAt lastAt_eq Named birthStep cuts)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {c : FiniteChartCode} {n b : S12.Address} {i u : ℕ} {r : MosaicRequest}

/-- **A slice of a ring is long**, outside and inside. -/
theorem ring_long {h : ℕ} (G : Good p ω h m) (hi : (mosaicRequests h)[i]? = some r) (hr : isRing r = true) (N : ℕ) :
    ∀ᶠ j in atTop, ∀ z e s runs, jumpAt (p.finite j ω) (p.scale j) h m r.address i z e → e.step = .face s runs →
      ⌊(runs.length : ℝ) * (cuts m r).1⌋₊ + N ≤ ⌊(runs.length : ℝ) * (cuts m r).2⌋₊ ∧
      innerBefore (facePanel (p.finite j ω).2.1 z e) ⌊(runs.length : ℝ) * (cuts m r).1⌋₊ + N ≤ innerBefore (facePanel (p.finite j ω).2.1 z e) ⌊(runs.length : ℝ) * (cuts m r).2⌋₊ := by
  have g := G.ring.ready
  have hl := G.ring.legal
  obtain ⟨n, ε, ha, hn, hd⟩ : ∃ n ε, P1311.asks r = some (n, ε, true) ∧ r.address = n ∧
      ∀ (x : PalmSample) P k e, mosaicJump x n P ε true (m.2[i]?.getD 0) = some (k, e) → designatedStep x P (mosaicRequests h) m n i = some k := by
    cases r <;> simp only [isRing, Bool.false_eq_true] at hr
    all_goals
      refine ⟨_, _, rfl, rfl, fun x P k e hk => ?_⟩
      obtain ⟨k', q1, q2⟩ := Option.bind_eq_some_iff.1 hk
      obtain ⟨e2, q2, q3⟩ := Option.bind_eq_some_iff.1 q2
      cases q3
      simp [designatedStep, hi, q1]
  subst hn
  have hsome := (hl.at hi).mono fun j hj => P1311.jump_piece ha hj
  have hε : 0 < ε := P1311.Positive.asks hl.positive (List.mem_of_getElem? hi) ha
  obtain ⟨η, hη, hp⟩ := P1513.jump_persist g hε hsome.frequently
  have hcall : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) r.address = some c := hp.mono fun j ⟨i, e, _, hz, _⟩ => P1311.state_caller hz
  obtain ⟨A, v, hv, hf⟩ := P1374.follow g.base r.address hcall
  have hθ : max (cuts m r).1 0 < (cuts m r).2 := by
    obtain ⟨j, hj⟩ := (hl.at hi).exists
    obtain ⟨_, _, _, _, -, -, -, h1, -⟩ := P1648.face_read hi hr hj
    refine max_lt (floor_time h1) (not_le.1 fun h2 => ?_)
    exact absurd ((Nat.zero_le _).trans_lt h1) (by rw [Nat.floor_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h2)]; exact lt_irrefl _)
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = (cuts m r).2 - max (cuts m r).1 0 := ⟨_, rfl⟩
  have hΔ0 : 0 < Δ := by rw [hΔ]; linarith
  have hP := g.base.scale
  have big := hP.eventually_ge_atTop (((N : ℝ) + 1) / (η * Δ / 2))
  filter_upwards [hp, hf, (G.ring.slice (η * Δ / 2) (by positivity)).2 A, hl.at hi, big, hP.eventually_gt_atTop 0] with j ⟨k, e', h1, h2, h3⟩ h4 h5 h6 h7 hP0 z e s runs h8 h9
  obtain ⟨z0, e0, s0, runs0, k1, -, k3, k4, k5, -⟩ := P1648.face_read hi hr h6
  cases h8.1.symm.trans k1.1; cases h8.2.symm.trans k1.2; cases h9.symm.trans k3
  have hk : requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m r.address (.beforeJump i) = k := by simp [requestStep, hd _ _ _ _ h1]
  have he : e' = e := by
    obtain ⟨k', q1, q2⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨e2, q2, q3⟩ := Option.bind_eq_some_iff.1 q2
    cases q3
    have := h8.2
    rw [hk] at this
    exact Option.some.inj (q2.symm.trans this)
  subst he
  obtain ⟨s1, runs1, q1, q2⟩ := h3 rfl
  cases q1.symm.trans h9
  have hmem : e' ∈ requestTrace (p.finite j ω) A := by
    have := List.mem_of_getElem? h8.2
    rwa [P1374.trace_same h4] at this
  have h10 := h5 e' hmem s runs h9 _ _ k4.le k5
  have hface := ((P1645.step_lengths h8.1 h8.2).2 s runs h9).2.2
  rw [P1681.inner_face h9 hface (k4.le.trans k5), P1681.inner_face h9 hface k5]
  obtain ⟨lo, hlo⟩ : ∃ lo, lo = ⌊(runs.length : ℝ) * (cuts m r).1⌋₊ := ⟨_, rfl⟩
  obtain ⟨hi', hhi⟩ : ∃ q, q = ⌊(runs.length : ℝ) * (cuts m r).2⌋₊ := ⟨_, rfl⟩
  have k4 : lo < hi' := by rw [hlo, hhi]; exact k4
  rw [← hlo, ← hhi] at h10 ⊢
  have b1 : (lo : ℝ) ≤ (runs.length : ℝ) * max (cuts m r).1 0 := by
    rw [hlo]
    exact (Nat.cast_le.2 (Nat.floor_mono (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)))).trans
      (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)))
  have b2 : (runs.length : ℝ) * (cuts m r).2 < hi' + 1 := hhi ▸ Nat.lt_floor_add_one _
  have b3 : (hi' : ℝ) - lo ≥ η * p.scale j * Δ - 1 := by
    have : η * p.scale j * Δ ≤ runs.length * Δ := mul_le_mul_of_nonneg_right q2 hΔ0.le
    rw [hΔ] at this ⊢
    nlinarith
  have b4 : (N : ℝ) + 1 ≤ η * Δ / 2 * p.scale j := by
    rw [div_le_iff₀ (by positivity)] at h7; linarith
  have b5 := (abs_lt.1 h10).1
  have b6 : (runs.take hi').sum = (runs.take lo).sum + ((runs.drop lo).take (hi' - lo)).sum := by
    rw [← List.sum_append, ← List.take_add, Nat.add_sub_cancel' k4.le]
  constructor
  · have : (lo : ℝ) + N ≤ hi' := by nlinarith
    exact_mod_cast this
  · rw [b6]
    have : (N : ℝ) ≤ (((runs.drop lo).take (hi' - lo)).sum : ℕ) := by nlinarith
    have : N ≤ ((runs.drop lo).take (hi' - lo)).sum := by exact_mod_cast this
    omega

end CriticalFK.P1939
#print axioms CriticalFK.P1939.ring_long
