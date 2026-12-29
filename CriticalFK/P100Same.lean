import CriticalFK.P100Match

/-! Corresponding disks have the same clock (up to the factor of the time), the same duration, and
the same observed cuts. -/
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P100
open CriticalFK.S05
open S04 (DiskAut autMap uncayley)

variable {γ : ℝ} {B : Set HField} {A : DiskAut} {c : ℝ≥0} {d d' : MarkedD} {g g' : Geometry}

theorem Rel.back (h : Subcritical γ) (hB : Nice γ B) (r : Rel γ B A c d d' g g') {n' : ℕ} {x' : PinchDisk S05.D}
    (hx' : rawCut γ d' g' n' = some x') : ∃ n x, rawCut γ d g n = some x ∧
      autMap A '' bornRegion d' g' (rationalPoint n') = bornRegion d g (rationalPoint n) ∧ Match γ c d d' g g' x x' := by
  obtain ⟨n, x, hx, e⟩ := r.onto hx'
  obtain ⟨m, y, hy, e2, M⟩ := r.partner h hB hx
  have e3 := aut_image_inj A (region_sub _ _ _) (region_sub _ _ _) (e2.trans e.symm)
  have e4 := raw_index hy hx' e3
  subst e4
  rw [hy] at hx'
  obtain rfl := Option.some.inj hx'
  exact ⟨n, x, hx, e, M⟩

/-- the partner index -/
def Rel.idx (h : Subcritical γ) (hB : Nice γ B) (r : Rel γ B A c d d' g g') (n : {n // (rawCut γ d g n).isSome}) : ℕ :=
  (r.partner h hB (Option.some_get n.2).symm).choose

theorem Rel.idx_spec (h : Subcritical γ) (hB : Nice γ B) (r : Rel γ B A c d d' g g') (n : {n // (rawCut γ d g n).isSome}) :
    ∃ x', rawCut γ d' g' (r.idx h hB n) = some x' ∧
      autMap A '' bornRegion d' g' (rationalPoint (r.idx h hB n)) = bornRegion d g (rationalPoint n) ∧
      Match γ c d d' g g' ((rawCut γ d g n).get n.2) x' := (r.partner h hB (Option.some_get n.2).symm).choose_spec

theorem Rel.idx_inj (h : Subcritical γ) (hB : Nice γ B) (r : Rel γ B A c d d' g g') : Function.Injective (r.idx h hB) := by
  intro n m e
  obtain ⟨x, h1, h2, -⟩ := r.idx_spec h hB n
  obtain ⟨y, h3, h4, -⟩ := r.idx_spec h hB m
  rw [e, h4] at h2
  exact Subtype.ext (raw_index (Option.some_get n.2).symm (Option.some_get m.2).symm h2.symm)

theorem Rel.idx_onto (h : Subcritical γ) (hB : Nice γ B) (r : Rel γ B A c d d' g g') {n' : ℕ} {x' : PinchDisk S05.D}
    (hx' : rawCut γ d' g' n' = some x') : ∃ n, r.idx h hB n = n' := by
  obtain ⟨n, x, hx, e, -⟩ := r.back h hB hx'
  have hs : (rawCut γ d g n).isSome := by rw [hx]; rfl
  refine ⟨⟨n, hs⟩, ?_⟩
  obtain ⟨y, h1, h2, -⟩ := r.idx_spec h hB ⟨n, hs⟩
  exact raw_index h1 hx' (aut_image_inj A (region_sub _ _ _) (region_sub _ _ _) (h2.trans e.symm))

/-- **Sums over the cuts agree.** -/
theorem Rel.sum (h : Subcritical γ) (hB : Nice γ B) (r : Rel γ B A c d d' g g') {G G' : PinchDisk S05.D → ℝ≥0∞}
    (hG : ∀ x x', Match γ c d d' g g' x x' → G x = G' x') :
    ∑' n, (rawCut γ d g n).elim 0 G = ∑' n, (rawCut γ d' g' n).elim 0 G' := by
  have hs : ∀ n : Function.support fun n => (rawCut γ d g n).elim 0 G, (rawCut γ d g n).isSome := fun n => by
    have := n.2
    rw [Function.mem_support] at this
    by_contra hn
    rw [Option.not_isSome_iff_eq_none.1 hn] at this
    exact this rfl
  symm
  refine tsum_eq_tsum_of_ne_zero_bij (fun n => r.idx h hB ⟨n.1, hs n⟩) ?_ ?_ ?_
  · intro n m e
    have := r.idx_inj h hB e
    exact Subtype.ext (congrArg (fun k => k.1) this)
  · intro n' hn'
    rw [Function.mem_support] at hn'
    rcases hx' : rawCut γ d' g' n' with _ | x'
    · rw [hx'] at hn'; exact absurd rfl hn'
    obtain ⟨n, e⟩ := r.idx_onto h hB hx'
    obtain ⟨y, h1, -, M⟩ := r.idx_spec h hB n
    refine ⟨⟨n.1, ?_⟩, e⟩
    rw [Function.mem_support]
    rw [e, hx'] at h1
    obtain rfl := Option.some.inj h1
    rw [hx'] at hn'
    rw [← Option.some_get n.2]
    show G _ ≠ 0
    rw [hG _ _ M]; exact hn'
  · intro n
    obtain ⟨y, h1, -, M⟩ := r.idx_spec h hB ⟨n.1, hs n⟩
    show (rawCut γ d' g' (r.idx h hB ⟨n.1, hs n⟩)).elim 0 G' = (rawCut γ d g n.1).elim 0 G
    rw [h1, ← Option.some_get (hs n)]
    exact (hG _ _ M).symm

/-- Counts of cuts agree. -/
theorem Rel.count (h : Subcritical γ) (hB : Nice γ B) (r : Rel γ B A c d d' g g') {P P' : PinchDisk S05.D → Prop}
    (hP : ∀ x x', Match γ c d d' g g' x x' → (P x ↔ P' x')) :
    {n | ∃ x, rawCut γ d g n = some x ∧ P x}.ncard = {n | ∃ x, rawCut γ d' g' n = some x ∧ P' x}.ncard := by
  have hs : ∀ n ∈ {n | ∃ x, rawCut γ d g n = some x ∧ P x}, (rawCut γ d g n).isSome := by
    rintro n ⟨x, hx, -⟩; rw [hx]; rfl
  refine Set.ncard_congr (fun n hn => r.idx h hB ⟨n, hs n hn⟩) ?_ ?_ ?_
  · intro n hn
    obtain ⟨x, hx, hp⟩ := hn
    obtain ⟨y, h1, -, M⟩ := r.idx_spec h hB ⟨n, hs n ⟨x, hx, hp⟩⟩
    refine ⟨y, h1, (hP _ _ M).1 ?_⟩
    have : (rawCut γ d g n).get (hs n ⟨x, hx, hp⟩) = x := by simp [hx]
    show P ((rawCut γ d g n).get _)
    rw [this]; exact hp
  · intro n m hn hm e
    exact congrArg Subtype.val (r.idx_inj h hB e)
  · rintro n' ⟨x', hx', hp⟩
    obtain ⟨n, e⟩ := r.idx_onto h hB hx'
    obtain ⟨y, h1, -, M⟩ := r.idx_spec h hB n
    rw [e, hx'] at h1
    obtain rfl := Option.some.inj h1
    exact ⟨n.1, ⟨_, (Option.some_get n.2).symm, (hP _ _ M).2 hp⟩, e⟩

theorem Rel.clock (h : Subcritical γ) (hB : Nice γ B) (r : Rel γ B A c d d' g g') (s : ℝ≥0) :
    quantumClock γ d g (c * s) = quantumClock γ d' g' s := by
  unfold quantumClock recoveredClock
  congr 1
  funext n
  congr 1
  unfold positiveCount
  congr 1
  refine r.count h hB fun x x' M => ?_
  unfold InWindow
  rw [M.positive, M.perimeter, M.time]
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  simp only [mem_Ioc]
  exact and_congr (by rw [mul_pos_iff_of_pos_left r.scl.pos]) (mul_le_mul_iff_right₀ r.scl.pos)

theorem Rel.duration (h : Subcritical γ) (hB : Nice γ B) (r : Rel γ B A c d d' g g') :
    S05.duration γ d g = S05.duration γ d' g' := by
  unfold S05.duration
  refine le_antisymm (iSup_le fun s => ?_) (iSup_le fun s => ?_)
  · refine le_iSup_of_le (c⁻¹ * s) (le_of_eq ?_)
    rw [← r.clock h hB, mul_inv_cancel_left₀ r.scl.pos.ne']
  · exact le_iSup_of_le (c * s) (le_of_eq (by rw [r.clock h hB]))

theorem Rel.complete (h : Subcritical γ) (hB : Nice γ B) (r : Rel γ B A c d d' g g') (t : ℝ≥0) :
    completeAt γ d g t = c * completeAt γ d' g' t := by
  have hc := r.scl.pos
  unfold completeAt
  rcases ({s | (t : ℝ) < quantumClock γ d' g' s} : Set ℝ≥0).eq_empty_or_nonempty with h0 | h0
  · have h1 : {s | (t : ℝ) < quantumClock γ d g s} = (∅ : Set ℝ≥0) := by
      refine eq_empty_of_forall_notMem fun s hs => ?_
      have : c⁻¹ * s ∈ {s | (t : ℝ) < quantumClock γ d' g' s} := by
        show (t : ℝ) < quantumClock γ d' g' _
        rw [← r.clock h hB, mul_inv_cancel_left₀ hc.ne']; exact hs
      rw [h0] at this; exact this
    rw [h0, h1, NNReal.sInf_empty, mul_zero]
  · have h1 : ({s | (t : ℝ) < quantumClock γ d g s} : Set ℝ≥0).Nonempty := by
      obtain ⟨s, hs⟩ := h0
      exact ⟨c * s, by show (t : ℝ) < quantumClock γ d g _; rw [r.clock h hB]; exact hs⟩
    refine le_antisymm ?_ (le_csInf h1 fun s hs => ?_)
    · rw [← inv_mul_le_iff₀ hc]
      refine le_csInf h0 fun s hs => ?_
      rw [inv_mul_le_iff₀ hc]
      refine csInf_le (OrderBot.bddBelow _) ?_
      show (t : ℝ) < quantumClock γ d g _
      rw [r.clock h hB]; exact hs
    · rw [mul_comm, ← le_div_iff₀ hc, div_eq_inv_mul]
      refine csInf_le (OrderBot.bddBelow _) ?_
      show (t : ℝ) < quantumClock γ d' g' _
      rw [← r.clock h hB, mul_inv_cancel_left₀ hc.ne']; exact hs

open scoped Classical in
theorem observed_int (γ : ℝ) (d : MarkedD) (g : Geometry) (t : ℝ≥0) {f : CutAtom → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a, f a ∂observedCuts (pinchRun γ d g) t = ∑' n, (rawCut γ d g n).elim 0 fun x =>
      if (pinchChild γ d g x).time ≤ t then f (cutAtom (pinchChild γ d g x)) else 0 := by
  unfold observedCuts
  rw [lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  show ∫⁻ a, f a ∂((rawCut γ d g n).map (pinchChild γ d g)).elim 0 _ = _
  rcases rawCut γ d g n with _ | x
  · simp
  · simp only [Option.map_some, Option.elim_some]
    split_ifs with h1 h2 h2
    · rw [lintegral_dirac' _ hf]
    · simp

/-- **The observed cuts agree.** -/
theorem Rel.cuts (h : Subcritical γ) (hB : Nice γ B) (r : Rel γ B A c d d' g g') (t : ℝ≥0) :
    SameCutObservations γ (observedCuts (pinchRun γ d g) t) (observedCuts (pinchRun γ d' g') t) := by
  intro f hf hi
  rw [observed_int γ d g t hf, observed_int γ d' g' t hf]
  refine r.sum h hB fun x x' M => ?_
  have e1 : (pinchChild γ d g x).time = (pinchChild γ d' g' x').time := by
    show (quantumClock γ d g x.time).toNNReal = (quantumClock γ d' g' x'.time).toNNReal
    rw [M.time, r.clock h hB]
  have e2 : f (cutAtom (pinchChild γ d g x)) = f (cutAtom (pinchChild γ d' g' x')) := by
    have h1 := M.root (fun y => f ((pinchChild γ d g x).time, x.side, x.positive, x.perimeter, y)) (hi _ _ _ _)
    show f ((pinchChild γ d g x).time, x.side, x.positive, x.perimeter, (x.disk.1, incomingPrime d g x)) =
      f ((pinchChild γ d' g' x').time, x'.side, x'.positive, x'.perimeter, (x'.disk.1, incomingPrime d' g' x'))
    rw [h1, e1, M.side, M.positive, M.perimeter]
  rw [e1, e2]

theorem Rel.survives (h : Subcritical γ) (hB : Nice γ B) (r : Rel γ B A c d d' g g') (t : ℝ≥0) :
    Survives (pinchRun γ d g) t ↔ Survives (pinchRun γ d' g') t := by
  show (t : ℝ≥0∞) < S05.duration γ d g ↔ (t : ℝ≥0∞) < S05.duration γ d' g'
  rw [r.duration h hB]

end CriticalFK.P100
#print axioms CriticalFK.P100.Rel.cuts
#print axioms CriticalFK.P100.Rel.complete
