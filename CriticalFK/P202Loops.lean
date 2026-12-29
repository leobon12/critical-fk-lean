import CriticalFK.P202Atoms
import CriticalFK.P202Separate
import CriticalFK.P202SideSmall
import CriticalFK.P200Removal

/-! P202: the loop clause of U6.1c and the assembly of U6.1c. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal

namespace CriticalFK.P202
open S10

/-- A small carpet contains no disk. -/
theorem not_small {V : Window} {A : Set ℂ} (hV : (points V).Nonempty) (hA : points V ⊆ A) : ¬ SmallCarpet V A := by
  intro h
  obtain ⟨z, hz⟩ := hV
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 V.isOpen z hz
  have hK : closedBall z (r / 2) ⊆ points V := (closedBall_subset_ball (half_lt_self hr)).trans hb
  obtain ⟨C, d, hC, hd, N, hN⟩ := h _ (isCompact_closedBall z (r / 2)) hK
  have h0 : 0 < volume (closedBall z (r / 2)) := measure_closedBall_pos _ _ (half_pos hr)
  have h1 : ∀ n ≥ N, volume (closedBall z (r / 2)) ≤ ENNReal.ofReal (C * Real.rpow 2 (-(n : ℝ) * d)) := fun n hn =>
    (measure_mono (show closedBall z (r / 2) ⊆ {z' : ℂ | ∃ w ∈ A ∩ closedBall z (r / 2), dist z' w < (2 : ℝ) ^ (-(n : ℤ))}
      from fun w hw => ⟨w, ⟨hA (hK hw), hw⟩, by rw [dist_self]; positivity⟩)).trans (hN n hn)
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (C * Real.rpow 2 (-(n : ℝ) * d))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have h2 : (fun n : ℕ => C * Real.rpow 2 (-(n : ℝ) * d)) = fun n : ℕ => C * ((2 : ℝ) ^ (-d)) ^ n := funext fun n => by
      show C * (2 : ℝ) ^ (-(n : ℝ) * d) = _
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      congr 2; ring
    rw [h2]
    have h3 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ) ^ (-d)) (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))).const_mul C
    rwa [mul_zero] at h3
  exact h0.not_ge (ge_of_tendsto ht (eventually_atTop.2 ⟨N, h1⟩))

/-- A loop on the side carpet of a neighbour with a small carpet is small. -/
theorem small_of_neighbour {x : PalmSample} {t : Side} (hX : x.2.Valid) {A : Set Sph} (hA : IsClosed A)
    (hAs : A ⊆ x.2.side t) (hAc : A ⊆ sideCarpet x.1.2 x.2 t)
    (hc : pt '' (sideLayer x t).trace = sideCarpet x.1.2 x.2 t \ {pole})
    (hs : SmallCarpet (sideWindow x.2 t) (sideLayer x t).trace) : SmallCarpet ⊤ (pt ⁻¹' A) := by
  intro K hK _
  have hKA : IsCompact (K ∩ pt ⁻¹' A) := hK.inter_right (hA.preimage OnePoint.continuous_coe)
  have hsub : K ∩ pt ⁻¹' A ⊆ points (sideWindow x.2 t) := by
    rw [P209.points_sideWindow hX t]
    exact fun z hz => hAs hz.2
  have htr : pt ⁻¹' A ⊆ (sideLayer x t).trace := fun z hz => by
    have h1 : pt z ∈ pt '' (sideLayer x t).trace := hc ▸ ⟨hAc hz, OnePoint.coe_ne_infty z⟩
    obtain ⟨w, hw, he⟩ := h1
    exact OnePoint.coe_injective he ▸ hw
  obtain ⟨C, d, hC, hd, N, hN⟩ := hs _ hKA hsub
  refine ⟨C, d, hC, hd, N, fun n hn => (measure_mono ?_).trans (hN n hn)⟩
  rintro z ⟨w, ⟨hwA, hwK⟩, hz⟩
  exact ⟨w, ⟨htr hwA, hwK, hwA⟩, hz⟩

/-- What is needed from one sample. -/
structure Fine (p : Bool) (y : WallSample) : Prop where
  valid : ValidSystem p y.2
  carpet : ∀ W, Occurs y.2 W → ∀ s, pt '' (sideLayer (y, W) s).trace = sideCarpet y.2 W s \ {pole}
  small : ∀ W, Occurs y.2 W → pole ∉ W.loop.trace → ∀ s, SmallCarpet (sideWindow W s) (sideLayer (y, W) s).trace
  second : ∀ W, Occurs y.2 W → ∃ V, Occurs y.2 V ∧ V.loop ≠ W.loop

theorem ae_fine (h1 : U6_1a) (hb : U6_1b) (p : Bool) : ∀ᵐ y ∂preliminaryLaw p, Fine p y := by
  have hc := (P208.ae_wallCampbell_iff _ _).1 (hb p).1.2.2.2.2.2.2.2.2.1
  have hl := (P208.ae_wallCampbell_iff _ _).1 (ae_side_small h1 hb p .left)
  have hr := (P208.ae_wallCampbell_iff _ _).1 (ae_side_small h1 hb p .right)
  have h2 := (P208.ae_wallCampbell_iff _ _).1 (ae_second hb p)
  filter_upwards [(hb p).1.2.2.1, hc, hl, hr, h2] with y a b c d e
  exact ⟨a.1, b, fun W hW hp s => by cases s; exacts [c W hW hp, d W hW hp], fun W hW => (e W hW).2⟩

/-- Every loop of such a sample is small. -/
theorem Fine.loop {p : Bool} {y : WallSample} (h : Fine p y) {W : Wall} (hW : Occurs y.2 W) :
    SmallCarpet ⊤ (pt ⁻¹' W.loop.trace) := by
  have hWv := valid_of h.valid hW
  -- another loop, on a side which avoids infinity
  have key : ∃ s, pole ∉ W.side s ∧ ∃ V, Occurs y.2 V ∧ V.loop.trace ⊆ W.side s := by
    by_cases hp : pole ∈ W.loop.trace
    · obtain ⟨V, hV, hne⟩ := h.second W hW
      obtain ⟨s, hs⟩ := exists_side hWv (trace_connected (valid_of h.valid hV)).isPreconnected (disj_of h.valid hV hW hne)
      exact ⟨s, fun hps => (side_disj hWv s).le_bot ⟨hps, hp⟩, V, hV, hs⟩
    · obtain ⟨s, hs⟩ : ∃ s, pole ∉ W.side s := by
        by_contra hn
        push Not at hn
        exact (P209.wall_sides hWv).disj.le_bot ⟨hn .left, hn .right⟩
      refine ⟨s, hs, ?_⟩
      by_contra hn
      push Not at hn
      refine not_small (sideWindow_nonempty hWv s) (fun z hz => ?_) (h.small W hW hp s)
      rw [P209.points_sideWindow hWv s] at hz
      have h1 : pt z ∈ sideCarpet y.2 W s \ {pole} := by
        refine ⟨⟨subset_closure hz, fun hc => ?_⟩, OnePoint.coe_ne_infty z⟩
        simp only [mem_iUnion, exists_prop] at hc
        obtain ⟨V, hV, -⟩ := hc
        exact hn V hV.1 hV.2.1
      rw [← h.carpet W hW s] at h1
      obtain ⟨w, hw, he⟩ := h1
      exact OnePoint.coe_injective he ▸ hw
  obtain ⟨s, hps, V, hV, hVs⟩ := key
  obtain ⟨X, t, hX, hXs, hd⟩ := exists_neighbour h.valid hW hV hVs
  exact small_of_neighbour (x := (y, X)) (valid_of h.valid hX) (P209.isClosed_trace _) hd.2.1
    (trace_sub_sideCarpet h.valid hd) (h.carpet X hX t) (h.small X hX (fun hp => hps (hXs hp)) t)

/-- **U6.1c, the loop clause.** -/
theorem U6_1c_loops_of (h1 : CriticalFK.S10.U6_1a) (h2 : CriticalFK.S10.U6_1b) : CriticalFK.S10.U6_1c_loops := fun p =>
  (ae_wall_regular h2 p).and <| (P208.ae_wallCampbell_iff _ fun x => SmallCarpet ⊤ (pt ⁻¹' x.2.loop.trace)).2 <|
    (ae_fine h1 h2 p).mono fun _ hy _ hW => hy.loop hW

/-- **U6.1c.** -/
theorem U6_1c_of (h1 : CriticalFK.S10.U6_1a) (h2 : CriticalFK.S10.U6_1b) : CriticalFK.S10.U6_1c :=
  ⟨U6_1c_disk_of h1, U6_1c_loops_of h1 h2, P200.U6_1c_removal_of⟩

end CriticalFK.P202
