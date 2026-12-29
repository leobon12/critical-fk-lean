import CriticalFK.P2207One

/-! P2207, part 3: **small loops near the tip of a negative jump.** Shortly before a negative jump there is a positive jump on the same side whose disk has infinitely many points in common with the
piece (`P2193.exists_dip`, `exists_inside` give one height; all slightly larger heights end in the same window). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2207
open S05 (PinchDisk)
open S07 S09 P2012
open P2024 (shut)

variable {p : CutSample} {a : S07.Side} {t s : ℝ≥0} {n : ℕ} {d x : PinchDisk S05.D}

/-- Infinitely many common points with an earlier loop. -/
theorem many (S : Sound p) (A : At p a t n d x) (hn : jp p a t < 0) (hs : s < t) :
    ∃ g : ℝ≥0, s < g ∧ g < t ∧ IsJump (branchPath (cutReadout 2 p)) (g, a) ∧ 0 < jp p a g ∧ (closure (pc p a g) ∩ closure (pc p a t)).Infinite := by
  have F := S.fair
  have hv := F.lab.1
  have hj := A.jump
  obtain ⟨b1, b2, b3⟩ := P228.aperture_bounds hv hj
  have hJ : P489.IsJ (cutReadout 2 p) d a := by
    obtain ⟨b, h⟩ := P2192.isJ_of S.good A.off
    obtain rfl : b = a := P2192.side_inj (h.side.trans A.side.symm)
    exact h
  obtain rfl : d.time = t := A.time
  obtain ⟨y, m, Q, R, hy, hm, hml, D⟩ := P2193.exists_dip F hj hn hs
  have hy1 : 1 ≤ y := ((P472.before_one s).trans (P183.before_le_after _ a s)).trans hy
  obtain ⟨h, hh, g, g1, g2⟩ := P2193.exists_inside F A.off A.side hj hy1 hm hml rfl hJ.per D
  have q1 := D.Q_mem h hh
  have hg : IsJump (branchPath (cutReadout 2 p)) (g, a) := P143.jump_of_lt (g1.trans g2)
  have hsg : s < g := by
    by_contra c
    have c1 : aft (cutReadout 2 p) a g ≤ aft (cutReadout 2 p) a s := by
      rcases (not_lt.1 c).eq_or_lt with c | c
      · rw [c]
      · exact (P183.after_lt_before _ a c).le.trans (P183.before_le_after _ a _)
    linarith [q1.1]
  have hgT : g < d.time := by
    by_contra c
    have c1 : bef (cutReadout 2 p) a d.time ≤ bef (cutReadout 2 p) a g := by
      rcases (not_lt.1 c).eq_or_lt with c | c
      · rw [c]
      · exact (P183.before_le_after _ a _).trans (P183.after_lt_before _ a c).le
    linarith [q1.2]
  have hAB : aft (cutReadout 2 p) a g < bef (cutReadout 2 p) a d.time := P183.after_lt_before _ a hgT
  obtain ⟨c, hc1, -, hc2⟩ := P2193.slope hv hg
  have eQ := hc2 (Q h) ⟨g1.le, g2.le⟩
  have hc0 : 0 < c := by
    have e1 := D.Q_up h hh (aft (cutReadout 2 p) a g) ⟨g2, hAB.le⟩
    rw [hc2 _ ⟨(g1.trans g2).le, le_rfl⟩] at e1
    rw [D.Q_ht h hh] at eQ
    by_contra k
    nlinarith [not_lt.1 k]
  refine ⟨g, hsg, hgT, hg, hc1.1 hc0, ?_⟩
  obtain ⟨n', d', x', B⟩ := At.of_jump S hg
  -- slightly larger heights end in the same window
  have hsb : Icc (aft (cutReadout 2 p) a g) (bef (cutReadout 2 p) a d.time) ⊆ Icc 0 (en (cutReadout 2 p) a) := fun w hw => ⟨by linarith [q1.1, hw.1], by linarith [hw.2]⟩
  obtain ⟨w, hw, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hAB.le) ((ht_cont F.lab a).mono hsb)
  have hw1 : h < ht (cutReadout 2 p) a w := D.Q_up h hh w ⟨by linarith [hw.1], hw.2⟩
  set M := min (ht (cutReadout 2 p) a w) (sideLeft (branchPath (cutReadout 2 p)) a d.time) with hM
  have hhM : h < M := lt_min hw1 hh.2
  have hIn : ∀ h' ∈ Ioo h M, h' ∈ Ioo m (sideLeft (branchPath (cutReadout 2 p)) a d.time) := fun h' k =>
    ⟨hh.1.trans k.1, k.2.trans_le (min_le_right _ _)⟩
  have hwin : ∀ h' ∈ Ioo h M, bef (cutReadout 2 p) a g < Q h' ∧ Q h' < aft (cutReadout 2 p) a g := fun h' k => by
    have hh' := hIn h' k
    have q2 := D.Q_mem h' hh'
    constructor
    · refine g1.trans ?_
      by_contra c
      rcases (not_lt.1 c).eq_or_lt with c | c
      · have := D.Q_ht h' hh'; rw [c, D.Q_ht h hh] at this; linarith [k.1]
      · have := D.Q_up h' hh' (Q h) ⟨c, q1.2.le⟩; rw [D.Q_ht h hh] at this; linarith [k.1]
    · by_contra c
      have c1 : ht (cutReadout 2 p) a w ≤ ht (cutReadout 2 p) a (Q h') := hmin ⟨not_lt.1 c, q2.2.le⟩
      rw [D.Q_ht h' hh'] at c1
      linarith [k.2, min_le_left (ht (cutReadout 2 p) a w) (sideLeft (branchPath (cutReadout 2 p)) a d.time)]
  -- the common points
  have hlow : P228.low (branchPath (cutReadout 2 p)) a d.time = sidePath (branchPath (cutReadout 2 p)) a d.time :=
    min_eq_right (by have : sidePath (branchPath (cutReadout 2 p)) a d.time - sideLeft (branchPath (cutReadout 2 p)) a d.time < 0 := hn
                     linarith)
  have hpt : ∀ h' ∈ Ioo h M, d.image (h' - sidePath (branchPath (cutReadout 2 p)) a d.time) ∈ closure (pc p a g) ∩ closure (pc p a d.time) := fun h' k => by
    have hh' := hIn h' k
    have r2 := D.R_mem h' hh'
    have e1 := P2193.window_point F A.off A.side r2.1 r2.2
    rw [D.R_ht h' hh', hlow] at e1
    refine ⟨?_, by rw [A.shut_eq]; exact F.rim n d A.off _⟩
    rw [← e1, ← (D.lk (by linarith) b3.le hh').pt F.lab, B.shut_eq,
      P2193.window_point F B.off B.side (by rw [B.time]; exact (hwin h' k).1) (by rw [B.time]; exact (hwin h' k).2)]
    exact F.rim n' d' B.off _
  have hP : d.perimeter = sideLeft (branchPath (cutReadout 2 p)) a d.time - sidePath (branchPath (cutReadout 2 p)) a d.time := by
    rw [hJ.per, abs_of_neg hn]; show -(_ - _) = _; ring
  have hinj : InjOn (fun h' => d.image (h' - sidePath (branchPath (cutReadout 2 p)) a d.time)) (Ioo h M) := fun u hu v hv' e => by
    have c1 := hIn u hu
    have c2 := hIn v hv'
    have := (F.jordan n d A.off).1.2.2.2 ⟨by linarith [c1.1], by rw [hP]; linarith [c1.2]⟩ ⟨by linarith [c2.1], by rw [hP]; linarith [c2.2]⟩ e
    linarith
  exact ((Ioo_infinite hhM).image hinj).mono (by rintro _ ⟨h', k, rfl⟩; exact hpt h' k)

/-- **Small loops near the tip.** -/
theorem mark (S : Sound p) (hj : IsJump (branchPath (cutReadout 2 p)) (t, a)) (hn : jp p a t < 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ≥0, 0 < g ∧ g < t ∧ 0 < jp p a g ∧ closure (pc p a g) ⊆ Metric.ball (tr p t) ε ∧ (closure (pc p a g) ∩ closure (pc p a t)).Infinite := by
  obtain ⟨n, d, x, A⟩ := At.of_jump S hj
  have hl := hj.2.1
  -- the trunk is near
  have h1 : ∀ᶠ g in 𝓝[<] t, dist (tr p g) (tr p t) < ε / 4 := by
    have hc : ContinuousAt (tr p) t := (trunk_cont S).continuousAt ((isOpen_Iio.preimage ENNReal.continuous_coe).mem_nhds hl)
    exact nhdsWithin_le_nhds (hc.eventually (Metric.ball_mem_nhds _ (by positivity)))
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hj.1⟩
  -- the pieces are small
  set F : Set ℕ := {n | ∃ c, (cutReadout 2 p).exploration.offspring n = some c ∧
    ∃ z ∈ c.chart '' Metric.ball 0 1, ∃ v ∈ c.chart '' Metric.ball 0 1, ε / 4 < dist z v} with hF
  have hFf : F.Finite := S.small _ (by positivity)
  let T : Set ℝ≥0 := {g | g < t ∧ ∃ b, ∃ n ∈ F, ∃ d x, At p b g n d x}
  have hT : T.Finite := by
    refine (hFf.image fun n => (((cutReadout 2 p).exploration.offspring n).map fun d => d.time).getD 0).subset ?_
    rintro g ⟨-, b, n, hn, d, x, B⟩
    exact ⟨n, hn, by dsimp only; rw [B.off]; exact B.time⟩
  have h2 : ∀ᶠ g in 𝓝[<] t, ∀ g' ∈ T, g' < g := by
    refine (hT.eventually_all).2 fun g' hg' => ?_
    filter_upwards [Ioo_mem_nhdsLT hg'.1] with g hg using hg.1
  obtain ⟨s₀, h3, h4⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (a := t) hj.1).1 (h1.and h2)
  obtain ⟨s, s1, s2⟩ := exists_between (show s₀ < t from h3)
  obtain ⟨g, g1, g2, g3, g4, g5⟩ := many S A hn s2
  obtain ⟨m, e, y, B⟩ := At.of_jump S g3
  obtain ⟨k1, k2⟩ := h4 ⟨s1.trans g1, g2⟩
  refine ⟨g, g3.1, g2, g4, fun z hz => ?_, g5⟩
  have hm : m ∉ F := fun h => lt_irrefl _ (k2 g ⟨g2, a, m, h, e, y, B⟩)
  obtain ⟨w', w1, w2⟩ := Metric.mem_closure_iff.1 hz (ε / 8) (by positivity)
  obtain ⟨v', v1, v2⟩ := Metric.mem_closure_iff.1 (B.touch S) (ε / 8) (by positivity)
  have h5 : dist w' v' ≤ ε / 4 := by
    by_contra k
    rw [B.set] at w1 v1
    exact hm ⟨e, B.off, w', w1, v', v1, not_le.1 k⟩
  rw [Metric.mem_ball]
  have k3 : dist (tr p g) (tr p t) < ε / 4 := k1
  rw [dist_comm] at v2
  linarith [dist_triangle z w' (tr p t), dist_triangle w' v' (tr p t), dist_triangle v' (tr p g) (tr p t)]

end CriticalFK.P2207
