import CriticalFK.P02InternalLocal
import CriticalFK.P366Lower
import CriticalFK.S18StatementsRepairs
import Mathlib.Topology.MetricSpace.Thickening

/-! P521: near a compact set every short pair of points is a safe local test. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P521

variable {O : Window} {d : P02.Distance O}

/-- Reference balls around points of a compact set are uniformly small. -/
theorem uniform_topology (hd : P02.IsLocalLengthMetric d) {K : Set O} (hK : IsCompact K) {a : ℝ}
    (ha : 0 < a) : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ y ∈ K, ∀ q, d (y, q) < δ → dist y q < a := by
  refine hK.induction_on (p := fun S => ∃ δ : ℝ≥0, 0 < δ ∧ ∀ y ∈ S, ∀ q, d (y, q) < δ → dist y q < a)
    ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
  · rintro S T hST ⟨δ, h, h'⟩
    exact ⟨δ, h, fun y hy => h' y (hST hy)⟩
  · rintro S T ⟨δ, h, h'⟩ ⟨η, k, k'⟩
    refine ⟨min δ η, lt_min h k, ?_⟩
    rintro y (hy | hy) q hq
    · exact h' y hy q (hq.trans_le (by exact_mod_cast min_le_left _ _))
    · exact k' y hy q (hq.trans_le (by exact_mod_cast min_le_right _ _))
  · intro y _
    obtain ⟨ε, hε, hsub⟩ := (hd.topology _).1 (Metric.isOpen_ball (x := y) (ε := a / 2)) y
      (Metric.mem_ball_self (half_pos ha))
    obtain ⟨δ, hδ, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (ENNReal.half_pos hε.ne')
    have hδ' : 0 < δ := by exact_mod_cast hδ
    have hc : Continuous fun z : O => d (y, z) := d.continuous.comp (by fun_prop)
    have h0 : d (y, y) < δ := by rw [hd.metric.1]; exact hδ
    have hN : {z : O | d (y, z) < δ} ∩ Metric.ball y (a / 2) ∈ 𝓝 y :=
      inter_mem ((isOpen_lt hc continuous_const).mem_nhds h0) (Metric.ball_mem_nhds _ (half_pos ha))
    refine ⟨_, mem_nhdsWithin_of_mem_nhds hN, δ, hδ', ?_⟩
    rintro z ⟨hz, hz'⟩ q hq
    have h1 : d (y, q) < ε := calc
      d (y, q) ≤ d (y, z) + d (z, q) := hd.metric.2.2.2 y z q
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add (hz.trans hδε) (hq.trans hδε)
      _ = ε := ENNReal.add_halves ε
    have h2 : dist q y < a / 2 := hsub h1
    have h3 : dist z y < a / 2 := hz'
    linarith [dist_triangle_right z q y]

/-- Points near each other on a compact set have small reference distance, uniformly. -/
theorem uniform_small (hd : P02.IsLocalLengthMetric d) {K : Set O} (hK : IsCompact K) {δ : ℝ≥0}
    (hδ : 0 < δ) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ y ∈ K, ∀ z, dist y z < ρ → d (y, z) < δ := by
  refine hK.induction_on (p := fun S => ∃ ρ : ℝ, 0 < ρ ∧ ∀ y ∈ S, ∀ z, dist y z < ρ → d (y, z) < δ)
    ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
  · rintro S T hST ⟨δ, h, h'⟩
    exact ⟨δ, h, fun y hy => h' y (hST hy)⟩
  · rintro S T ⟨δ, h, h'⟩ ⟨η, k, k'⟩
    refine ⟨min δ η, lt_min h k, ?_⟩
    rintro y (hy | hy) q hq
    · exact h' y hy q (hq.trans_le (min_le_left _ _))
    · exact k' y hy q (hq.trans_le (min_le_right _ _))
  · intro y _
    have h0 : d (y, y) < δ := by rw [hd.metric.1]; exact_mod_cast hδ
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1
      ((d.continuous.tendsto (y, y)).eventually (gt_mem_nhds h0))
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y (half_pos hr)), r / 2, half_pos hr, ?_⟩
    intro z hz q hq
    have hz' : dist z y < r / 2 := hz
    refine h ?_
    rw [Prod.dist_eq]
    exact max_lt (by linarith) (by
      change dist q y < r
      linarith [dist_triangle_left q y z])

/-- Short curves stay close, so the internal distance of a ball is the ambient one. -/
theorem internal_ball_eq (hd : P02.IsLocalLengthMetric d) {y z : O} {δ : ℝ≥0} {a : ℝ}
    (h : ∀ q, d (y, q) < δ → dist y q < a) (hz : d (y, z) < δ) :
    P02.internalDistance d (Metric.ball y a) y z = d (y, z) := by
  refine le_antisymm (le_of_forall_gt fun c hc => ?_) (P366.dist_le_internal d _ y z)
  have hl := hd.length y z
  have h2 : P02.internalDistance d univ y z < min c δ := hl ▸ lt_min hc hz
  unfold P02.internalDistance at h2
  simp only [iInf_lt_iff] at h2
  obtain ⟨p, h0, h1, -, hp⟩ := h2
  refine lt_of_le_of_lt ?_ (hp.trans_le (min_le_left _ _))
  refine iInf_le_of_le p (iInf_le_of_le h0 (iInf_le_of_le h1 (iInf_le_of_le (fun t => ?_) le_rfl)))
  rw [Metric.mem_ball, dist_comm]
  exact h _ (h0 ▸ (P02.distance_le_curveLength_from_start d hd p t).trans_lt
    (hp.trans_le (min_le_right _ _)))

/-- The improved bound on all safe tests gives cheap certificates between all close points near a
compact set, protected in small balls. -/
theorem local_certificate {Ω : Type*} {W : ℕ → Type*} {E : S17.PassageData Ω O W} {ω : Ω}
    (hd : P02.IsLocalLengthMetric d) {K : Set O} (hK : IsCompact K) {c : ℝ}
    (hF : ∀ v : S18.Witness O, v.Safe →
      ENNReal.ofReal v.A < v.length d → v.length d < ENNReal.ofReal v.A₁ →
      ENNReal.ofReal v.s₀ * v.length d < v.exit d v.p₀ →
      ENNReal.ofReal v.s₀ * v.length d < v.exit d v.p₁ →
      S17.F_U E ω v.U v.p₀ v.p₁ ≤ ENNReal.ofReal c * v.length d) {r : ℝ} (hr : 0 < r) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ y ∈ K, ∀ z ∈ K, y ≠ z → dist y z < ρ →
      d (y, z) < ∞ ∧ S17.F_U E ω (Metric.ball y r) y z ≤ ENNReal.ofReal c * d (y, z) := by
  have : LocallyCompactSpace O := O.isOpen.locallyCompactSpace
  obtain ⟨R, hR, hRc⟩ := hK.exists_isCompact_cthickening
  set e := min r (R / 2) with he
  have he0 : 0 < e := lt_min hr (half_pos hR)
  obtain ⟨δ, hδ, hδa⟩ := uniform_topology hd hK (show 0 < e / 4 by positivity)
  obtain ⟨ρ, hρ, hρd⟩ := uniform_small hd hK (show 0 < δ / 3 by positivity)
  refine ⟨min ρ (e / 4), lt_min hρ (by positivity), ?_⟩
  intro y hy z hz hyz hdist
  have hs : d (y, z) < (δ / 3 : ℝ≥0) := hρd y hy z (hdist.trans_le (min_le_left _ _))
  have hd3 : δ / 3 < δ := div_lt_self hδ (by norm_num)
  have hfin : d (y, z) < ∞ := hs.trans ENNReal.coe_lt_top
  have hyz' : dist y z < e / 4 := hdist.trans_le (min_le_right _ _)
  have hlen : P02.internalDistance d (Metric.ball y (2 * e)) y z = d (y, z) :=
    internal_ball_eq hd (fun q hq => (hδa y hy q hq).trans (by linarith))
      (hs.trans (by exact_mod_cast hd3))
  have hpos : 0 < (d (y, z)).toReal :=
    ENNReal.toReal_pos (fun h => hyz (hd.metric.2.1 y z h)) hfin.ne
  let l := (d (y, z)).toReal
  have hl : ENNReal.ofReal l = d (y, z) := ENNReal.ofReal_toReal hfin.ne
  let v : S18.Witness O := ⟨Metric.ball y e, Metric.ball y (2 * e), Metric.closedBall y (e / 2),
    y, z, 2 * l / 3, 4 * l / 3, 2⟩
  have hvl : v.length d = d (y, z) := hlen
  have hcl : closure (Metric.ball y e) ⊆ Metric.closedBall y e := Metric.closure_ball_subset_closedBall
  have hcomp : IsCompact (Metric.closedBall y e) :=
    hRc.of_isClosed_subset Metric.isClosed_closedBall
      ((Metric.closedBall_subset_closedBall (by linarith [min_le_right r (R / 2)])).trans
        (Metric.closedBall_subset_cthickening hy R))
  have hsafe : v.Safe := by
    refine ⟨Metric.isOpen_ball, Metric.isOpen_ball, hcomp.of_isClosed_subset isClosed_closure hcl,
      hcl.trans (Metric.closedBall_subset_ball (by linarith)),
      hcomp.of_isClosed_subset Metric.isClosed_closedBall
        (Metric.closedBall_subset_closedBall (by linarith)),
      Metric.closedBall_subset_ball (by linarith), Metric.mem_closedBall_self (by positivity), ?_, hyz,
      ?_, ?_, ?_, ?_⟩
    · change dist z y ≤ e / 2
      rw [dist_comm]; linarith
    · change 0 < 2 * l / 3; positivity
    · change 2 * l / 3 < 4 * l / 3; linarith
    · change 4 * l / 3 ≤ 2 * (2 * l / 3); linarith
    · change (1 : ℝ) < 2; norm_num
  have hexit : ∀ p ∈ K, dist y p < e / 4 → ENNReal.ofReal v.s₀ * v.length d < v.exit d p := by
    intro p hp hyp
    have h1 : (δ : ℝ≥0∞) ≤ v.exit d p := by
      refine le_iInf₂ fun q hq => ?_
      refine le_trans ?_ (P366.dist_le_internal d _ p q)
      by_contra hcon
      have h2 := hδa p hp q (not_le.1 hcon)
      exact hq.2 (by
        change dist q y ≤ e / 2
        rw [dist_comm]
        linarith [dist_triangle y p q])
    refine lt_of_lt_of_le ?_ h1
    rw [hvl]
    change ENNReal.ofReal 2 * d (y, z) < δ
    calc ENNReal.ofReal 2 * d (y, z) ≤ ((2 * (δ / 3) : ℝ≥0) : ℝ≥0∞) := by
          rw [ENNReal.coe_mul]
          gcongr
          simp
      _ < δ := by
          have : 2 * (δ / 3) < δ := by
            rw [← NNReal.coe_lt_coe]
            push_cast
            have : (0 : ℝ) < δ := hδ
            linarith
          exact_mod_cast this
  have h := hF v hsafe
    (by rw [hvl, ← hl]; exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 (by change 2 * l / 3 < l; linarith))
    (by rw [hvl, ← hl]; exact (ENNReal.ofReal_lt_ofReal_iff (by change 0 < 4 * l / 3; positivity)).2
          (by change l < 4 * l / 3; linarith))
    (hexit y hy (by simpa using (show 0 < e / 4 by positivity))) (hexit z hz hyz')
  rw [hvl] at h
  refine ⟨hfin, le_trans ?_ h⟩
  -- a larger set has more certificates
  change S17.F_U E ω (Metric.ball y r) y z ≤ S17.F_U E ω (Metric.ball y e) y z
  simp only [S17.F_U, ite_eq_right hyz]
  refine iInf_mono fun t => iInf_mono' fun ⟨K', h1, h2, h3⟩ =>
    ⟨⟨K', h1, h2.trans (Metric.ball_subset_ball (min_le_left _ _)), h3⟩, le_rfl⟩

end CriticalFK.P521
