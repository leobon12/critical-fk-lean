import CriticalFK.P112Parent
import CriticalFK.S44StatementsContacts

/-! Q17: a finite initial trace leaves a neighbourhood of its target untouched. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P471

private theorem radial_dist {y : ℂ} (hy : ‖y‖ = 1) {r : ℝ} (hr : r < 1) :
    dist ((r : ℂ) * y) y = 1 - r := by
  rw [dist_eq_norm, show (r : ℂ) * y - y = ((r - 1 : ℝ) : ℂ) * y by
    push_cast; ring]
  rw [norm_mul, hy, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_neg (sub_neg.mpr hr), neg_sub]

private theorem radial_mem {y : ℂ} (hy : ‖y‖ = 1) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    (r : ℂ) * y ∈ IGBlueprint.D := by
  apply mem_ball_zero_iff.mpr
  simpa [norm_mul, hy, abs_of_pos hr.1] using hr.2

/-- A neighbourhood of the target, inside the disk, belongs to the remaining component. -/
theorem target_neighbourhood {d : S05.MarkedD} {g : S05.Geometry}
    (hd : P112.Marks d) (hg : P103.Tame g) (s : ℝ≥0) :
    ∃ ε > 0, IGBlueprint.D ∩ Metric.ball d.2 ε ⊆ S05.targetComponent d g s := by
  have hK : IsCompact (S05.parentTrace d g '' Icc 0 s) :=
    isCompact_Icc.image (P103.parentTrace_continuous d hg)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl d.2 (by
    rintro ⟨t, -, ht⟩
    exact P112.trace_ne hd hg t ht)
  have hT := P112.target_spec hd hg s
  obtain ⟨δ, hδ, hrad⟩ := hT.2
  obtain ⟨r, hr⟩ := exists_between (show max 0 (max (1 - δ) (1 - ε)) < 1 from
    max_lt zero_lt_one (max_lt (by linarith) (by linarith)))
  have hr0 : 0 < r := (le_max_left _ _).trans_lt hr.1
  have hrd : 1 - δ < r := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hr.1)
  have hre : 1 - ε < r := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hr.1)
  refine ⟨ε, hε, P112.comp_max (z := (r : ℂ) * d.2) hT.1
    ((convex_ball (0 : ℂ) 1).inter (convex_ball d.2 ε)).isPreconnected
    (fun z hz => ⟨hz.1, hb hz.2⟩) ?_ ?_⟩
  · exact ⟨radial_mem hd.2.1 ⟨hr0, hr.2⟩,
      Metric.mem_ball.mpr (by rw [radial_dist hd.2.1 hr.2]; linarith)⟩
  · exact hrad r ⟨max_lt hr0 hrd, hr.2⟩

/-- Nearby circle points have a radial collar in the same remaining component. -/
theorem target_collar_eventually {d : S05.MarkedD} {g : S05.Geometry}
    (hd : P112.Marks d) (hg : P103.Tame g) {y : ℕ → ℂ}
    (hy : ∀ n, y n ∈ S04.boundaryCircle) (hlim : Tendsto y atTop (𝓝 d.2))
    (s : ℝ≥0) :
    ∀ᶠ n in atTop, S05.targetCollar (S05.targetComponent d g s) (y n) := by
  obtain ⟨ε, hε, hb⟩ := target_neighbourhood hd hg s
  filter_upwards [hlim.eventually (Metric.ball_mem_nhds d.2 (half_pos hε))] with n hn
  refine ⟨ε / 2, half_pos hε, fun r hr => hb ⟨?_, ?_⟩⟩
  · exact radial_mem (hy n) ⟨(le_max_left _ _).trans_lt hr.1, hr.2⟩
  · apply Metric.mem_ball.mpr
    calc
      dist ((r : ℂ) * y n) d.2 ≤ dist ((r : ℂ) * y n) (y n) + dist (y n) d.2 :=
        dist_triangle _ _ _
      _ = 1 - r + dist (y n) d.2 := by rw [radial_dist (hy n) hr.2]
      _ < ε := by
        have h1 := (le_max_right _ _).trans_lt hr.1
        have h2 := Metric.mem_ball.mp hn
        linarith

/-- Target consistency, used at countably many targets on one sample. -/
theorem sameUntil_of_target_collar {c : ℝ} {x y : ℂ} {yn : ℕ → ℂ}
    {J : Fld dWin} (hd : S44.GoodMarks x y)
    (hg : P103.Tame (S44.geo c x y J))
    (hy : ∀ n, yn n ∈ S04.boundaryCircle) (hlim : Tendsto yn atTop (𝓝 y))
    (hagree : ∀ n s,
      S05.targetCollar (S05.targetComponent (S07.geometricMarks x y) (S44.geo c x y J) s)
        (yn n) → ∃ t, S44.SameUntil x y (yn n) (S44.geo c x y J)
          (S44.geo c x (yn n) J) s t) :
    ∀ s, ∀ᶠ n in atTop, ∃ t, S44.SameUntil x y (yn n) (S44.geo c x y J)
      (S44.geo c x (yn n) J) s t := by
  intro s
  exact (target_collar_eventually (d := S07.geometricMarks x y) hd hg hy hlim s).mono
    fun n hn => hagree n s hn

end CriticalFK.P471
