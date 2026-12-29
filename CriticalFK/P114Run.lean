import CriticalFK.P114Collar
import CriticalFK.P112Parent

/-! P114: the relative chart of two post states of one run, with a collar around a part of the old
boundary which the trace between the two times does not approach. Deterministic: marks on the
circle, a tame branch from the origin. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal NNReal
namespace CriticalFK.P114
open CriticalFK.S05
open P112 (Cht Marks)

variable {d : MarkedD} {g : Geometry}

/-- The chart of the target component at the geometric time `s`. -/
def tch (d : MarkedD) (g : Geometry) (s : ℝ≥0) : ℂ → ℂ := componentChart (targetComponent d g s)
/-- The target in this chart. -/
def tgt (d : MarkedD) (g : Geometry) (s : ℝ≥0) : ℂ := primePreimage (tch d g s) d.2

theorem comp_cht (hd : Marks d) (hg : P103.Tame g) (h0 : g.full 0 = 0) {s : ℝ≥0} {U : Set ℂ}
    (hU : IsComp (complementAt d g s) U) : Cht U (componentChart U) := by
  refine P112.comp_chart (P103.pathTo d hg s) ?_ (by rw [P103.range_pathTo]; exact hU)
  show ‖parentTrace d g _‖ = 1
  rw [show (⟨((0 : unitInterval) : ℝ), _⟩ * s : ℝ≥0) = 0 from zero_mul s]
  exact P112.trace_zero hd hg h0

theorem tch_cht (hd : Marks d) (hg : P103.Tame g) (h0 : g.full 0 = 0) (s : ℝ≥0) :
    Cht (targetComponent d g s) (tch d g s) := comp_cht hd hg h0 (P112.target_spec hd hg s).1

theorem isChart {U : Set ℂ} {F : ℂ → ℂ} (h : Cht U F) : IsComponentChart U F := ⟨h.diff, h.bij⟩

theorem trk (hg : P103.Tame g) (s : ℝ≥0) : IsCompact (parentTrace d g '' Icc 0 s) :=
  isCompact_Icc.image (P103.parentTrace_continuous d hg)

theorem comp_sub_ball (hd : Marks d) (hg : P103.Tame g) (s : ℝ≥0) : targetComponent d g s ⊆ Metric.ball 0 1 :=
  fun _ hz => (P112.comp_sub (P112.target_spec hd hg s).1 hz).1

theorem tgt_off (hd : Marks d) (hg : P103.Tame g) (s : ℝ≥0) : d.2 ∉ targetComponent d g s := fun h => by
  have := mem_ball_zero_iff.1 (comp_sub_ball hd hg s h)
  rw [show ‖d.2‖ = 1 from hd.2.1] at this; exact lt_irrefl _ this

theorem collar_tendsto (d : MarkedD) : Tendsto (fun r : ℝ => (r : ℂ) * d.2) (𝓝[<] 1) (𝓝 d.2) := by
  have : Tendsto (fun r : ℝ => (r : ℂ) * d.2) (𝓝 1) (𝓝 (((1 : ℝ) : ℂ) * d.2)) := (Continuous.tendsto (by fun_prop) 1)
  rw [Complex.ofReal_one, one_mul] at this
  exact this.mono_left nhdsWithin_le_nhds

theorem collar_ev (hd : Marks d) (hg : P103.Tame g) (s : ℝ≥0) :
    ∀ᶠ r : ℝ in 𝓝[<] 1, (r : ℂ) * d.2 ∈ targetComponent d g s := by
  obtain ⟨-, ε, hε, h⟩ := P112.target_spec hd hg s
  filter_upwards [Ioo_mem_nhdsLT (max_lt one_pos (by linarith : 1 - ε < 1))] with r hr using h r hr

theorem tgt_spec (hd : Marks d) (hg : P103.Tame g) (h0 : g.full 0 = 0) (s : ℝ≥0) :
    ‖tgt d g s‖ = 1 ∧ tch d g s (tgt d g s) = d.2 := by
  have h := tch_cht hd hg h0 s
  refine P112.prime_spec h (h.lift ?_ (tgt_off hd hg s))
  exact mem_closure_of_tendsto (collar_tendsto d) (collar_ev hd hg s)

/-- The target has one access. -/
theorem tgt_one (hd : Marks d) (hg : P103.Tame g) (h0 : g.full 0 = 0) (s : ℝ≥0) {x : ℂ} (hx : ‖x‖ ≤ 1)
    (e : tch d g s x = d.2) : x = tgt d g s := by
  have h := tch_cht hd hg h0 s
  have hU := (P112.target_spec hd hg s).1
  obtain ⟨h1, h2⟩ := tgt_spec hd hg h0 s
  have hx1 : ‖x‖ = 1 := by
    refine le_antisymm hx (not_lt.1 fun k => tgt_off hd hg s ?_)
    rw [← e]; exact h.bij.mapsTo (mem_ball_zero_iff.2 k)
  refine h.one (trk hg s) hU ?_ hx1 h1 e h2
  have hK : d.2 ∉ parentTrace d g '' Icc 0 s := by rintro ⟨t, -, ht⟩; exact P112.trace_ne hd hg t ht
  have e1 : P112.rim (parentTrace d g '' Icc 0 s) \ {d.2} = range (pp d.2) ∪ parentTrace d g '' Icc 0 s := by
    ext z; constructor
    · rintro ⟨h3 | h3, h4⟩
      · obtain ⟨y, hy⟩ := pp_surj hd.2.1 (mem_sphere_zero_iff_norm.1 h3) h4
        exact Or.inl ⟨y, hy⟩
      · exact Or.inr h3
    · rintro (⟨y, rfl⟩ | h3)
      · exact ⟨Or.inl (mem_sphere_zero_iff_norm.2 (pp_norm hd.2.1 y)), pp_ne hd.2.1 y⟩
      · exact ⟨Or.inr h3, fun k => hK (k ▸ h3)⟩
  rw [e1]
  obtain ⟨y, hy⟩ := pp_surj hd.2.1 (P112.trace_zero hd hg h0) (P112.trace_ne hd hg 0)
  exact IsPreconnected.union (parentTrace d g 0) ⟨y, hy⟩ ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩
    (isPreconnected_range (pp_cont _)) (isPreconnected_Icc.image _ (P103.parentTrace_continuous d hg).continuousOn)

/-- The later chart read in the earlier one. -/
def rel (d : MarkedD) (g : Geometry) (s u : ℝ≥0) : ℂ → ℂ :=
  radialExtension (inverseChart (tch d g s) ∘ tch d g u)

theorem rel_spec (hd : Marks d) (hg : P103.Tame g) (h0 : g.full 0 = 0) {s u : ℝ≥0} (hsu : s ≤ u) :
    ContinuousOn (rel d g s u) (Metric.closedBall 0 1) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, rel d g s u z ∈ Metric.ball (0 : ℂ) 1) ∧
    (∀ x, ‖x‖ ≤ 1 → tch d g u x = tch d g s (rel d g s u x)) ∧ Conf (rel d g s u) dWin dWin := by
  have hA := tch_cht hd hg h0 s
  have hB := tch_cht hd hg h0 u
  have hVU := P103.target_antitone d g hsu
  obtain ⟨hUo, hUc, -⟩ := P103.comp_facts (trk hg s) (P112.target_spec hd hg s).1
  have hc : ContinuousOn (rel d g s u) (Metric.closedBall 0 1) :=
    P103.relative_closure hUo hUc (isChart hA) hA.cont (isChart hB) hB.cont hVU
  have hin : ∀ z ∈ Metric.ball (0 : ℂ) 1, rel d g s u z = inverseChart (tch d g s) (tch d g u z) :=
    fun z hz => P112.radial_ball _ hz
  have hsp : ∀ z ∈ Metric.ball (0 : ℂ) 1, rel d g s u z ∈ Metric.ball (0 : ℂ) 1 ∧
      tch d g s (rel d g s u z) = tch d g u z := fun z hz => by
    rw [hin z hz]; exact P112.inv_spec (isChart hA) (hVU (hB.bij.mapsTo hz))
  have hmap : MapsTo (rel d g s u) (Metric.closedBall 0 1) (Metric.closedBall 0 1) := by
    have h1 : MapsTo (rel d g s u) (Metric.ball 0 1) (Metric.closedBall 0 1) := fun z hz =>
      Metric.ball_subset_closedBall (hsp z hz).1
    have h2 := h1.closure_of_continuousOn (by rwa [closure_ball (0 : ℂ) one_ne_zero])
    rwa [closure_ball (0 : ℂ) one_ne_zero, Metric.isClosed_closedBall.closure_eq] at h2
  refine ⟨hc, fun z hz => (hsp z hz).1, fun x hx => ?_, ⟨?_, ?_, ?_⟩⟩
  · have he : EqOn (tch d g u) (tch d g s ∘ rel d g s u) (Metric.closedBall 0 1) := by
      have h1 : EqOn (tch d g u) (tch d g s ∘ rel d g s u) (Metric.ball 0 1) := fun z hz => (hsp z hz).2.symm
      exact h1.of_subset_closure hB.cont (hA.cont.comp hc hmap) Metric.ball_subset_closedBall
        (by rw [closure_ball (0 : ℂ) one_ne_zero])
    exact he (mem_closedBall_zero_iff.2 hx)
  · rw [ball_disk]
    have h1 := Lib.N28_2.differentiableOn_invFunOn_ball hA.diff hA.bij.injOn
    refine (h1.comp hB.diff fun z hz => ?_).congr fun z hz => ?_
    · exact hA.bij.image_eq ▸ hVU (hB.bij.mapsTo hz)
    · have hm : tch d g u z ∈ tch d g s '' Metric.ball 0 1 := hA.bij.image_eq ▸ hVU (hB.bij.mapsTo hz)
      exact hA.bij.injOn (hsp z hz).1 (Function.invFunOn_mem hm)
        ((hsp z hz).2.trans (Function.invFunOn_eq hm).symm)
  · rw [ball_disk]; intro x hx y hy hxy
    exact hB.bij.injOn hx hy (by rw [← (hsp x hx).2, ← (hsp y hy).2, hxy])
  · rw [ball_disk]; exact fun z hz => (hsp z hz).1

/-- The part of the disk near a connected part of the circle is connected. -/
theorem collar_conn {C : Set ℂ} (hC : IsPreconnected C) (hC1 : ∀ p ∈ C, ‖p‖ = 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    IsPreconnected (Metric.thickening δ C ∩ Metric.ball 0 1) := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨c₀, hc₀⟩
  · simp [Metric.thickening_empty, isPreconnected_empty]
  set r : ℝ := 1 - δ / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hin : ∀ c ∈ C, (r : ℂ) * c ∈ Metric.ball c δ ∩ Metric.ball 0 1 := fun c hc => by
    constructor
    · rw [mem_ball_iff_norm, show (r : ℂ) * c - c = ((r - 1 : ℝ) : ℂ) * c by push_cast; ring, norm_mul, hC1 c hc, mul_one,
        Complex.norm_real, Real.norm_eq_abs, hr, abs_of_neg (by linarith)]
      linarith
    · rw [mem_ball_zero_iff, norm_mul, hC1 c hc, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      rw [hr]; linarith
  have hsub : ∀ c ∈ C, Metric.ball c δ ∩ Metric.ball 0 1 ⊆ Metric.thickening δ C ∩ Metric.ball 0 1 := fun c hc =>
    inter_subset_inter_left _ (Metric.ball_subset_thickening hc δ)
  have hS : (fun c => (r : ℂ) * c) '' C ⊆ Metric.thickening δ C ∩ Metric.ball 0 1 := by
    rintro _ ⟨c, hc, rfl⟩; exact hsub c hc (hin c hc)
  refine isPreconnected_of_forall ((r : ℂ) * c₀) fun y hy => ?_
  obtain ⟨c, hc, hyc⟩ := Metric.mem_thickening_iff.1 hy.1
  refine ⟨(fun c => (r : ℂ) * c) '' C ∪ (Metric.ball c δ ∩ Metric.ball 0 1), union_subset hS (hsub c hc),
    Or.inl ⟨c₀, hc₀, rfl⟩, Or.inr ⟨Metric.mem_ball.2 hyc, hy.2⟩, ?_⟩
  exact IsPreconnected.union ((r : ℂ) * c) ⟨c, hc, rfl⟩ (hin c hc) (hC.image _ (by fun_prop))
    ((convex_ball c δ).inter (convex_ball 0 1)).isPreconnected

/-- **The collar of an untouched part of the old boundary.** -/
theorem run_rel (hd : Marks d) (hg : P103.Tame g) (h0 : g.full 0 = 0) {s u : ℝ≥0} (hsu : s ≤ u) {C : Set ℂ}
    (hC : IsCompact C) (hCc : IsPreconnected C) (hC1 : ∀ p ∈ C, ‖p‖ = 1) (ht : tgt d g s ∈ C)
    (hdis : Disjoint C (closure (IGBlueprint.D ∩ tch d g s ⁻¹' (parentTrace d g '' Ioc s u)))) :
    ∃ O, C ⊆ O ∧ Rel (rel d g s u) O (tgt d g s) (tgt d g u) := by
  have hA := tch_cht hd hg h0 s
  have hB := tch_cht hd hg h0 u
  obtain ⟨r1, r2, r3, r4⟩ := rel_spec hd hg h0 hsu
  obtain ⟨a1, a2⟩ := tgt_spec hd hg h0 s
  obtain ⟨b1, b2⟩ := tgt_spec hd hg h0 u
  obtain ⟨δ', hδ', hsep⟩ := hdis.exists_thickenings hC isClosed_closure
  set δ := min δ' 1 with hδdef
  have hδ : 0 < δ := lt_min hδ' one_pos
  have hCO : C ⊆ Metric.thickening δ C := Metric.self_subset_thickening hδ C
  have hOo : IsOpen (Metric.thickening δ C) := Metric.isOpen_thickening
  have hle : ∀ x, ‖x‖ ≤ 1 → ‖rel d g s u x‖ ≤ 1 := fun x hx => by
    have h1 : MapsTo (rel d g s u) (Metric.ball 0 1) (Metric.closedBall 0 1) := fun z hz =>
      Metric.ball_subset_closedBall (r2 z hz)
    have h2 := h1.closure_of_continuousOn (by rwa [closure_ball (0 : ℂ) one_ne_zero])
    rw [closure_ball (0 : ℂ) one_ne_zero, Metric.isClosed_closedBall.closure_eq] at h2
    exact mem_closedBall_zero_iff.1 (h2 (mem_closedBall_zero_iff.2 hx))
  refine ⟨_, hCO, r4, r1, hOo, ?_, a1, b1, tgt_one hd hg h0 s (hle _ b1.le) (by rw [← r3 _ b1.le, b2]), hCO ht⟩
  -- the image of the collar lies in the later component
  have hUs := (P112.target_spec hd hg s).1
  have hUu := (P112.target_spec hd hg u).1
  have hpre : IsPreconnected (tch d g s '' (Metric.thickening δ C ∩ Metric.ball 0 1)) :=
    (collar_conn hCc hC1 hδ (min_le_right _ _)).image _ (hA.diff.continuousOn.mono inter_subset_right)
  have hoff : tch d g s '' (Metric.thickening δ C ∩ Metric.ball 0 1) ⊆ IGBlueprint.D \ parentTrace d g '' Icc 0 u := by
    rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩
    have h1 := P112.comp_sub hUs (hA.bij.mapsTo hw2)
    refine ⟨h1.1, ?_⟩
    rintro ⟨t, ht, e⟩
    rcases le_or_gt t s with k | k
    · exact h1.2 ⟨t, ⟨ht.1, k⟩, e⟩
    · refine disjoint_left.1 hsep (Metric.thickening_mono (min_le_left _ _) C hw1) ?_
      exact Metric.self_subset_thickening hδ' _ (subset_closure ⟨hw2, t, ⟨k, ht.2⟩, e⟩)
  obtain ⟨w, hw, hwU⟩ : ∃ w ∈ Metric.thickening δ C ∩ Metric.ball 0 1, tch d g s w ∈ targetComponent d g u := by
    have hK : IsCompact (tch d g s '' (Metric.closedBall 0 1 \ Metric.thickening δ C)) :=
      ((isCompact_closedBall (0 : ℂ) 1).diff hOo).image_of_continuousOn (hA.cont.mono sdiff_subset)
    have hnot : d.2 ∉ tch d g s '' (Metric.closedBall 0 1 \ Metric.thickening δ C) := by
      rintro ⟨x, ⟨hx1, hx2⟩, e⟩
      exact hx2 (tgt_one hd hg h0 s (mem_closedBall_zero_iff.1 hx1) e ▸ hCO ht)
    obtain ⟨r, h1, h2⟩ := (((collar_tendsto d).eventually (hK.isClosed.isOpen_compl.mem_nhds hnot)).and
      (collar_ev hd hg u)).exists
    obtain ⟨w, hw, e⟩ := hA.bij.surjOn (P103.target_antitone d g hsu h2)
    refine ⟨w, ⟨?_, hw⟩, by rw [e]; exact h2⟩
    by_contra k
    exact h1 ⟨w, ⟨Metric.ball_subset_closedBall hw, k⟩, e⟩
  have hsub := P112.comp_max hUu hpre hoff (mem_image_of_mem _ hw) hwU
  intro z hz
  obtain ⟨x, hx, e⟩ := hB.bij.surjOn (hsub (mem_image_of_mem _ hz))
  refine ⟨x, hx, hA.bij.injOn (r2 x hx) hz.2 ?_⟩
  rw [← r3 x (mem_ball_zero_iff.1 hx).le, e]

end CriticalFK.P114
