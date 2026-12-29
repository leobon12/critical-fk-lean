import CriticalFK.P1195Smooth
import CriticalFK.P1195Trunk
import CriticalFK.P1169Mean

/-! P1195: from the stages of the trunk to a constant mean of the two-valued layer outside
of a loop. The means of the stage and of the layer agree in the limit, since the field
minus each of them tends to zero; the mean of the stage is constant off a small arc. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Metric IGBlueprint
open scoped Classical ENNReal ContDiff
namespace CriticalFK.P1195
open S10 P205 P1194

section arc
variable {U W : Window} (hb : Bornology.IsBounded (points W)) (hcl : closure (points W) ⊆ points U)
  {f : SphereMap} (hf : Extended f disc (outer W)) (hi : InjOn f (closure disc))
include hb hcl hf

/-- The angles of the points of the circle which the chart sends close to `x`. -/
def Arc (f : SphereMap) (x : ℂ) (δ : ℝ) : Set ℝ :=
  {t | t ∈ Icc (-Real.pi) Real.pi ∧ ‖P1169.rimPoint f 0 t - x‖ < δ}

theorem arc_meas (x : ℂ) (δ : ℝ) : MeasurableSet (Arc f x δ) :=
  measurableSet_Icc.inter (isOpen_lt ((P1169.rim_continuous hf (rim_sub hb hcl hf) 0).sub
    continuous_const).norm continuous_const).measurableSet

include hi in
theorem arc_small (x : ℂ) : Tendsto (fun j : ℕ => (volume (Arc f x (1 / ((j : ℝ) + 1)))).toReal)
    atTop (𝓝 0) := by
  have h1 : Antitone fun j : ℕ => Arc f x (1 / ((j : ℝ) + 1)) := fun i j hij t ht =>
    ⟨ht.1, ht.2.trans_le (one_div_le_one_div_of_le (by positivity) (by gcongr))⟩
  have h2 := tendsto_measure_iInter_atTop (μ := volume) (s := fun j : ℕ => Arc f x (1 / ((j : ℝ) + 1)))
    (fun j => (arc_meas hb hcl hf x _).nullMeasurableSet) h1
    ⟨0, ((measure_mono fun t ht => ht.1).trans_lt (measure_Icc_lt_top (a := -Real.pi) (b := Real.pi))).ne⟩
  have h3 : volume (⋂ j : ℕ, Arc f x (1 / ((j : ℝ) + 1))) = 0 := by
    have h4 : (⋂ j : ℕ, Arc f x (1 / ((j : ℝ) + 1))) ⊆
        {t | t ∈ Ioo (-Real.pi) Real.pi ∧ P1169.rimPoint f 0 t = x} ∪ {-Real.pi, Real.pi} := by
      intro t ht
      have h5 := fun j => mem_iInter.1 ht j
      have h6 : P1169.rimPoint f 0 t = x := by
        by_contra hn
        have h7 : 0 < ‖P1169.rimPoint f 0 t - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hn)
        obtain ⟨j, hj⟩ := exists_nat_one_div_lt h7
        exact (h5 j).2.not_gt hj
      have h8 := (h5 0).1
      rcases h8.1.eq_or_lt with h | h
      · exact Or.inr (Or.inl h.symm)
      rcases h8.2.eq_or_lt with h' | h'
      · exact Or.inr (Or.inr h')
      · exact Or.inl ⟨⟨h, h'⟩, h6⟩
    refine measure_mono_null h4 (measure_union_null
      ((P1169.rim_single hf hi (rim_sub hb hcl hf) 0 x).measure_zero _) ?_)
    exact (Set.toFinite _).measure_zero _
  rw [h3] at h2
  have h5 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
  rwa [ENNReal.toReal_zero] at h5

/-- If `m` is `b` near the frontier off the ball around `x`, then in the chart it is `b`
close to the circle off the arc. -/
theorem off_arc {m : ℂ → ℝ} {x : ℂ} {δ b : ℝ}
    (hm : ∀ y ∈ frontier (points W), δ ≤ ‖y - x‖ → ∀ᶠ z in 𝓝 y, z ∉ closure (points W) → m z = b) :
    ∃ r < 1, ∀ z : ℂ, r < ‖z‖ → ‖z‖ < 1 → z.arg ∉ Arc f x δ → m (localCoord f z) = b := by
  have hrim := rim_sub hb hcl hf
  set E : Set ℝ := {t | t ∈ Icc (-Real.pi) Real.pi ∧ δ ≤ ‖P1169.rimPoint f 0 t - x‖} with hE
  have hEc : IsCompact E := isCompact_Icc.inter_right (isClosed_le continuous_const
    ((P1169.rim_continuous hf hrim 0).sub continuous_const).norm)
  have hKc : IsCompact (cis '' E) := hEc.image cis_continuous
  obtain ⟨ρ, h0, h1, h2⟩ := near_window hb hcl hf
  have hloc : ∀ ζ ∈ cis '' E, ∀ᶠ z in 𝓝 ζ, ρ < ‖z‖ → ‖z‖ < 1 → m (localCoord f z) = b := by
    rintro _ ⟨t, ht, rfl⟩
    have h3 : f (pt (cis t)) = pt (P1169.rimPoint f 0 t) := by
      have := P1169.rim_spec hf hrim 0 t; rwa [zero_add] at this
    have h4 : P1169.rimPoint f 0 t ∈ frontier (points W) := by
      have h5 := P1169.circle_frontier hf (cis_norm t)
      rw [h3, frontier_outer hb] at h5
      obtain ⟨y, hy, he⟩ := h5
      rw [← OnePoint.coe_injective he]
      exact frontier_closure_subset hy
    have h5 := (P1169.local_tendsto hf (cis_norm t).le h3).eventually (hm _ h4 ht.2)
    filter_upwards [eventually_nhdsWithin_iff.1 h5] with z hz h6 h7
    refine hz (mem_closedBall_zero_iff.2 h7.le) ?_
    have h8 := local_mem hf (h2 z h6 h7).1
    exact (mem_outer hb).1 h8
  obtain ⟨η, hη, hη'⟩ := hKc.exists_thickening_subset_open (isOpen_interior
    (s := {z : ℂ | ρ < ‖z‖ → ‖z‖ < 1 → m (localCoord f z) = b}))
    fun ζ hζ => mem_interior_iff_mem_nhds.2 (hloc ζ hζ)
  refine ⟨max ρ (1 - η), max_lt h1 (by linarith), fun z hz hz1 ha => ?_⟩
  have hzρ := (le_max_left _ _).trans_lt hz
  have hzη := (le_max_right _ _).trans_lt hz
  have ht : z.arg ∈ E := by
    have h3 : z.arg ∈ Icc (-Real.pi) Real.pi := ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩
    exact ⟨h3, not_lt.1 fun h => ha ⟨h3, h⟩⟩
  refine interior_subset (hη' ?_) hzρ hz1
  refine mem_thickening_iff.2 ⟨cis z.arg, mem_image_of_mem _ ht, ?_⟩
  have h3 : z = (‖z‖ : ℂ) * cis z.arg := (Complex.norm_mul_exp_arg_mul_I z).symm
  have h4 : z - cis z.arg = ((‖z‖ - 1 : ℝ) : ℂ) * cis z.arg := by
    refine (congrArg (· - cis z.arg) h3).trans ?_
    push_cast; ring
  rw [dist_eq_norm, h4, norm_mul, cis_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
    abs_of_pos (by linarith)]
  linarith

include hi in
/-- **The layer has a constant mean outside of the loop.** -/
theorem prof_zero {J : Fld U} {g : ℂ → ℝ} (hg : Measurable g) {K b C : ℝ} (hK : ∀ z, |g z| ≤ K)
    (hgc : ProfCentered J g W) (x : ℂ)
    (hs : ∀ δ > 0, ∃ m : ℂ → ℝ, Measurable m ∧ (∀ z, |m z| ≤ C) ∧ ProfCentered J m W ∧
      ∀ y ∈ frontier (points W), δ ≤ ‖y - x‖ → ∀ᶠ z in 𝓝 y, z ∉ closure (points W) → m z = b) :
    ProfZero fun y => g (localCoord f y) - b := by
  obtain ⟨ρ, h0, h1, h2⟩ := near_window hb hcl hf
  have hA : MeasurableSet {z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < 1} :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
  have hlm : AEMeasurable (localCoord f) (volume.restrict {z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < 1}) :=
    ((local_diff hf).continuousOn.mono fun z hz => (h2 z hz.1 hz.2).1).aemeasurable hA
  have hmm {m : ℂ → ℝ} (hm : Measurable m) : AEStronglyMeasurable (fun z => m (localCoord f z))
      (volume.restrict {z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < 1}) := (hm.comp_aemeasurable hlm).aestronglyMeasurable
  refine profZero_of_smooth (K := K + |b|) h1 ((hmm hg).sub aestronglyMeasurable_const)
    (fun z => (abs_sub _ _).trans (by linarith [hK (localCoord f z)])) fun H hH hHs => ?_
  obtain ⟨φ, p1, p2⟩ := tests_exist hb hcl hf hH hHs
  obtain ⟨a, B, M, ha, hB, hM, hsp, hMb⟩ := hH.bounds
  have hC0 : 0 ≤ C := by
    obtain ⟨m, -, h, -⟩ := hs 1 one_pos
    exact (abs_nonneg _).trans (h 0)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h3 := (arc_small hb hcl hf hi x).const_mul (M * (C + |b|) * B)
  rw [mul_zero] at h3
  obtain ⟨j, hj⟩ := (h3.eventually_lt_const (show (0 : ℝ) < ε / 2 by positivity)).exists
  obtain ⟨m, m1, m2, m3, m4⟩ := hs (1 / ((j : ℝ) + 1)) (by positivity)
  obtain ⟨r, hr, hr'⟩ := off_arc hb hcl hf m4
  have h4 := (m3 f hf hi H hH hHs φ p1).sub (hgc f hf hi H hH hHs φ p1)
  rw [sub_zero] at h4
  have h5 := Metric.tendsto_nhds.1 h4 (ε / 2) (by positivity)
  have hmb (z : ℂ) : |m (localCoord f z) - b| ≤ C + |b| := (abs_sub _ _).trans (by linarith [m2 (localCoord f z)])
  filter_upwards [h5, p2, deep (b := B) hr,
    rim_bound (arc_meas hb hcl hf x (1 / ((j : ℝ) + 1))) (fun t ht => ht.1) (K := M * (C + |b|)) hB (by positivity),
    pr_integrable hH (K := K + |b|) h1 ((hmm hg).sub aestronglyMeasurable_const)
      (fun z => (abs_sub _ _).trans (by linarith [hK (localCoord f z)])),
    pr_integrable hH (K := C + |b|) h1 ((hmm m1).sub aestronglyMeasurable_const) hmb,
    pr_integrable hH (K := K) h1 (hmm hg) (fun z => hK _),
    pr_integrable hH (K := C) h1 (hmm m1) (fun z => m2 _)] with k k1 k2 k3 k4 i1 i2 i3 i4
  have e1 := k4 (fun z => H (depth k z, z) * (m (localCoord f z) - b)) (fun z _ => by
    rw [abs_mul]; exact mul_le_mul (hMb _) (hmb z) (abs_nonneg _) hM.le) (fun z hz hne => by
      have h6 := (hsp _ (left_ne_zero_of_mul hne)).2
      refine ⟨h6, by_contra fun h7 => right_ne_zero_of_mul hne ?_⟩
      rw [hr' z (k3 z h6) (mem_ball_zero_iff.1 hz) h7, sub_self])
  have e2 : ∫ z in ball (0 : ℂ) 1, (sleeveWidth k)⁻¹ * (H (depth k z, z) * (m (localCoord f z) - b)) =
      ∫ z in ball (0 : ℂ) 1, pr H k z * (m (localCoord f z) - b) :=
    integral_congr_ae (ae_of_all _ fun z => by simp only [pr]; ring)
  rw [e2] at e1
  rw [k2, k2] at k1
  have e3 : (∫ z in ball (0 : ℂ) 1, pr H k z * (g (localCoord f z) - b)) =
      (∫ z in ball (0 : ℂ) 1, pr H k z * (m (localCoord f z) - b)) +
      ((∫ z in ball (0 : ℂ) 1, pr H k z * g (localCoord f z)) -
        ∫ z in ball (0 : ℂ) 1, pr H k z * m (localCoord f z)) := by
    have i2' : IntegrableOn (fun z => pr H k z * (m (localCoord f z) - b)) (ball 0 1) := i2
    have i34 : IntegrableOn (fun z => pr H k z * g (localCoord f z) - pr H k z * m (localCoord f z))
      (ball 0 1) := i3.sub i4
    rw [← integral_sub i3 i4, ← integral_add i2' i34]
    exact integral_congr_ae (ae_of_all _ fun z => by simp only; ring)
  rw [Real.dist_eq, sub_zero] at k1 ⊢
  rw [e3]
  have e4 := abs_le.1 (e1.trans hj.le)
  have e5 := abs_lt.1 k1
  rw [abs_lt]
  constructor <;> linarith [e4.1, e4.2, e5.1, e5.2]

end arc

/-- **The loops of the first stage are good cells of the two-valued layer.** -/
theorem loops_of_stages (h1 : P201.TV) {c : ℝ} (hS : StagesAt c) : LoopsAt c := by
  obtain ⟨w, hw, A, hA, hp, hJ⟩ := hS
  refine ⟨w, hw, A 0, hA 0, hp, ?_⟩
  have hg := P201.gap_pos
  have hP : IsProbabilityMeasure (S44.levelLaw c) := P201.gff_prob P465.bd c
  have hL := P465.two_rev h1 P465.dom_disk c
  have hSb : ∀ s ∈ ({c, c - 2 * heightGap, c + 2 * heightGap} : Set ℝ), |s| ≤ |c| + 2 * heightGap := by
    rintro s (rfl | rfl | rfl)
    · linarith
    · exact (abs_sub _ _).trans (by rw [abs_of_pos (by linarith : 0 < 2 * heightGap)])
    · exact (abs_add_le _ _).trans (by rw [abs_of_pos (by linarith : 0 < 2 * heightGap)])
  have hcA : ∀ᵐ J ∂S44.levelLaw c, ∀ k n, CellIndex dWin (A k J) n →
      closure (points (cell dWin (A k J) n)) ⊆ points dWin →
        ProfCentered J (layerMean dWin (A k J)) (cell dWin (A k J) n) :=
    ae_all_iff.2 fun k => centering P465.bd (Set.toFinite _) (hA k)
  filter_upwards [hJ, hcA, centering P465.bd (Set.toFinite _) hL, hL.lab, ae_all_iff.2 fun k => (hA k).reg,
    P465.stage_fill h1 (hA 0),
    P201.ae_cellGood (B := |c| + 2 * heightGap) (α := 2 * heightGap) (β := 2 * heightGap)
      (H := P201.HH (2 * heightGap) (2 * heightGap)) P465.bd (by positivity) hSb
      (Set.toFinite _).measurableSet (measurableSet_singleton c) (P465.fil h1) (hA 0)]
    with J a1 a2 a3 a4 a5 a6 a7 n hn hln
  obtain ⟨hcl, x, C, hx⟩ := a1 n hn hln
  refine ⟨hcl, ?_⟩
  set W := cell dWin (A 0 J) n with hW
  have hb : Bornology.IsBounded (points W) := P465.bd.subset (subset_closure.trans hcl)
  -- the cell is a cell of the two-valued layer
  set y : P201.Rec := P201.recA dWin {c} (P201.HH (2 * heightGap) (2 * heightGap)) (A 0) J with hy
  have hG : P201.GR dWin {c} y := ⟨a5 0, fun n hn hs => (a7 n ⟨hn, hs⟩).1⟩
  obtain ⟨e1, -⟩ := same_layer (U := dWin) (A := P201.fillL dWin {c} y) (B := P465.L2 c dWin J) a6.1 a6.2
  obtain ⟨f1, f2, -⟩ := kept_cell hG (n := n) hn (fun h => hln h)
  have f3 : CellIndex dWin (P465.L2 c dWin J) n := by
    rw [P201.cellIndex_iff] at f1 ⊢; rwa [← e1]
  have f4 : cell dWin (P465.L2 c dWin J) n = W := by
    rw [P201.cell_eq, ← e1, ← P201.cell_eq]; exact f2
  have hgc := a3 n f3 (by rw [f4]; exact hcl)
  rw [f4] at hgc
  have hgm : Measurable (layerMean dWin (P465.L2 c dWin J)) :=
    P201.meas_lm measurable_const measurable_const measurable_id
  have hgK : ∀ z, |layerMean dWin (P465.L2 c dWin J) z| ≤ |c| + 2 * heightGap := fun z => by
    rw [P201.layerMean_eq]
    split_ifs with hz
    · exact hSb _ (Or.inr (a4 _ (P201.ix_spec hz).1))
    · rw [abs_zero]; positivity
  -- a chart of the outer side
  have hne : (points W).Nonempty := by
    rw [hW, P201.cell_eq, P201.cel_idx ((P201.cellIndex_iff _ _ _).1 hn)]; exact ⟨_, P201.self_cmp hn.1⟩
  intro q ρ hq
  obtain ⟨f, hf, hi⟩ := jordan_outer hb hq hne
  refine flat_of_prof hb hgm hgK hf hi (prof_zero hb hcl hf hi (C := C + |c|) hgm hgK hgc x fun δ hδ => ?_) q ρ hq
  obtain ⟨k, i, g1, g2, g3, g4⟩ := hx δ hδ
  have h5 := a2 k i g1 (by rw [g2]; exact hcl)
  rw [g2] at h5
  have ht : MeasurableSet (A k J).trace := (A k J).closed.isClosed.measurableSet
  refine ⟨fun z => if z ∈ (A k J).trace then c else layerMean dWin (A k J) z,
    Measurable.ite ht measurable_const (P201.meas_lm measurable_const measurable_const measurable_id),
    fun z => ?_, h5.congr ?_, fun y hy hyd => ?_⟩
  · have := abs_nonneg c
    have hC : 0 ≤ C := (abs_nonneg _).trans (g3 0)
    beta_reduce
    split_ifs
    · linarith
    · linarith [g3 z]
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (a5 k).2.2.1] with z hz hzU
    exact (ite_eq_right fun h => hz ⟨h, hzU⟩).symm
  · filter_upwards [g4 y hy hyd] with z hz hzW
    split_ifs with h
    · rfl
    · exact hz hzW h

end CriticalFK.P1195
