import CriticalFK.P1097Interfaces
import MoT.S05M2

/-! A countable test for a continuous extension of a map of the half-plane to
a closed ray `[x, ∞)` with values in a fixed bounded open set, the infimum of
the rational points at which the test holds, and their measurability. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint Metric
open MoT.S05M2 (rpt)
open scoped Classical
namespace CriticalFK.P1132

def box (x : ℝ) (n : ℕ) : Set ℂ := {z | (x < z.re ∧ z.re < x + n) ∧ 0 < z.im ∧ z.im < 1}

theorem isOpen_box (x : ℝ) (n : ℕ) : IsOpen (box x n) :=
  ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)).inter
  ((isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const))

theorem box_sub (x : ℝ) (n : ℕ) : box x n ⊆ H := fun _ hz => hz.2.1

/-- Uniform continuity and distance to the complement, tested at rational points. -/
def Ext (U : Set ℂ) (Φ : ℂ → ℂ) (x : ℝ) : Prop := ∀ n : ℕ,
  (∀ j : ℕ, ∃ k : ℕ, ∀ p q : ℚ × ℚ, rpt p ∈ box x n → rpt q ∈ box x n →
    dist (rpt p) (rpt q) < 1 / ((k : ℝ) + 1) →
    dist (Φ (rpt p)) (Φ (rpt q)) ≤ 1 / ((j : ℝ) + 1)) ∧
  ∃ k : ℕ, ∀ p : ℚ × ℚ, rpt p ∈ box x n → (rpt p).im < 1 / ((k : ℝ) + 1) →
    1 / ((k : ℝ) + 1) ≤ infDist (Φ (rpt p)) Uᶜ

theorem dense_rpt : DenseRange rpt := by
  have h : DenseRange (fun q : ℚ × ℚ => ((q.1 : ℝ), (q.2 : ℝ))) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  exact Complex.equivRealProdCLM.symm.surjective.denseRange.comp h
    Complex.equivRealProdCLM.symm.continuous

/-- In the closure of the rational points of an open set. -/
theorem mem_closure_rat {O : Set ℂ} (hO : IsOpen O) {z : ℂ} (hz : z ∈ closure O) :
    z ∈ closure (O ∩ range rpt) :=
  closure_minimal (dense_rpt.open_subset_closure_inter hO) isClosed_closure hz

theorem mem_closure_box {x y : ℝ} (h : x < y) {n : ℕ} (hn : y < x + n) :
    (y : ℂ) ∈ closure (box x n) := by
  have ht : Tendsto (fun m : ℕ => (y : ℂ) + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop
      (𝓝 ((y : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) :=
    tendsto_const_nhds.add
      (((Complex.continuous_ofReal.tendsto _).comp tendsto_one_div_add_atTop_nhds_zero_nat).mul_const _)
  rw [Complex.ofReal_zero, zero_mul, add_zero] at ht
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have h1 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  have h2 : 1 / ((m : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    have : (0 : ℝ) < m := by exact_mod_cast hm
    linarith
  generalize 1 / ((m : ℝ) + 1) = r at h1 h2
  have e1 : ((y : ℂ) + (r : ℂ) * Complex.I).re = y := by simp
  have e2 : ((y : ℂ) + (r : ℂ) * Complex.I).im = r := by simp
  exact ⟨⟨by rwa [e1], by rwa [e1]⟩, by rwa [e2], by rwa [e2]⟩

/-- **The test gives boundary values in `U`.** -/
theorem Ext.limit {U : Set ℂ} {Φ : ℂ → ℂ}
    (hc : ContinuousOn Φ H) {x y : ℝ} (h : Ext U Φ x) (hxy : x < y) :
    ∃ L ∈ U, Tendsto Φ (𝓝[H] (y : ℂ)) (𝓝 L) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (y - x)
  have hn : y < x + n := by linarith
  obtain ⟨h1, k0, h2⟩ := h n
  set S := box x n ∩ range rpt with hS
  have hyS : (y : ℂ) ∈ closure S := mem_closure_rat (isOpen_box x n) (mem_closure_box hxy hn)
  have hneb : (𝓝[S] (y : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hyS
  have hcau : Cauchy (map Φ (𝓝[S] (y : ℂ))) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    obtain ⟨k, hk⟩ := h1 j
    have hk0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    refine ⟨Φ '' (S ∩ ball (y : ℂ) (1 / ((k : ℝ) + 1) / 2)), image_mem_map
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos hk0)))), ?_⟩
    rintro _ ⟨_, ⟨⟨hp, p, rfl⟩, hpy⟩, rfl⟩ _ ⟨_, ⟨⟨hq, q, rfl⟩, hqy⟩, rfl⟩
    refine (hk p q hp hq ?_).trans_lt hj
    calc _ ≤ dist (rpt p) (y : ℂ) + dist (rpt q) (y : ℂ) := dist_triangle_right _ _ _
      _ < _ := by have := mem_ball.1 hpy; have := mem_ball.1 hqy; linarith
  obtain ⟨L, hL⟩ := cauchy_map_iff_exists_tendsto.1 hcau
  refine ⟨L, ?_, ?_⟩
  · have h3 : 1 / ((k0 : ℝ) + 1) ≤ infDist L Uᶜ := by
      refine ge_of_tendsto (((continuous_infDist_pt _).tendsto L).comp hL) ?_
      have hk0 : (0 : ℝ) < 1 / ((k0 : ℝ) + 1) := by positivity
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (y : ℂ) hk0)] with z hz hzy
      obtain ⟨hzb, p, rfl⟩ := hz
      refine h2 p hzb ?_
      have := (Complex.abs_im_le_norm (rpt p - y)).trans_lt (mem_ball_iff_norm.1 hzy)
      simpa using (le_abs_self _).trans_lt this
    by_contra hLU
    have : infDist L Uᶜ = 0 := infDist_zero_of_mem hLU
    have : (0 : ℝ) < 1 / ((k0 : ℝ) + 1) := by positivity
    linarith
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhdsWithin_iff.1 (hL (closedBall_mem_nhds L (half_pos hε)))
    have hbox : {z : ℂ | (x < z.re ∧ z.re < x + n) ∧ z.im < 1} ∈ 𝓝 (y : ℂ) := by
      refine (((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)).inter
        (isOpen_lt Complex.continuous_im continuous_const)).mem_nhds ?_
      simpa using ⟨hxy, hn⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (y : ℂ) hδ),
      mem_nhdsWithin_of_mem_nhds hbox] with z hz hzy hzb
    have hzO : z ∈ closure ((ball (y : ℂ) δ ∩ box x n) ∩ range rpt) :=
      mem_closure_rat (isOpen_ball.inter (isOpen_box x n))
        (subset_closure ⟨hzy, hzb.1, hz, hzb.2⟩)
    have hzc : ContinuousWithinAt Φ ((ball (y : ℂ) δ ∩ box x n) ∩ range rpt) z :=
      (hc z hz).mono fun w hw => box_sub x n hw.1.2
    have h4 : Φ z ∈ closure (closedBall L (ε / 2)) :=
      hzc.mem_closure hzO fun w hw => hb ⟨hw.1.1, hw.1.2, hw.2⟩
    rw [isClosed_closedBall.closure_eq] at h4
    exact (mem_closedBall.1 h4).trans_lt (half_lt_self hε)

/-- **Boundary values in `U` give the test.** -/
theorem Ext.of_limits {U : Set ℂ} (hU : IsOpen U) (hne : Uᶜ.Nonempty) {Φ : ℂ → ℂ}
    (hc : ContinuousOn Φ H) {x : ℝ}
    (h : ∀ y : ℝ, x ≤ y → ∃ L ∈ U, Tendsto Φ (𝓝[H] (y : ℂ)) (𝓝 L)) : Ext U Φ x := by
  intro n
  have hHo : IsOpen H := hWin.isOpen
  set g := extendFrom H Φ with hg
  have hgH : ∀ z ∈ H, g z = Φ z := fun z hz =>
    extendFrom_eq (subset_closure hz) (hc z hz)
  set C : Set ℂ := Icc x (x + n) ×ℂ Icc (0 : ℝ) 1 with hC
  have hCc : IsCompact C := isCompact_Icc.reProdIm isCompact_Icc
  have hcl : ∀ z : ℂ, 0 ≤ z.im → z ∈ closure H := fun z hz => by
    have : H = {z : ℂ | 0 < z.im} := rfl
    rw [this, Complex.closure_setOfPred_lt_im]; exact hz
  have hlim : ∀ z ∈ C, ∃ L, Tendsto Φ (𝓝[H] z) (𝓝 L) := by
    intro z hz
    rw [hC, Complex.mem_reProdIm] at hz
    rcases hz.2.1.eq_or_lt with h0 | h0
    · obtain ⟨L, _, hL⟩ := h z.re hz.1.1
      have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← h0])
      exact ⟨L, by rwa [e]⟩
    · exact ⟨_, hc z h0⟩
  have hgc : ContinuousOn g C := continuousOn_extendFrom
    (fun z hz => hcl z (Complex.mem_reProdIm.1 hz).2.1) hlim
  have hbC : box x n ⊆ C := fun z hz => Complex.mem_reProdIm.2
    ⟨⟨hz.1.1.le, hz.1.2.le⟩, hz.2.1.le, hz.2.2.le⟩
  have huc := hCc.uniformContinuousOn_of_continuous hgc
  refine ⟨fun j => ?_, ?_⟩
  · obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.1 huc (1 / ((j : ℝ) + 1)) (by positivity)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    refine ⟨k, fun p q hp hq hpq => ?_⟩
    rw [← hgH _ (box_sub x n hp), ← hgH _ (box_sub x n hq)]
    exact (hd _ (hbC hp) _ (hbC hq) (hpq.trans hk)).le
  · set C0 : Set ℂ := Icc x (x + n) ×ℂ {(0 : ℝ)} with hC0
    have hC0C : C0 ⊆ C := fun z hz => by
      rw [hC0, Complex.mem_reProdIm] at hz
      exact Complex.mem_reProdIm.2 ⟨hz.1, by rw [mem_singleton_iff.1 hz.2]; simp⟩
    have hC0c : IsCompact C0 := isCompact_Icc.reProdIm isCompact_singleton
    have hUc : IsClosed Uᶜ := hU.isClosed_compl
    have hpos : ∀ z ∈ C0, 0 < infDist (g z) Uᶜ := by
      intro z hz
      rw [hC0, Complex.mem_reProdIm] at hz
      obtain ⟨L, hLU, hL⟩ := h z.re hz.1.1
      have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using hz.2)
      have : g z = L := by
        rw [e]
        exact extendFrom_eq (hcl _ (by simp)) hL
      rw [this]
      exact (hUc.notMem_iff_infDist_pos hne).1 fun hn => hn hLU
    have hic : ContinuousOn (fun z => infDist (g z) Uᶜ) C :=
      (continuous_infDist_pt _).comp_continuousOn hgc
    obtain ⟨m, hm, hmC⟩ : ∃ m > 0, ∀ z ∈ C0, m ≤ infDist (g z) Uᶜ := by
      rcases C0.eq_empty_or_nonempty with he | he
      · exact ⟨1, one_pos, fun z hz => by rw [he] at hz; exact hz.elim⟩
      · obtain ⟨z, hz, hmin⟩ := hC0c.exists_isMinOn he (hic.mono hC0C)
        exact ⟨_, hpos z hz, fun w hw => hmin hw⟩
    obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.1
      (hCc.uniformContinuousOn_of_continuous hic) (m / 2) (half_pos hm)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min hδ (half_pos hm))
    refine ⟨k, fun p hp hpk => ?_⟩
    have hp' := hbC hp
    rw [← hgH _ (box_sub x n hp)]
    set w : ℂ := ((rpt p).re : ℂ) with hw
    have hwC : w ∈ C0 := Complex.mem_reProdIm.2 ⟨by simpa [hw] using ⟨hp.1.1.le, hp.1.2.le⟩, by simp [hw]⟩
    have hdw : dist (rpt p) w < δ := by
      have : rpt p - w = ((rpt p).im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hw]
      rw [dist_eq_norm, this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hp.2.1.le]
      exact hpk.trans (hk.trans_le (min_le_left _ _))
    have h5 := hd _ hp' _ (hC0C hwC) hdw
    rw [Real.dist_eq] at h5
    have h6 := hmC w hwC
    have h7 := hk.trans_le (min_le_right δ (m / 2))
    linarith [(abs_lt.1 h5).1]

/-- The infimum of the rational points where the test holds. -/
def xinf (U : Set ℂ) (Φ : ℂ → ℂ) : EReal :=
  ⨅ x : ℚ, if Ext U Φ (x : ℝ) then ((x : ℝ) : EReal) else ⊤

theorem xinf_le {U : Set ℂ} {Φ : ℂ → ℂ} {x : ℚ} (h : Ext U Φ (x : ℝ)) :
    xinf U Φ ≤ ((x : ℝ) : EReal) := (iInf_le _ x).trans (by rw [ite_eq_left h])

theorem exists_ext {U : Set ℂ} {Φ : ℂ → ℂ} {a : EReal} (h : xinf U Φ < a) :
    ∃ x : ℚ, Ext U Φ (x : ℝ) ∧ ((x : ℝ) : EReal) < a := by
  obtain ⟨x, hx⟩ := iInf_lt_iff.1 h
  split_ifs at hx with he
  · exact ⟨x, he, hx⟩
  · exact absurd hx not_top_lt

/-- Boundary values close to the complement of `U` on the maximal ray. -/
def Touch (U : Set ℂ) (Φ : ℂ → ℂ) : Prop := ∀ j : ℕ, ∃ y : ℚ,
  xinf U Φ < ((y : ℝ) : EReal) ∧ ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m →
    infDist (Φ (((y : ℝ) : ℂ) + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * Complex.I)) Uᶜ ≤ 1 / ((j : ℝ) + 1)

section Meas
variable {α : Type*} [MeasurableSpace α] {U : Set ℂ} {Φ : α → ℂ → ℂ}

theorem measurable_ext (h : ∀ z, Measurable fun a => Φ a z) (x : ℝ) :
    Measurable fun a => Ext U (Φ a) x := by
  unfold Ext
  refine Measurable.forall fun n => Measurable.and ?_ ?_
  · refine Measurable.forall fun j => Measurable.exists fun k => Measurable.forall fun p =>
      Measurable.forall fun q => measurable_const.imp (measurable_const.imp (measurable_const.imp ?_))
    exact measurableSet_setOfPred.1 (measurableSet_le ((h _).dist (h _)) measurable_const)
  · refine Measurable.exists fun k => Measurable.forall fun p =>
      measurable_const.imp (measurable_const.imp ?_)
    exact measurableSet_setOfPred.1 (measurableSet_le measurable_const (h _).infDist)

theorem measurable_xinf (h : ∀ z, Measurable fun a => Φ a z) :
    Measurable fun a => xinf U (Φ a) := by
  unfold xinf
  exact Measurable.iInf fun x => Measurable.ite (measurableSet_setOfPred.2 (measurable_ext h _))
    measurable_const measurable_const

theorem measurable_touch (h : ∀ z, Measurable fun a => Φ a z) :
    Measurable fun a => Touch U (Φ a) := by
  unfold Touch
  refine Measurable.forall fun j => Measurable.exists fun y => Measurable.and
    (measurableSet_setOfPred.1 (measurableSet_lt (measurable_xinf h) measurable_const))
    (Measurable.exists fun m0 => Measurable.forall fun m => measurable_const.imp ?_)
  exact measurableSet_setOfPred.1 (measurableSet_le (h _).infDist measurable_const)

end Meas
end CriticalFK.P1132
