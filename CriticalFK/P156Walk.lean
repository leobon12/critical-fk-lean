import CriticalFK.F04PairMarkov
import CriticalFK.F04BoundaryPolarity
import CriticalFK.F04ExitMeasurability
import CriticalFK.P156Kernel
import MoT.S32L4H

/-! One step of the raw Cauchy pair after a fixed time, and the event that the
translated path stays away from the axes. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P156
open F04

variable {P : Measure CadlagPath}

/-- Values up to time `t`. -/
def past (t : ℝ≥0) (w : CadlagPath) : Iic t → ℝ × ℝ := fun s => w.val s

lemma measurable_val (t : ℝ≥0) : Measurable fun w : CadlagPath => w.val t :=
  (measurable_pi_apply t).comp measurable_subtype_coe

lemma measurable_past (t : ℝ≥0) : Measurable (past t) := Measurable.of_eval fun s => measurable_val s

theorem step_law (hP : IsCauchyPairLaw P) (t δ : ℝ≥0) :
    P.map (fun w => (past t w, w.val (t + δ) - w.val t)) = (P.map (past t)).prod (mu2 δ) := by
  have := hP.1
  have hm : Measurable fun w : CadlagPath => w.val (t + δ) - w.val t :=
    (measurable_val _).sub (measurable_val _)
  have h := (Markov.raw_past_future hP t).comp measurable_id (measurable_pi_apply δ)
  have h2 := (indepFun_iff_map_prod_eq_prod_map_map (measurable_past t).aemeasurable
    hm.aemeasurable).1 h
  have h3 := (raw_pair_increment hP (le_self_add : t ≤ t + δ)).map_eq
  rw [add_tsub_cancel_left] at h3
  rw [h2, h3]

theorem step_lint (hP : IsCauchyPairLaw P) (t δ : ℝ≥0) {F : (Iic t → ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ w, F (past t w, w.val (t + δ) - w.val t) ∂P =
      ∫⁻ w, ∫⁻ ξ, F (past t w, ξ) ∂mu2 δ ∂P := by
  have := hP.1
  have hm : Measurable fun w : CadlagPath => w.val (t + δ) - w.val t :=
    (measurable_val _).sub (measurable_val _)
  rw [← lintegral_map hF ((measurable_past t).prodMk hm), step_law hP,
    lintegral_prod _ hF.aemeasurable, lintegral_map hF.lintegral_prod_right' (measurable_past t)]

theorem step_int (hP : IsCauchyPairLaw P) (t δ : ℝ≥0) {F : (Iic t → ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) :
    ∫ w, F (past t w, w.val (t + δ) - w.val t) ∂P =
      ∫ w, ∫ ξ, F (past t w, ξ) ∂mu2 δ ∂P := by
  have := hP.1
  have hm : Measurable fun w : CadlagPath => w.val (t + δ) - w.val t :=
    (measurable_val _).sub (measurable_val _)
  have : IsProbabilityMeasure (P.map (past t)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_past t).aemeasurable).2 inferInstance
  rw [← integral_map (f := F) ((measurable_past t).prodMk hm).aemeasurable hF.aestronglyMeasurable,
    step_law hP, integral_prod _ (.of_bound hF.aestronglyMeasurable C (.of_forall hC)),
    integral_map (measurable_past t).aemeasurable]
  exact (StronglyMeasurable.integral_prod_right' hF.stronglyMeasurable).aestronglyMeasurable

lemma start_zero (hP : IsCauchyPairLaw P) : ∀ᵐ w ∂P, w.val 0 = 0 := by
  filter_upwards [hP.2.1.zero, hP.2.2.1.zero] with w h1 h2
  exact Prod.ext h1 h2

/-! ### Staying in a closed set -/

/-- A fixed dense sequence of times. -/
def Dn (n : ℕ) : ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0 n

lemma exists_Dn {a b : ℝ≥0} (h : a < b) : ∃ n, a < Dn n ∧ Dn n < b := by
  obtain ⟨_, ⟨n, rfl⟩, h1, h2⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_between h
  exact ⟨n, h1, h2⟩

lemma stays_iff {B : Set (ℝ × ℝ)} (hB : IsClosed B) (z : ℝ × ℝ) (w : CadlagPath) (s : ℝ≥0) :
    (∀ r ≤ s, z + w.val r ∈ B) ↔ ∀ n, z + w.val (min (Dn n) s) ∈ B := by
  refine ⟨fun h n => h _ (min_le_right _ _), fun h r hr => ?_⟩
  rcases hr.eq_or_lt with rfl | hr
  · obtain ⟨n, hn, -⟩ := exists_Dn (lt_add_one r)
    simpa [min_eq_right hn.le] using h n
  · by_contra hc
    have h1 : ∀ᶠ x in 𝓝[>] r, z + w.val x ∉ B :=
      ((w.2.isRightContinuous r).const_add z).tendsto.eventually (hB.isOpen_compl.mem_nhds hc)
    obtain ⟨b, hb, hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
    obtain ⟨n, hn, hn'⟩ := exists_Dn (lt_min hb hr)
    have := h n
    rw [min_eq_left (hn'.le.trans (min_le_right _ _))] at this
    exact hb' ⟨hn, hn'.trans_le (min_le_left _ _)⟩ this

lemma measurableSet_stays {B : Set (ℝ × ℝ)} (hB : IsClosed B) (z : ℝ × ℝ) :
    MeasurableSet {p : CadlagPath × ℝ≥0 | ∀ r ≤ p.2, z + p.1.val r ∈ B} := by
  simp only [stays_iff hB, ofPred_forall]
  refine .iInter fun n => ?_
  have : Measurable fun p : CadlagPath × ℝ≥0 => z + p.1.val (min (Dn n) p.2) :=
    measurable_const.add (measurable_cadlag_evaluation.comp
      (measurable_fst.prodMk (measurable_const.min measurable_snd)))
  exact this hB.measurableSet

/-- Almost surely, survival is staying away from the axes by some margin. -/
theorem alive_iff (hP : IsCauchyPairLaw P) {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) :
    ∀ᵐ w ∂P, ∀ s : ℝ≥0, (s : ℝ≥0∞) < quadrantExit (translatedPath z w) ↔
      ∃ j : ℕ, ∀ r ≤ s, 2 * (1 / ((j : ℝ) + 1)) ≤ z.1 + (w.val r).1 ∧
        2 * (1 / ((j : ℝ) + 1)) ≤ z.2 + (w.val r).2 := by
  filter_upwards [Boundary.raw_axes_avoided hP hz] with w hw s
  constructor
  · intro h
    obtain ⟨ε, hε, he⟩ := hw.2 s
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨j, fun r hr => ?_⟩
    have hp : translatedPath z w r ∈ positiveQuadrant :=
      mem_quadrant_before_exit ((ENNReal.coe_le_coe.2 hr).trans_lt h)
    have hp1 : 0 < z.1 + (w.val r).1 := hp.1
    have hp2 : 0 < z.2 + (w.val r).2 := hp.2
    have := he r hr
    rw [abs_of_pos hp1, abs_of_pos hp2] at this
    constructor <;> linarith [this.1, this.2]
  · rintro ⟨j, hj⟩
    have hj0 : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    -- right continuity at `s`
    have ho : IsOpen positiveQuadrant := (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const continuous_snd)
    have hs : z + w.val s ∈ positiveQuadrant :=
      ⟨by have := (hj s le_rfl).1; change 0 < z.1 + (w.val s).1; linarith,
       by have := (hj s le_rfl).2; change 0 < z.2 + (w.val s).2; linarith⟩
    have h1 : ∀ᶠ x in 𝓝[>] s, z + w.val x ∈ positiveQuadrant :=
      ((w.2.isRightContinuous s).const_add z).tendsto.eventually (ho.mem_nhds hs)
    obtain ⟨b, hb, hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
    refine (ENNReal.coe_lt_coe.2 hb).trans_le ?_
    refine le_iInf fun t => ?_
    refine ENNReal.coe_le_coe.2 (not_lt.1 fun ht => t.2 ?_)
    rcases lt_or_ge s t.1 with h | h
    · exact hb' ⟨h, ht⟩
    · have := hj t.1 h
      exact ⟨by change 0 < z.1 + (w.val t.1).1; linarith, by change 0 < z.2 + (w.val t.1).2; linarith⟩

/-! ### Grids -/

/-- Riemann sums as integrals of step functions. -/
lemma grid_sum {δ : ℝ} (hδ : 0 < δ) (g : ℕ → ℝ) (N : ℕ) :
    IntervalIntegrable (fun s => g ⌊s / δ⌋₊) volume 0 (N * δ) ∧
      ∫ s in (0 : ℝ)..N * δ, g ⌊s / δ⌋₊ = δ * ∑ k ∈ Finset.range N, g k := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hle : (N : ℝ) * δ ≤ (N + 1 : ℕ) * δ := by push_cast; nlinarith
    have he : EqOn (fun s => g ⌊s / δ⌋₊) (fun _ => g N) (Ioo (N * δ) ((N + 1 : ℕ) * δ)) := by
      intro s hs
      have h1 : (N : ℝ) ≤ s / δ := (le_div_iff₀ hδ).2 hs.1.le
      have h2 : s / δ < N + 1 := (div_lt_iff₀ hδ).2 (by simpa using hs.2)
      have : ⌊s / δ⌋₊ = N := (Nat.floor_eq_iff ((Nat.cast_nonneg N).trans h1)).2 ⟨h1, h2⟩
      simp only [this]
    have hi : IntervalIntegrable (fun s => g ⌊s / δ⌋₊) volume (N * δ) ((N + 1 : ℕ) * δ) := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hle]
      exact (integrableOn_const (by simp)).congr_fun he.symm measurableSet_Ioo
    refine ⟨ih.1.trans hi, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals ih.1 hi, ih.2, Finset.sum_range_succ,
      intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo he, setIntegral_const]
    have : (volume.real (Ioo ((N : ℝ) * δ) ((N + 1 : ℕ) * δ))) = δ := by
      rw [Real.volume_real_Ioo_of_le hle]; push_cast; ring
    rw [this, smul_eq_mul]; ring

/-- The mesh `T / (n+1)`. -/
def mesh (T : ℝ≥0) (n : ℕ) : ℝ≥0 := T / (n + 1)

lemma mesh_pos {T : ℝ≥0} (hT : 0 < T) (n : ℕ) : 0 < mesh T n := by unfold mesh; positivity

lemma mesh_mul (T : ℝ≥0) (n : ℕ) : ((n + 1 : ℕ) : ℝ) * mesh T n = T := by
  unfold mesh; push_cast; field_simp

lemma mesh_zero (T : ℝ≥0) : Tendsto (mesh T) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (T : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (T : ℝ)
  rw [← NNReal.tendsto_coe]
  refine h.congr fun n => ?_
  unfold mesh; push_cast; ring

/-- Last grid point before `s`. -/
def gp (δ : ℝ≥0) (s : ℝ) : ℝ≥0 := ⌊s / δ⌋₊ * δ

lemma gp_le {δ : ℝ≥0} (hδ : 0 < δ) {s : ℝ} (hs : 0 ≤ s) : (gp δ s : ℝ) ≤ s := by
  have hd : (0 : ℝ) < δ := hδ
  have := Nat.floor_le (div_nonneg hs hd.le)
  unfold gp; push_cast; rwa [le_div_iff₀ hd] at this

lemma gp_gt {δ : ℝ≥0} (hδ : 0 < δ) (s : ℝ) : s - δ < gp δ s := by
  have hd : (0 : ℝ) < δ := hδ
  have := Nat.lt_floor_add_one (s / δ)
  rw [div_lt_iff₀ hd] at this
  unfold gp; push_cast; linarith

lemma gp_tendsto {δ : ℕ → ℝ≥0} (hδ : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0)) {s : ℝ}
    (hs : 0 ≤ s) : Tendsto (fun n => gp (δ n) s) atTop (𝓝[≤] s.toNNReal) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n => ?_⟩
  · rw [← NNReal.tendsto_coe, Real.coe_toNNReal s hs]
    have h : Tendsto (fun n => s - (δ n : ℝ)) atTop (𝓝 s) := by
      simpa using (NNReal.tendsto_coe.2 hδ0).const_sub s
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
      (fun n => (gp_gt (hδ n) s).le) fun n => gp_le (hδ n) hs
  · exact NNReal.coe_le_coe.1 (by rw [Real.coe_toNNReal s hs]; exact gp_le (hδ n) hs)

/-- Along the grid the path converges at every continuity point. -/
lemma path_gp {δ : ℕ → ℝ≥0} (hδ : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0)) (w : CadlagPath) :
    ∀ᵐ s : ℝ, 0 < s → Tendsto (fun n => w.val (gp (δ n) s)) atTop (𝓝 (w.val s.toNNReal)) := by
  have hc : {t : ℝ≥0 | Function.leftLim w.val t ≠ w.val t}.Countable := by
    have h1 := MoT.S32L4.countable_jumps (w.2.continuous_comp continuous_fst)
    have h2 := MoT.S32L4.countable_jumps (w.2.continuous_comp continuous_snd)
    refine (h1.union h2).mono fun t ht => ?_
    by_contra hn
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hn
    refine ht ?_
    rcases eq_or_ne t 0 with rfl | h0
    · exact leftLim_eq_of_eq_bot _ (by simp)
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 h0⟩
    have hl := w.2.tendsto_nhdsLT_leftLim t
    have a1 := tendsto_nhds_unique ((continuous_fst.tendsto _).comp hl)
      ((w.2.continuous_comp continuous_fst).tendsto_nhdsLT_leftLim t)
    have a2 := tendsto_nhds_unique ((continuous_snd.tendsto _).comp hl)
      ((w.2.continuous_comp continuous_snd).tendsto_nhdsLT_leftLim t)
    exact Prod.ext (a1.trans hn.1) (a2.trans hn.2)
  have hc' : ({t : ℝ≥0 | Function.leftLim w.val t ≠ w.val t}.image ((↑) : ℝ≥0 → ℝ)).Countable :=
    hc.image _
  filter_upwards [hc'.ae_notMem volume] with s hs hs0
  have h1 : Function.leftLim w.val s.toNNReal = w.val s.toNNReal := by
    by_contra h
    exact hs ⟨s.toNNReal, h, Real.coe_toNNReal s hs0.le⟩
  have h2 : ContinuousWithinAt w.val (Iic s.toNNReal) s.toNNReal := by
    rw [← continuousWithinAt_Iio_iff_Iic]
    have := w.2.tendsto_nhdsLT_leftLim s.toNNReal
    rwa [h1] at this
  exact h2.tendsto.comp (gp_tendsto hδ hδ0 hs0.le)

end CriticalFK.P156
