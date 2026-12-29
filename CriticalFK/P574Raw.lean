import CriticalFK.P574Tape
import CriticalFK.P574Tight
import CriticalFK.P574Cuts
import CriticalFK.P162
import CriticalFK.P73Proofs
import CriticalFK.F04StandardBorel

/-! The windows of the raw walk at large units are uniformly tight, wherever they start. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P574
open S08

lemma raw_eq : rawSequenceLaw = raw := P162.rawSequence_eq_infinitePi (P161.E5_1_of P73.E3_3_of)

/-! ### The path space is standard Borel -/

def pathEquiv : VectorPath ≃ᵐ F04.CadlagPath where
  toFun x := ⟨fun t => (x t 0, x t 1),
    x.cadlag.continuous_comp (f := x.toFun) (g := fun v : EuclideanSpace ℝ (Fin 2) => (v 0, v 1))
      (by fun_prop)⟩
  invFun w := ⟨fun t => WithLp.toLp 2 ![(w.val t).1, (w.val t).2],
    w.property.continuous_comp (g := fun v : ℝ × ℝ => WithLp.toLp 2 ![v.1, v.2]) (by fun_prop)⟩
  left_inv x := by
    refine path_ext fun t => ?_
    ext i
    fin_cases i <;> rfl
  right_inv w := Subtype.ext (funext fun t => rfl)
  measurable_toFun := by
    refine Measurable.subtype_mk (measurable_pi_iff.mpr fun t => ?_)
    exact (show Continuous fun v : EuclideanSpace ℝ (Fin 2) => (v 0, v 1) by fun_prop).measurable.comp
      (GMCTilings.CadlagPath.measurable_eval t)
  measurable_invFun := by
    refine GMCTilings.CadlagPath.measurable_of_forall_eval fun t => ?_
    exact (show Continuous fun v : ℝ × ℝ => (WithLp.toLp 2 ![v.1, v.2] : EuclideanSpace ℝ (Fin 2))
      by fun_prop).measurable.comp ((measurable_pi_apply t).comp measurable_subtype_coe)

instance path_standard : StandardBorelSpace VectorPath := F04.PathSpace.standardBorel_equiv pathEquiv
instance path_metrizable : TopologicalSpace.MetrizableSpace VectorPath := by
  have : T2Space VectorPath := inferInstance
  exact TopologicalSpace.metrizableSpace_of_t3_secondCountable VectorPath

lemma path_tight (μ : Measure VectorPath) [IsFiniteMeasure μ] : IsTightMeasureSet {μ} :=
  tight_singleton μ

/-! ### Windows of an integer walk -/

def moveCoord (m : RawMove) (a : Fin 2) : ℤ :=
  if m.1 = (if a = 0 then .left else .right) then m.2 else 0

def walk (x : ℕ → RawMove) (k : ℕ) (a : Fin 2) : ℤ := ∑ i ∈ Finset.range k, moveCoord (x i) a

/-- The increments after index `st`, in the units `r`, `P`. -/
def win (r P : ℝ) (st : ℕ) (x : ℕ → RawMove) : VectorPath :=
  GMCTilings.stepPath (Real.toNNReal (1 / r)) fun k =>
    WithLp.toLp 2 fun a : Fin 2 => ((walk x (st+k) a - walk x st a : ℤ) : ℝ) / P

lemma walk_shift (x : ℕ → RawMove) (st k : ℕ) (a : Fin 2) :
    walk x (st+k) a - walk x st a = walk (fun i => x (st+i)) k a := by
  unfold walk
  rw [Finset.sum_range_add]
  ring

lemma win_shift (r P : ℝ) (st : ℕ) (x : ℕ → RawMove) :
    win r P st x = win r P 0 (fun i => x (st+i)) := by
  unfold win
  congr 1
  funext k
  congr 1
  funext a
  rw [walk_shift, Nat.zero_add]
  simp [walk]

lemma measurable_win (r P : ℝ) (st : ℕ) : Measurable (win r P st) := by
  apply (GMCTilings.CadlagPath.measurable_stepPath _).comp
  refine measurable_pi_iff.mpr fun k => ?_
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun a => ?_)
  have hw : ∀ k, Measurable (fun x : ℕ → RawMove => walk x k a) := fun k =>
    Finset.measurable_sum _ fun i _ =>
      (measurable_of_countable (fun m : RawMove => moveCoord m a)).comp (measurable_pi_apply i)
  exact ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp ((hw _).sub (hw _))).div_const P

/-- Number of steps which a cut window reads. -/
def span (r : ℝ) (κ : ℕ) : ℕ := ⌊((κ:ℝ)+1) * r⌋₊

lemma cut_win_dep (r P : ℝ) (hr : 0 < r) (st κ : ℕ) {x y : ℕ → RawMove}
    (h : ∀ i, st ≤ i → i < st + span r κ → x i = y i) :
    cut κ (win r P st x) = cut κ (win r P st y) := by
  refine path_ext fun t => ?_
  rw [cut_apply, cut_apply]
  by_cases ht : (t : ℝ) ≤ κ + 1
  · congr 1
    have h0 : 0 < Real.toNNReal (1/r) := Real.toNNReal_pos.mpr (by positivity)
    have he : ∀ z : ℕ → RawMove, win r P st z t = WithLp.toLp 2 fun a : Fin 2 =>
        ((walk z (st + ⌊t / Real.toNNReal (1/r)⌋₊) a - walk z st a : ℤ) : ℝ) / P := fun z => by
      simp only [win, GMCTilings.stepPath, h0, dite_true]
      rfl
    rw [he, he]
    congr 1
    funext a
    rw [walk_shift, walk_shift]
    congr 2
    refine Finset.sum_congr rfl fun i hi => ?_
    change moveCoord (x (st+i)) a = moveCoord (y (st+i)) a
    rw [h (st+i) (Nat.le_add_right _ _)]
    have h1 : ⌊t / Real.toNNReal (1/r)⌋₊ ≤ span r κ := by
      refine Nat.le_floor ?_
      refine (Nat.floor_le (by positivity) |> NNReal.coe_le_coe.mpr).trans ?_
      rw [NNReal.coe_div, Real.coe_toNNReal _ (by positivity), div_div_eq_mul_div, div_one]
      exact mul_le_mul_of_nonneg_right ht hr.le
    have := Finset.mem_range.mp hi
    omega
  · rw [GMCTilings.cutoff_eq_zero (k := κ) (t := t) (le_of_not_ge ht), zero_smul, zero_smul]

/-! ### The Cauchy limit gives tightness -/

theorem tight_of_tendsto' {X ι : Type*} [TopologicalSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] [MeasurableSpace X]
    [BorelSpace X] [Countable ι] (μ : ι → ProbabilityMeasure X) (ν : ProbabilityMeasure X)
    (h : Tendsto μ cofinite (𝓝 ν))
    (hs : ∀ i, IsTightMeasureSet {(μ i : Measure X)}) (hν : IsTightMeasureSet {(ν : Measure X)}) :
    IsTightMeasureSet (range fun i => (μ i : Measure X)) := by
  let _ : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  exact tight_of_tendsto μ ν h hs hν

lemma walk_rawVector (x : ℕ → RawMove) (k : ℕ) :
    ((∑ i ∈ Finset.range k, rawVector (x i)).1 = (walk x k 0 : ℝ)) ∧
    ((∑ i ∈ Finset.range k, rawVector (x i)).2 = (walk x k 1 : ℝ)) := by
  induction k with
  | zero => simp [walk]
  | succ k ih =>
    have hw : ∀ a, walk x (k+1) a = walk x k a + moveCoord (x k) a := fun a =>
      Finset.sum_range_succ _ _
    rw [Finset.sum_range_succ, Prod.fst_add, Prod.snd_add, ih.1, ih.2, hw, hw]
    rcases x k with ⟨s,m⟩
    cases s <;> simp [rawVector, moveCoord]

lemma win_scale {r P Q : ℝ} (hQ : Q ≠ 0) (hr : F05.peelingTime Q = r) (κ : ℕ) (x : ℕ → RawMove) :
    cut κ (win r P 0 x) = scal κ (Q / P) (rawSequencePath Q (0,0) x) := by
  refine path_ext fun t => ?_
  rw [scal_apply, scal_apply, one_mul, mul_comm (Q/P), mul_smul]
  congr 1
  have hp : ∀ k, (WithLp.toLp 2 fun a : Fin 2 => ((walk x (0+k) a - walk x 0 a : ℤ) : ℝ) / P) =
      (Q/P) • (WithLp.toLp 2 ![(0:ℝ) + (∑ i ∈ Finset.range k, rawVector (x i)).1 / Q,
        0 + (∑ i ∈ Finset.range k, rawVector (x i)).2 / Q] : EuclideanSpace ℝ (Fin 2)) := by
    intro k
    rw [(walk_rawVector x k).1, (walk_rawVector x k).2]
    ext a
    fin_cases a <;> simp [walk] <;> field_simp
  simp only [win, rawSequencePath, hr, GMCTilings.stepPath]
  split_ifs with h0
  · exact hp _
  · exact hp 0

lemma law_tendsto : ∃ ν : ProbabilityMeasure VectorPath, ∀ G : ℝ → ProbabilityMeasure VectorPath,
    (∀ p, (G p : Measure VectorPath) = raw.map (rawSequencePath p (0,0))) →
    Tendsto G atTop (𝓝 ν) := by
  have h5 := P162.L5_10e_of P73.E3_3_of
  have hν : IsProbabilityMeasure (rawLimitLaw (0,0)) := P162.rawLimit_probability _
  let ν : ProbabilityMeasure VectorPath := ⟨rawLimitLaw (0,0),hν⟩
  refine ⟨ν, fun G hG => tendsto_of_seq_tendsto fun u hu => ?_⟩
  let u' : ℕ → ℝ := fun n => if 1 < u n then u n else 2
  have hu' : u' =ᶠ[atTop] u := by
    filter_upwards [hu.eventually_gt_atTop 1] with n hn
    simp [u', hn]
  have h1 : ∀ n, 1 < u' n := fun n => by
    by_cases h : 1 < u n
    · simpa only [u', h, ite_true] using h
    · simp only [u', h, ite_false]; norm_num
  have hw := h5.2.2.2.2.1 u' h1 ((tendsto_congr' hu').mpr hu) (fun _ => (0,0)) (0,0)
    tendsto_const_nhds
  have ht : Tendsto (G ∘ u') atTop (𝓝 ν) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have h := hw.2.2 f
    simp only [raw_eq] at h
    have e : ∀ i, ((G ∘ u') i : Measure VectorPath) = raw.map (rawSequencePath (u' i) (0,0)) :=
      fun i => hG _
    simp only [e]
    exact h
  exact ht.congr' (hu'.mono fun n hn => congrArg G hn)

lemma peeling_inverse {r : ℝ} (hr : 100 ≤ r) : ∃ Q : ℝ, F05.peelingTime Q = r ∧ r / 5 ≤ Q ∧
    Q / ((2 / Real.pi^2) * r * Real.log r) ∈ Icc (1/2 : ℝ) 2 := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  have hpp : 0 < Real.pi := by linarith
  have h9 : 9 < Real.pi^2 := by nlinarith
  have h10 : Real.pi^2 < 10 := by nlinarith
  have hc : ContinuousOn F05.peelingTime (Ici 3) := by
    unfold F05.peelingTime
    refine ContinuousOn.div (by fun_prop) (Real.continuousOn_log.mono fun x hx => ?_) fun x hx => ?_
    · have : (3:ℝ) ≤ x := hx
      exact (by linarith : (0:ℝ) < x).ne'
    · have : (3:ℝ) ≤ x := hx
      exact (Real.log_pos (by linarith)).ne'
  have hlog3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have h3 : F05.peelingTime 3 ≤ r := by
    unfold F05.peelingTime
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hbig : r ≤ F05.peelingTime (r^2) := by
    unfold F05.peelingTime
    rw [Real.log_pow, le_div_iff₀ (by have := Real.log_pos (by linarith : (1:ℝ) < r); push_cast; positivity)]
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < r)
    push_cast
    nlinarith
  obtain ⟨Q,hQ,hQr⟩ := intermediate_value_Icc (by nlinarith : (3:ℝ) ≤ r^2)
    (hc.mono Icc_subset_Ici_self) ⟨h3,hbig⟩
  have hQ3 : 3 ≤ Q := hQ.1
  have hL1 : 1 < Real.log Q := hlog3.trans_le (Real.log_le_log (by norm_num) hQ3)
  have hr' : r * Real.log Q = Real.pi^2 / 2 * Q := by
    rw [← hQr, F05.peelingTime, div_mul_cancel₀ _ (by linarith)]
  have hQ5 : r / 5 ≤ Q := by nlinarith
  refine ⟨Q,hQr,hQ5,?_⟩
  have hlr : 0 < Real.log r := Real.log_pos (by linarith)
  have he : Real.log r = Real.log (Real.pi^2/2) + Real.log Q - Real.log (Real.log Q) := by
    have : r = Real.pi^2/2 * Q / Real.log Q := hQr.symm
    rw [this, Real.log_div (by positivity) (by linarith), Real.log_mul (by positivity) (by linarith)]
  have hratio : Q / ((2 / Real.pi^2) * r * Real.log r) = Real.log Q / Real.log r := by
    rw [div_eq_div_iff (by positivity) hlr.ne']
    have : 2 / Real.pi^2 * r * Real.log r * Real.log Q =
        2 / Real.pi^2 * (r * Real.log Q) * Real.log r := by ring
    rw [mul_comm (Real.log Q), this, hr']
    field_simp
  have hll0 : 0 < Real.log (Real.log Q) := Real.log_pos hL1
  have hll : Real.log (Real.log Q) ≤ Real.log Q / 2 := by
    have h2 : Real.log (Real.log Q) = Real.log (Real.log Q / 2) + Real.log 2 := by
      rw [← Real.log_mul (by linarith) (by norm_num)]; congr 1; ring
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log Q / 2)
    linarith [Real.log_two_lt_d9]
  have hcp : 0 < Real.log (Real.pi^2/2) := Real.log_pos (by linarith)
  have hc5 : Real.log (Real.pi^2/2) ≤ Real.log Q := Real.log_le_log (by positivity) (by linarith)
  rw [hratio]
  constructor
  · rw [le_div_iff₀ hlr]; linarith
  · rw [div_le_iff₀ hlr]; linarith

/-- Uniform tightness of the cut raw windows along any countable family of units
which tends to infinity. -/
theorem raw_windows_tight {ι : Type*} [Countable ι] (r : ι → ℝ) (hr : Tendsto r cofinite atTop)
    (κ : ℕ) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ L : Set VectorPath, IsCompact L ∧ ∀ᶠ i in cofinite, ∀ st : ℕ,
      raw {x | cut κ (win (r i) ((2 / Real.pi^2) * r i * Real.log (r i)) st x) ∉ L} ≤ δ := by
  let G : ℝ → ProbabilityMeasure VectorPath := fun p => ⟨raw.map (rawSequencePath p (0,0)),
    (Measure.isProbabilityMeasure_map_iff (P162.measurable_rawSequencePath p _).aemeasurable).2
      inferInstance⟩
  obtain ⟨ν,hν⟩ := law_tendsto
  let Q : ι → ℝ := fun i => if h : 100 ≤ r i then (peeling_inverse h).choose else r i
  have hQ : Tendsto Q cofinite atTop := by
    refine tendsto_atTop_mono' _ ?_ (hr.atTop_div_const (by norm_num : (0:ℝ) < 5))
    filter_upwards [hr.eventually_ge_atTop 100] with i hi
    simp only [Q, hi, dite_true]
    exact (peeling_inverse hi).choose_spec.2.1
  have ht : IsTightMeasureSet (range fun i => (G (Q i) : Measure VectorPath)) := by
    refine tight_of_tendsto' (fun i => G (Q i)) ν ((hν G fun p => rfl).comp hQ)
      (fun i => path_tight _) (path_tight _)
  obtain ⟨K,hK,hKm⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht δ hδ
  refine ⟨(fun p : ℝ × VectorPath => scal κ p.1 p.2) '' (Icc (1/2) 2 ×ˢ K),
    (isCompact_Icc.prod hK).image (continuous_scal κ), ?_⟩
  filter_upwards [hr.eventually_ge_atTop 100] with i hi st
  have hs := (peeling_inverse hi).choose_spec
  have hQi : Q i = (peeling_inverse hi).choose := by simp only [Q, hi, dite_true]
  rw [← hQi] at hs
  have hQ0 : Q i ≠ 0 := by linarith [hs.2.1]
  set P := (2 / Real.pi^2) * r i * Real.log (r i) with hP
  have hsub : {x | cut κ (win (r i) P st x) ∉
      (fun p : ℝ × VectorPath => scal κ p.1 p.2) '' (Icc (1/2) 2 ×ˢ K)} ⊆
      (fun x : ℕ → RawMove => fun j => x (st+j)) ⁻¹'
        (rawSequencePath (Q i) (0,0) ⁻¹' Kᶜ) := by
    intro x hx hxK
    refine hx ⟨(Q i / P, rawSequencePath (Q i) (0,0) fun j => x (st+j)),⟨hs.2.2,hxK⟩,?_⟩
    rw [win_shift, win_scale hQ0 hs.1]
  refine (measure_mono hsub).trans ?_
  have hmK : MeasurableSet (rawSequencePath (Q i) (0,0) ⁻¹' Kᶜ) :=
    P162.measurable_rawSequencePath _ _ hK.measurableSet.compl
  rw [← Measure.map_apply (measurable_pi_iff.mpr fun j => measurable_pi_apply _) hmK,
    iid_comp rho (f := fun j => st+j) (add_right_injective st),
    ← Measure.map_apply (P162.measurable_rawSequencePath _ _) hK.measurableSet.compl]
  exact hKm _ ⟨i,rfl⟩

end CriticalFK.P574
