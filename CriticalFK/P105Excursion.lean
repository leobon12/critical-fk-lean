import CriticalFK.P105BesselScale

/-! P105: excursions of a path, their labels, and what a change of scale does to them. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace CriticalFK.P105
open CriticalFK.S05

theorem same_symm {w : RadialPath} {s t : ℝ≥0} (h : sameExcursion w s t) : sameExcursion w t s := by
  unfold sameExcursion at *
  rwa [min_comm, max_comm]

theorem same_trans {w : RadialPath} {s t u : ℝ≥0} (h : sameExcursion w s t) (h' : sameExcursion w t u) : sameExcursion w s u := by
  intro v hv
  by_cases h1 : v ∈ Icc (min s t) (max s t)
  · exact h v h1
  · refine h' v ⟨?_, ?_⟩
    · rcases le_total s u with a | a <;> rcases le_total s t with b | b <;> rcases le_total t u with c | c <;>
        simp_all <;> first | exact hv.1.trans' (by assumption) | order
    · rcases le_total s u with a | a <;> rcases le_total s t with b | b <;> rcases le_total t u with c | c <;>
        simp_all <;> first | exact hv.2.trans (by assumption) | order

theorem same_pos {w : RadialPath} {s t : ℝ≥0} (h : sameExcursion w s t) : 0 < w s ∧ 0 < w t :=
  ⟨h s ⟨min_le_left _ _, le_max_left _ _⟩, h t ⟨min_le_right _ _, le_max_right _ _⟩⟩

theorem same_refl {w : RadialPath} {t : ℝ≥0} (h : 0 < w t) : sameExcursion w t t := fun u hu => by
  rw [min_self, max_self, Icc_self] at hu
  rwa [mem_singleton_iff.1 hu]

theorem rational_dense : DenseRange rationalTime := by
  have h1 : DenseRange fun q : ℚ => Real.toNNReal (q : ℝ) := by
    have h2 : DenseRange (Real.toNNReal ∘ ((↑) : ℚ → ℝ)) :=
      (show Function.Surjective Real.toNNReal from fun x => ⟨x, Real.toNNReal_coe⟩).denseRange.comp Rat.denseRange_cast continuous_real_toNNReal
    exact h2
  refine h1.mono ?_
  rintro _ ⟨q, rfl⟩
  exact ⟨Encodable.encode q, by simp [rationalTime]⟩

theorem exists_label {w : RadialPath} {t : ℝ≥0} (h : 0 < w t) : ∃ n, sameExcursion w (rationalTime n) t := by
  have ho : IsOpen {s | 0 < w s} := isOpen_lt continuous_const w.continuous
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho t h
  obtain ⟨n, hn⟩ := rational_dense.exists_mem_open Metric.isOpen_ball ⟨t, Metric.mem_ball_self hε⟩
  refine ⟨n, fun u hu => hb ?_⟩
  have hc : (Metric.ball t ε).OrdConnected := by
    have e : Metric.ball t ε = ((↑) : ℝ≥0 → ℝ) ⁻¹' Metric.ball (t : ℝ) ε := rfl
    rw [e, Real.ball_eq_Ioo]
    exact ordConnected_Ioo.preimage_mono NNReal.coe_mono
  exact hc.uIcc_subset hn (Metric.mem_ball_self hε) hu

theorem label_same {w : RadialPath} {t : ℝ≥0} (h : 0 < w t) : sameExcursion w (rationalTime (excursionIndex w t)) t := by
  have h1 := exists_label h
  unfold excursionIndex
  rw [dite_eq_left h1]
  classical
  convert Nat.find_spec h1

open Classical in
/-- The least index with a property. -/
def least (p : ℕ → Prop) : ℕ := if h : ∃ n, p n then Nat.find h else 0

theorem label_congr {w : RadialPath} {s t : ℝ≥0} (h : sameExcursion w s t) : excursionIndex w s = excursionIndex w t := by
  have e : ∀ n, sameExcursion w (rationalTime n) s = sameExcursion w (rationalTime n) t :=
    fun n => propext ⟨fun h1 => same_trans h1 h, fun h1 => same_trans h1 (same_symm h)⟩
  exact congrArg least (funext e)

/-- The labels in use. -/
def labels (w : RadialPath) : Set ℕ := {n | 0 < w (rationalTime n) ∧ excursionIndex w (rationalTime n) = n}

theorem label_mem {w : RadialPath} {t : ℝ≥0} (h : 0 < w t) : excursionIndex w t ∈ labels w :=
  ⟨(same_pos (label_same h)).1, label_congr (label_same h)⟩

/-! ### Measurability -/

theorem meas_same (s t : ℝ≥0) : MeasurableSet {w : RadialPath | sameExcursion w s t} := by
  have : IsOpen {w : RadialPath | MapsTo w (Icc (min s t) (max s t)) (Ioi 0)} :=
    ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc isOpen_Ioi
  exact this.measurableSet

theorem meas_label (t : ℝ≥0) : Measurable fun w : RadialPath => excursionIndex w t := by
  classical
  let p : RadialPath → ℕ → Prop := fun w n => sameExcursion w (rationalTime n) t ∨ ∀ m, ¬ sameExcursion w (rationalTime m) t
  have hp : ∀ w, ∃ n, p w n := fun w => by
    by_cases h : ∃ n, sameExcursion w (rationalTime n) t
    · exact ⟨h.choose, Or.inl h.choose_spec⟩
    · exact ⟨0, Or.inr (not_exists.1 h)⟩
  have e : (fun w : RadialPath => excursionIndex w t) = fun w => Nat.find (hp w) := by
    funext w
    unfold excursionIndex
    split_ifs with h
    · refine le_antisymm (Nat.find_min' h ?_) (Nat.find_min' (hp w) (Or.inl (Nat.find_spec h)))
      exact (Nat.find_spec (hp w)).resolve_right fun h1 => h1 _ h.choose_spec
    · exact ((Nat.find_eq_zero (hp w)).2 (Or.inr (not_exists.1 h))).symm
  rw [e]
  refine measurable_find hp fun k => ?_
  have e2 : {w | p w k} = {w | sameExcursion w (rationalTime k) t} ∪ ⋂ m, {w | sameExcursion w (rationalTime m) t}ᶜ := by
    ext w; simp [p]
  rw [e2]
  exact (meas_same _ _).union (MeasurableSet.iInter fun m => (meas_same _ _).compl)

theorem meas_labels (n : ℕ) : MeasurableSet {w : RadialPath | n ∈ labels w} :=
  (measurableSet_lt measurable_const (meas_eval _)).inter (measurableSet_eq_fun (meas_label _) measurable_const)

/-! ### The change of scale -/

variable {c : ℝ≥0}

theorem scale_at (c : ℝ≥0) (w : RadialPath) (t : ℝ≥0) : scaleP c⁻¹ w t = (c : ℝ)⁻¹ * w (c * t) := by
  rw [scaleP_apply, NNReal.coe_inv, div_inv_eq_mul, mul_comm t]

theorem scale_pos (hc : c ≠ 0) (w : RadialPath) (t : ℝ≥0) : 0 < scaleP c⁻¹ w t ↔ 0 < w (c * t) := by
  rw [scale_at]
  exact mul_pos_iff_of_pos_left (inv_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)))

theorem scale_same (hc : c ≠ 0) (w : RadialPath) (s t : ℝ≥0) : sameExcursion (scaleP c⁻¹ w) s t ↔ sameExcursion w (c * s) (c * t) := by
  have hc' : 0 < c := pos_iff_ne_zero.2 hc
  unfold sameExcursion
  rw [← mul_min_of_nonneg _ _ hc'.le, ← mul_max_of_nonneg _ _ hc'.le]
  constructor
  · intro h u hu
    have h1 := h (c⁻¹ * u) ⟨(le_inv_mul_iff₀ hc').2 hu.1, (inv_mul_le_iff₀ hc').2 hu.2⟩
    rwa [scale_pos hc, mul_inv_cancel_left₀ hc] at h1
  · intro h u hu
    rw [scale_pos hc]
    exact h _ ⟨mul_le_mul_right hu.1 c, mul_le_mul_right hu.2 c⟩

/-- The new sample: the path in the new scale, every excursion with its old sign. -/
def newS (c : ℝ≥0) (q : RadialPath × (ℕ → Bool) × (ℕ → Bool)) : BranchSample :=
  (scaleP c⁻¹ q.1, relabel (labels (scaleP c⁻¹ q.1)) (fun n => excursionIndex q.1 (c * rationalTime n)) q.2)

theorem newS_inj (hc : c ≠ 0) (w : RadialPath) :
    InjOn (fun n => excursionIndex w (c * rationalTime n)) (labels (scaleP c⁻¹ w)) := by
  intro n hn m hm h
  have h1 := label_same ((scale_pos hc w _).1 hn.1)
  have h2 := label_same ((scale_pos hc w _).1 hm.1)
  have h' : excursionIndex w (c * rationalTime n) = excursionIndex w (c * rationalTime m) := h
  rw [h'] at h1
  have h3 := label_congr ((scale_same hc w _ _).2 (same_trans (same_symm h1) h2))
  rwa [hn.2, hm.2] at h3

theorem meas_newS (c : ℝ≥0) : Measurable (newS c) := by
  classical
  have hs : Measurable fun q : RadialPath × (ℕ → Bool) × (ℕ → Bool) => scaleP c⁻¹ q.1 := (meas_scaleP c⁻¹).comp measurable_fst
  refine hs.prodMk (measurable_pi_iff.2 fun n => ?_)
  unfold relabel
  refine Measurable.ite (hs (meas_labels n)) ?_ ((measurable_pi_apply n).comp measurable_snd.snd)
  have h1 : Measurable fun q : (ℕ → Bool) × ℕ => q.1 q.2 := measurable_from_prod_countable_left fun m => measurable_pi_apply m
  exact h1.comp (measurable_snd.fst.prodMk ((meas_label _).comp measurable_fst))

theorem newS_law (hc : c ≠ 0) {κ : ℝ} (h : IsSquaredBessel (3 - 8 / κ) (squaredBessel (3 - 8 / κ))) :
    ((squaredBessel (3 - 8 / κ)).prod (fairSigns.prod fairSigns)).map (newS c) = branchSampleLaw κ := by
  have := h.1
  have h1 : MeasurePreserving (scaleP c⁻¹) (squaredBessel (3 - 8 / κ)) (squaredBessel (3 - 8 / κ)) :=
    ⟨meas_scaleP _, bessel_scale h (inv_pos.2 (pos_iff_ne_zero.2 hc))⟩
  exact (h1.skew_product (μc := fairSigns.prod fairSigns) (μd := fairSigns)
    (g := fun w p => relabel (labels (scaleP c⁻¹ w)) (fun n => excursionIndex w (c * rationalTime n)) p)
    (meas_newS c).snd (ae_of_all _ fun w => relabel_law (newS_inj hc w))).map_eq

theorem oldS_law {κ : ℝ} (h : IsSquaredBessel (3 - 8 / κ) (squaredBessel (3 - 8 / κ))) :
    MeasurePreserving (fun q : RadialPath × (ℕ → Bool) × (ℕ → Bool) => ((q.1, q.2.1) : BranchSample))
      ((squaredBessel (3 - 8 / κ)).prod (fairSigns.prod fairSigns)) (branchSampleLaw κ) := by
  have := h.1
  exact (MeasurePreserving.id _).prod measurePreserving_fst

/-- The gap in the new scale. -/
theorem gap_scale (hc : c ≠ 0) {q : RadialPath × (ℕ → Bool) × (ℕ → Bool)} (hq : ∀ t, 0 ≤ q.1 t) (t : ℝ≥0) :
    signedGap (newS c q) t = (√(c : ℝ))⁻¹ * signedGap (q.1, q.2.1) (c * t) := by
  have hs : Real.sqrt (scaleP c⁻¹ q.1 t) = (√(c : ℝ))⁻¹ * Real.sqrt (q.1 (c * t)) := by
    rw [scale_at, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (c : ℝ)⁻¹), Real.sqrt_inv]
  unfold signedGap
  change (if relabel (labels (scaleP c⁻¹ q.1)) (fun n => excursionIndex q.1 (c * rationalTime n)) q.2
      (excursionIndex (scaleP c⁻¹ q.1) t) = true then (1 : ℝ) else -1) * Real.sqrt (scaleP c⁻¹ q.1 t) =
    (√(c : ℝ))⁻¹ * ((if q.2.1 (excursionIndex q.1 (c * t)) = true then 1 else -1) * Real.sqrt (q.1 (c * t)))
  rw [hs]
  rcases (hq (c * t)).eq_or_lt with h0 | h0
  · simp only [← h0, Real.sqrt_zero, mul_zero]
  · have h1 := (scale_pos hc q.1 t).2 h0
    have h2 : relabel (labels (scaleP c⁻¹ q.1)) (fun n => excursionIndex q.1 (c * rationalTime n)) q.2
        (excursionIndex (scaleP c⁻¹ q.1) t) = q.2.1 (excursionIndex q.1 (c * t)) := by
      unfold relabel
      rw [ite_eq_left (label_mem h1)]
      exact congrArg q.2.1 (label_congr ((scale_same hc q.1 _ _).1 (label_same h1)))
    rw [h2]
    ring

end CriticalFK.P105
