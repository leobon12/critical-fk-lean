import CriticalFK.S05Statements5
import CriticalFK.P121Grid

/-! P114: the positive aperture clause of L4.8b from the seam equality (pp. 46-47), deterministic.
The two sides of the seam carry the SAME length, so two continuous maps which push length to
measures which agree on every arc are equal. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.P114
open CriticalFK.S05 CriticalFK.S04

/-! ## Length coordinates on a circle, in both directions -/

/-- `p` runs once around the circle by length, starting and ending at `x`. -/
structure Runs (ν : Measure ℂ) (s : ℝ) (x : ℂ) (p : ℝ → ℂ) : Prop where
  cont : Continuous p
  mem : ∀ q, p q ∈ boundaryCircle
  inj : InjOn p (Ico 0 s)
  law : (volume.restrict (Ico (0 : ℝ) s)).map p = ν
  zero : p 0 = x
  last : p s = x
  onto : p '' Icc 0 s = boundaryCircle

variable {ν : Measure ℂ} {s : ℝ} {x : ℂ}

theorem label_eq_int (hs : 0 < s) (H : CircleLength ν s) (hx : x ∈ boundaryCircle) {u v : ℝ}
    (h : boundaryLabel ν x u = boundaryLabel ν x v) : ∃ n : ℤ, u - v = n := by
  rw [← P91.label_fract ν x u, ← P91.label_fract ν x v] at h
  have h1 := congrArg (fun z => P91.cdf ν s x (turn x z)) h
  rw [P91.turn_label hs H hx ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
    P91.turn_label hs H hx ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩] at h1
  exact Int.fract_eq_fract.1 h1

theorem vol_label (hs : 0 < s) (H : CircleLength ν s) (hx : x ∈ boundaryCircle) {B : Set ℂ}
    (hB : MeasurableSet B) :
    ENNReal.ofReal s * volume (boundaryLabel ν x ⁻¹' B ∩ Ico (0 : ℝ) 1) = ν B := by
  have hm := (P91.label_cont hs H hx).measurable
  have h := congrArg (fun m : Measure ℂ => m B) (P121.law_zero hs H hx)
  rw [Measure.map_apply hm hB, Measure.restrict_apply (hm hB), lengthProbability,
    Measure.smul_apply, smul_eq_mul, H.2.1] at h
  rw [h, ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hs).ne' ENNReal.ofReal_ne_top,
    one_mul]

theorem runs_label (hs : 0 < s) (H : CircleLength ν s) (hx : x ∈ boundaryCircle) (i : Bool) :
    Runs ν s x (fun q => boundaryLabel ν x ((if i then q else -q) / s)) := by
  have hL := P91.label_cont hs H hx
  have hc : Continuous fun q : ℝ => (if i then q else -q) / s := by
    cases i <;> simp <;> fun_prop
  have hL0 : boundaryLabel ν x 0 = x := by
    have := P91.label_cdf hs H hx (u := 0) (by simp)
    rwa [P91.cdf_zero, P91.circleFrom_zero] at this
  have hL1 : boundaryLabel ν x 1 = x := by
    have := P91.label_add_one ν x 0
    rwa [zero_add, hL0] at this
  have hneg : ∀ t : ℝ, boundaryLabel ν x (-t) = boundaryLabel ν x (1 - t) := fun t => by
    rw [← P91.label_add_one ν x (-t)]; congr 1; ring
  refine ⟨hL.comp hc, fun q => P91.label_mem ν hx _, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb h
    obtain ⟨n, hn⟩ := label_eq_int hs H hx h
    have h1 : |a - b| < s := by
      rw [abs_lt]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    have h2 : |(n : ℝ)| < 1 := by
      rw [← hn, ← sub_div, abs_div, abs_of_pos hs, div_lt_one hs]
      cases i
      · simp only [Bool.false_eq_true, ite_false]
        rwa [show -a - -b = -(a - b) by ring, abs_neg]
      · simpa using h1
    have h3 : n = 0 := by
      have : |n| < 1 := by exact_mod_cast h2
      exact Int.abs_lt_one_iff.1 this
    rw [h3, Int.cast_zero, ← sub_div, div_eq_zero_iff] at hn
    rcases hn with hn | hn
    · cases i <;> simp at hn <;> linarith
    · exact absurd hn hs.ne'
  · have hm := hL.measurable
    have hm' : Measurable fun q : ℝ => boundaryLabel ν x ((if i then q else -q) / s) :=
      (hL.comp hc).measurable
    ext B hB
    rw [Measure.map_apply hm' hB, Measure.restrict_apply (hm' hB), ← vol_label hs H hx hB]
    cases i
    · have e : (fun q => boundaryLabel ν x ((if false = true then q else -q) / s)) ⁻¹' B ∩ Ico 0 s =
          (fun q => q * (-s⁻¹)) ⁻¹' ((fun t => t + 1) ⁻¹' (boundaryLabel ν x ⁻¹' B ∩ Ioc 0 1)) := by
        ext q
        have e1 : q * (-s⁻¹) + 1 = 1 - q / s := by rw [div_eq_mul_inv]; ring
        simp only [mem_inter_iff, mem_preimage, Bool.false_eq_true, ite_false, mem_Ico, mem_Ioc, e1]
        rw [neg_div, hneg]
        refine and_congr_right fun _ => ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩
        · have := (div_lt_one hs).2 h.2; linarith
        · have := div_nonneg h.1 hs.le; linarith
        · by_contra hq
          have := div_neg_of_neg_of_pos (not_le.1 hq) hs; linarith [h.2]
        · have : q / s < 1 := by linarith [h.1]
          exact (div_lt_one hs).1 this
      rw [e, Real.volume_preimage_mul_right (by simpa using hs.ne'), measure_preimage_add_right]
      have h2 : volume (boundaryLabel ν x ⁻¹' B ∩ Ioc (0 : ℝ) 1) =
          volume (boundaryLabel ν x ⁻¹' B ∩ Ico (0 : ℝ) 1) := by
        refine measure_congr ?_
        filter_upwards [(Ico_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := 1)).mem_iff] with u hu
        exact propext (and_congr_right fun _ => hu.symm)
      rw [h2]
      congr 2
      rw [inv_neg, inv_inv, abs_neg, abs_of_pos hs]
    · have e : (fun q => boundaryLabel ν x ((if true = true then q else -q) / s)) ⁻¹' B ∩ Ico 0 s =
          (fun q => q * s⁻¹) ⁻¹' (boundaryLabel ν x ⁻¹' B ∩ Ico 0 1) := by
        ext q
        simp only [mem_inter_iff, mem_preimage, ite_true, mem_Ico, ← div_eq_mul_inv]
        refine and_congr_right fun _ => and_congr ?_ (div_lt_one hs).symm
        exact ⟨fun h => div_nonneg h hs.le, fun h => by
          by_contra hq
          exact absurd h (not_le.2 (div_neg_of_neg_of_pos (not_le.1 hq) hs))⟩
      rw [e, Real.volume_preimage_mul_right (inv_ne_zero hs.ne'), inv_inv, abs_of_pos hs]
  · simp [hL0]
  · cases i
    · simp only [Bool.false_eq_true, ite_false]
      rw [neg_div, div_self hs.ne', hneg, sub_self, hL0]
    · simp only [ite_true]
      rw [div_self hs.ne', hL1]
  · refine Subset.antisymm (image_subset_iff.2 fun q _ => P91.label_mem ν hx _) fun z hz => ?_
    have hmem := P91.cdf_mem (x := x) hs H
      ⟨(P91.turn_mem x z).1, (P91.turn_mem x z).2.le⟩
    have hz' := P91.label_cdf_turn hs H hx hz
    set t := P91.cdf ν s x (turn x z)
    cases i
    · refine ⟨(1 - t) * s, ⟨mul_nonneg (by linarith [hmem.2]) hs.le, by nlinarith [hmem.1]⟩, ?_⟩
      simp only [Bool.false_eq_true, ite_false]
      rw [neg_div, mul_div_cancel_right₀ _ hs.ne', hneg, sub_sub_cancel, hz']
    · refine ⟨t * s, ⟨mul_nonneg hmem.1 hs.le, by nlinarith [hmem.2]⟩, ?_⟩
      simp only [ite_true]
      rw [mul_div_cancel_right₀ _ hs.ne', hz']

/-- The boundary measure of an arc is the image of its length. -/
theorem Runs.arc {p : ℝ → ℂ} (h : Runs ν s x p) {a d : ℝ} (ha : 0 ≤ a) (hd : d < s) :
    ν.restrict (p '' Icc a d) = (volume.restrict (Icc a d)).map p := by
  have hsub : Icc a d ⊆ Ico 0 s := fun q hq => ⟨ha.trans hq.1, hq.2.trans_lt hd⟩
  have hI : MeasurableSet (p '' Icc a d) := (isCompact_Icc.image h.cont).isClosed.measurableSet
  rw [← h.law, Measure.restrict_map h.cont.measurable hI,
    Measure.restrict_restrict (h.cont.measurable hI)]
  congr 2
  ext q
  constructor
  · rintro ⟨⟨r, hr, e⟩, hq⟩
    exact h.inj (hsub hr) hq e ▸ hr
  · exact fun hq => ⟨mem_image_of_mem p hq, hsub hq⟩

theorem circle_sub : boundaryCircle ⊆ Metric.closedBall (0 : ℂ) 1 := fun z hz => by
  rw [mem_closedBall_zero_iff]; exact le_of_eq hz

/-- Composition with a chart which is continuous on the closed disk only. -/
theorem map_chart {f : ℂ → ℂ} (hf : ContinuousOn f (Metric.closedBall 0 1)) {p : ℝ → ℂ}
    (hp : Continuous p) (hm : ∀ q, p q ∈ boundaryCircle) (μ : Measure ℝ) :
    (μ.map p).map f = μ.map (f ∘ p) := by
  have h1 : ∀ᵐ z ∂μ.map p, z ∈ Metric.closedBall (0 : ℂ) 1 :=
    (ae_map_iff hp.aemeasurable Metric.isClosed_closedBall.measurableSet).2
      (ae_of_all _ fun q => circle_sub (hm q))
  have h2 : AEMeasurable f (μ.map p) := by
    rw [← Measure.restrict_eq_self_of_ae_mem h1]
    exact hf.aemeasurable Metric.isClosed_closedBall.measurableSet
  exact AEMeasurable.map_map_of_aemeasurable h2 hp.aemeasurable

/-! ## Rigidity -/

theorem seam_mapsTo {φ ψ : ℝ → ℂ} {a d : ℝ} (had : a < d) (hφ : ContinuousOn φ (Icc a d))
    (hψ : ContinuousOn ψ (Icc a d))
    (h : ((volume.restrict (Icc a d)).map φ).restrict (φ '' Icc a d) =
      ((volume.restrict (Icc a d)).map ψ).restrict (φ '' Icc a d)) :
    MapsTo ψ (Icc a d) (φ '' Icc a d) := by
  have hIc : IsClosed (φ '' Icc a d) := (isCompact_Icc.image_of_continuousOn hφ).isClosed
  have hI := hIc.measurableSet
  have mφ := hφ.aemeasurable (μ := volume) measurableSet_Icc
  have mψ := hψ.aemeasurable (μ := volume) measurableSet_Icc
  have h1 := congrArg (fun m : Measure ℂ => m (φ '' Icc a d)) h
  simp only [Measure.restrict_apply_self] at h1
  have h2 : ((volume.restrict (Icc a d)).map φ) (φ '' Icc a d) = volume.restrict (Icc a d) univ := by
    rw [Measure.map_apply_of_aemeasurable mφ hI]
    refine le_antisymm (measure_mono (subset_univ _)) ?_
    rw [Measure.restrict_apply_univ]
    exact (Measure.restrict_apply_self volume (Icc a d)).symm.le.trans
      (measure_mono fun q hq => mem_image_of_mem φ hq)
  have h3 : ∀ᵐ q ∂volume.restrict (Icc a d), ψ q ∈ φ '' Icc a d := by
    have h4 : ((volume.restrict (Icc a d)).map ψ) (φ '' Icc a d)ᶜ = 0 := by
      have : IsFiniteMeasure ((volume.restrict (Icc a d)).map ψ) := by infer_instance
      rw [measure_compl hI (measure_ne_top _ _), ← h1, h2,
        Measure.map_apply_of_aemeasurable mψ MeasurableSet.univ, preimage_univ, tsub_self]
    rw [Measure.map_apply_of_aemeasurable mψ hI.compl] at h4
    exact h4
  have h5 : ∀ᵐ q : ℝ, q ∈ Icc a d → ψ q ∈ φ '' Icc a d := (ae_restrict_iff' measurableSet_Icc).1 h3
  have h6 := (Measure.dense_of_ae h5).open_subset_closure_inter (isOpen_Ioo (a := a) (b := d))
  have h7 : MapsTo ψ (Ioo a d ∩ {q | q ∈ Icc a d → ψ q ∈ φ '' Icc a d}) (φ '' Icc a d) :=
    fun q hq => hq.2 (Ioo_subset_Icc_self hq.1)
  have h8 : closure (Ioo a d ∩ {q | q ∈ Icc a d → ψ q ∈ φ '' Icc a d}) = Icc a d := by
    refine Subset.antisymm (closure_minimal (inter_subset_left.trans Ioo_subset_Icc_self) isClosed_Icc) ?_
    exact (closure_Ioo had.ne).symm.subset.trans (closure_minimal h6 isClosed_closure)
  have h9 := h7.closure_of_continuousOn (h8.symm ▸ hψ)
  rwa [h8, hIc.closure_eq] at h9

theorem seam_eqOn {φ ψ : ℝ → ℂ} {l : ℝ} (hl : 0 < l) (hφ : ContinuousOn φ (Icc 0 l))
    (hψ : ContinuousOn ψ (Icc 0 l))
    (h : ∀ a d : ℝ, 0 < a → a < d → d < l →
      ((volume.restrict (Icc a d)).map φ).restrict (φ '' Icc a d) =
        ((volume.restrict (Icc a d)).map ψ).restrict (φ '' Icc a d)) :
    EqOn ψ φ (Icc 0 l) := by
  have key : EqOn ψ φ (Ioo 0 l) := by
    intro x hx
    by_contra hne
    have h1 : ∀ᶠ y in 𝓝[Icc 0 l] x, φ y ≠ ψ x :=
      (hφ x (Ioo_subset_Icc_self hx)).eventually_ne (Ne.symm hne)
    rw [(Icc_mem_nhds hx.1 hx.2 : Icc 0 l ∈ 𝓝 x) |> nhdsWithin_eq_nhds.2] at h1
    obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff.1 h1
    let d := min (x + r / 2) ((x + l) / 2)
    have hxd : x < d := lt_min (by linarith) (by linarith [hx.2])
    have hdl : d < l := (min_le_right _ _).trans_lt (by linarith [hx.2])
    have hsub : Icc x d ⊆ Icc 0 l := Icc_subset_Icc hx.1.le hdl.le
    obtain ⟨y, hy, e⟩ := seam_mapsTo hxd (hφ.mono hsub) (hψ.mono hsub) (h x d hx.1 hxd hdl)
      (left_mem_Icc.2 hxd.le)
    refine h2 ?_ e
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hy.1])]
    have := hy.2.trans (min_le_left _ _)
    linarith
  exact key.of_subset_closure hψ hφ Ioo_subset_Icc_self (closure_Ioo hl.ne).symm.subset

/-- **The positive aperture**: on the new part of the side, the post state and the exterior of
the loop have the same points at the same lengths. -/
theorem positive_points {e : E} {n : ℕ} {c : PinchDisk S05.D} {b : Component S05.D}
    (hseam : SeamEquality e) (hn : e.offspring n = some c) (hp : c.positive = true)
    (hs : Survives e c.time) (hb : e.remaining c.time = some b)
    {x y : ℂ} {t : ℝ} (hl : 0 < c.perimeter)
    (hc : Runs c.boundary c.perimeter x c.prime) (hB : Runs b.boundary t y (b.prime c.side))
    (fc : ContinuousOn c.chart (Metric.closedBall 0 1))
    (fb : ContinuousOn b.chart (Metric.closedBall 0 1))
    (h0 : 0 ≤ sideValue (pre e.lengths c.time) c.side)
    (ht : sideValue (pre e.lengths c.time) c.side + c.perimeter ≤ t) :
    ∀ h ∈ Icc (sideValue (pre e.lengths c.time) c.side)
        (sideValue (pre e.lengths c.time) c.side + c.perimeter),
      b.point c.side h = c.image (h - sideValue (pre e.lengths c.time) c.side) := by
  set w := sideValue (pre e.lengths c.time) c.side with hw
  have cφ : Continuous (c.chart ∘ c.prime) :=
    continuousOn_univ.1 (fc.comp hc.cont.continuousOn fun q _ => circle_sub (hc.mem q))
  have cb : Continuous (b.chart ∘ b.prime c.side) :=
    continuousOn_univ.1 (fb.comp hB.cont.continuousOn fun q _ => circle_sub (hB.mem q))
  have cψ : Continuous fun q => (b.chart ∘ b.prime c.side) (w + q) :=
    cb.comp (continuous_const.add continuous_id)
  have key := seam_eqOn hl cφ.continuousOn cψ.continuousOn fun a d ha had hd => by
    have h1 := hseam n c hn hp hs b hb a d ha had hd
    simp only at h1
    rw [← hw, hc.arc ha.le hd, hB.arc (by linarith) (by linarith),
      map_chart fc hc.cont hc.mem, map_chart fb hB.cont hB.mem] at h1
    refine h1.trans ?_
    congr 1
    have h2 : (volume.restrict (Icc (w + a) (w + d))) =
        (volume.restrict (Icc a d)).map (fun q => w + q) := by
      have hm : Measurable fun q : ℝ => w + q := measurable_const_add w
      conv_lhs => rw [← (measurePreserving_add_left volume w).map_eq]
      rw [Measure.restrict_map hm measurableSet_Icc]
      congr 2
      ext q; simp
    rw [h2, Measure.map_map cb.measurable (measurable_const_add w)]
    rfl
  intro h hh
  have := key (x := h - w) ⟨by linarith [hh.1], by linarith [hh.2]⟩
  simpa [Component.point, PinchDisk.image] using this

end CriticalFK.P114
