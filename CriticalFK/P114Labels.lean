import CriticalFK.P114Collar

/-! P114: labels, accesses and measure of a prefix with a clean collar are the same in the later
disk. The boundary measure of the later disk is known over the collar only. Deterministic. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal
namespace CriticalFK.P114
open S04

/-- The label `q` of the side `i` from the target `t`, for a measure of mass `m`. -/
def lab (ν : Measure ℂ) (t : ℂ) (m : ℝ) (i : Bool) (q : ℝ) : ℂ :=
  boundaryLabel ν t ((if i then q else -q) / m)

theorem label_zero (ν : Measure ℂ) (t : ℂ) : boundaryLabel ν t 0 = t := by
  have : IsLeast {u : ℝ | u ∈ Icc 0 1 ∧ ENNReal.ofReal (Int.fract (0 : ℝ)) * ν univ ≤ ν (initialArc t u)} 0 := by
    refine ⟨⟨by simp, by simp⟩, fun u hu => hu.1.1⟩
  unfold boundaryLabel
  rw [this.csInf_eq, P91.circleFrom_zero]

theorem lab_zero (ν : Measure ℂ) (t : ℂ) (m : ℝ) (i : Bool) : lab ν t m i 0 = t := by
  unfold lab; cases i <;> simp [label_zero]

theorem embed_pp {t : ℂ} (ht : ‖t‖ = 1) : MeasurableEmbedding (pp t) :=
  (pp_cont t).measurableEmbedding fun _ _ h => pp_inj ht h

theorem pp_low (t : ℂ) {M : Set ℂ} (hM : M ∈ 𝓝 t) (y : ℝ) : ∃ y' ≤ y, pp t y' ∈ M := by
  have h2 : Tendsto (fun x : ℝ => cayley x) atBot (𝓝 1) := by
    have : Tendsto (fun x : ℝ => 1 - 2 * Complex.I * ((x : ℂ) + Complex.I)⁻¹) atBot (𝓝 (1 - 2 * Complex.I * 0)) := by
      refine tendsto_const_nhds.sub (tendsto_const_nhds.mul ?_)
      refine tendsto_inv₀_cobounded.comp ?_
      exact (tendsto_add_const_cobounded _).comp (RCLike.tendsto_ofReal_atBot_cobounded ℂ)
    rw [mul_zero, sub_zero] at this
    exact this.congr fun x => by rw [P91.cayley_eq, div_eq_mul_inv]
  have h3 : Tendsto (pp t) atBot (𝓝 t) := by
    have := h2.const_mul t; rwa [mul_one] at this
  obtain ⟨y', h4, h5⟩ := ((h3.eventually hM).and (eventually_le_atBot y)).exists
  exact ⟨y', h5, h4⟩

theorem pp_high (t : ℂ) {M : Set ℂ} (hM : M ∈ 𝓝 t) (y : ℝ) : ∃ y' ≥ y, pp t y' ∈ M := by
  have h2 : Tendsto (fun x : ℝ => cayley x) atTop (𝓝 1) := by
    have : Tendsto (fun x : ℝ => 1 - 2 * Complex.I * ((x : ℂ) + Complex.I)⁻¹) atTop (𝓝 (1 - 2 * Complex.I * 0)) := by
      refine tendsto_const_nhds.sub (tendsto_const_nhds.mul ?_)
      refine tendsto_inv₀_cobounded.comp ?_
      exact (tendsto_add_const_cobounded _).comp (RCLike.tendsto_ofReal_atTop_cobounded ℂ)
    rw [mul_zero, sub_zero] at this
    exact this.congr fun x => by rw [P91.cayley_eq, div_eq_mul_inv]
  have h3 : Tendsto (pp t) atTop (𝓝 t) := by
    have := h2.const_mul t; rwa [mul_one] at this
  obtain ⟨y', h4, h5⟩ := ((h3.eventually hM).and (eventually_ge_atTop y)).exists
  exact ⟨y', h5, h4⟩

theorem open_near {O : Set ℂ} (hO : IsOpen O) {t : ℂ} {y : ℝ} (h : pp t y ∈ O) :
    ∃ ε > 0, ∀ z, |z - y| < ε → pp t z ∈ O := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hO.preimage (pp_cont t)) y h
  exact ⟨ε, hε, fun z hz => hb (by rwa [Metric.mem_ball, Real.dist_eq])⟩

variable {φ : ℂ → ℂ} {O : Set ℂ} {a b : ℂ} {νA νB : Measure ℂ} {L m : ℝ}

/-- Over the collar the later measure is the earlier one. -/
def Transports (φ : ℂ → ℂ) (O : Set ℂ) (νA νB : Measure ℂ) : Prop :=
  ∀ S, MeasurableSet S → (∀ x ∈ S, ‖x‖ = 1 ∧ φ x ∈ O) → νB S = νA (φ '' S)

theorem low_case (h : Rel φ O a b) (hL : 0 < L) (HA : CircleLength νA L) (hm : νB univ = ENNReal.ofReal m)
    (htr : Transports φ O νA νB) {H : ℝ} (hH : 0 < H) (hHL : H < L)
    (hO : ∀ q ∈ Icc 0 H, lab νA a L true q ∈ O) :
    H < m ∧ ∀ q ∈ Icc 0 H, φ (lab νB b m true q) = lab νA a L true q := by
  have : IsFiniteMeasure νA := P91.CircleLength.finite HA
  obtain ⟨y₀, e₀, m₀⟩ := exists_low hL HA h.na hH hHL
  have hle : ∀ y ≤ y₀, pp a y ∈ O := fun y hy => by
    set q' := (νA (arc a y)).toReal with hq'
    have e1 : νA (arc a y) = ENNReal.ofReal q' := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    have h1 : 0 < q' := ENNReal.toReal_pos (zero_le.trans_lt (arc_lt hL HA h.na (sub_one_lt y))).ne' (measure_ne_top _ _)
    have h2 : q' ≤ H := by
      rw [hq']; refine ENNReal.toReal_le_of_le_ofReal hH.le ?_
      rw [← m₀]; exact measure_mono (P91.arc_mono _ (not_lt.1 fun k => not_lt.2 hy ((turn_lt h.na).1 k)))
    have h3 := label_low h.na HA.2.1 h1 (h2.trans_lt hHL) e1 fun x hx => by
      rw [← e1]; exact arc_lt hL HA h.na hx
    rw [← h3]
    simpa [lab] using hO q' ⟨h1.le, h2⟩
  obtain ⟨ε, hε, hnear⟩ := open_near h.opn (hle y₀ le_rfl)
  let J : Set ℝ := Iio (y₀ + ε)
  have hJ : ∀ y ∈ J, pp a y ∈ O := fun y hy => by
    rcases le_or_gt y y₀ with k | k
    · exact hle y k
    · refine hnear y ?_
      rw [abs_of_pos (sub_pos.2 k)]; linarith [show y < y₀ + ε from hy]
  have hmono := h.inv_mono isOpen_Iio (convex_Iio _) hJ
  have himg : ∀ y ∈ J, inv φ a b '' Iio y = Iio (inv φ a b y) := fun y hy => by
    refine image_low (h.inv_cont hJ) hmono (fun y hy z hz => mem_Iio.2 ((mem_Iic.1 hz).trans_lt (mem_Iio.1 hy))) (fun l y hy => ?_) hy
    obtain ⟨M, hM, hMN⟩ := h.inv_away l (inv φ a b y)
    obtain ⟨y', h1, h2⟩ := pp_low a hM y
    have h3 : y' ∈ J := mem_Iio.2 (h1.trans_lt (mem_Iio.1 hy))
    refine ⟨y', h1, not_le.1 fun k => hMN y' (hJ y' h3) h2 ⟨k, hmono.monotoneOn h3 hy h1⟩⟩
  have harc : ∀ y ∈ J, νB (arc b (inv φ a b y)) = νA (arc a y) := fun y hy => by
    have e1 : φ '' arc b (inv φ a b y) = arc a y := by
      rw [arc_eq h.nb, arc_eq h.na, image_insert_eq, h.tgt, ← himg y hy, image_image, image_image]
      congr 1
      exact image_congr fun z hz => h.inv_spec (hJ z (mem_Iio.2 ((mem_Iio.1 hz).trans (mem_Iio.1 hy))))
    rw [htr (arc b (inv φ a b y)) (P91.measurableSet_arc _ _) fun x hx => ?_, e1]
    refine ⟨hx.1, ?_⟩
    have : φ x ∈ arc a y := e1 ▸ mem_image_of_mem φ hx
    rw [arc_eq h.na] at this
    rcases this with k | ⟨z, hz, k⟩
    · rw [k]; exact h.mem
    · rw [← k]; exact hJ z (mem_Iio.2 ((mem_Iio.1 hz).trans (mem_Iio.1 hy)))
  have hHm : H < m := by
    have h1 : y₀ + ε / 2 ∈ J := by show y₀ + ε / 2 < y₀ + ε; linarith
    have h2 : ENNReal.ofReal H < ENNReal.ofReal m := by
      rw [← m₀, ← hm]
      exact (arc_lt hL HA h.na (by linarith : y₀ < y₀ + ε / 2)).trans_le ((harc _ h1).symm.le.trans (measure_mono (subset_univ _)))
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hH.le).1 h2
  refine ⟨hHm, fun q hq => ?_⟩
  rcases hq.1.eq_or_lt with h0 | h0
  · rw [← h0, lab_zero, lab_zero, h.tgt]
  obtain ⟨y, e, my⟩ := exists_low hL HA h.na h0 (hq.2.trans_lt hHL)
  have hy : y ∈ J := by
    have : y ≤ y₀ := not_lt.1 fun k => by
      have := arc_lt hL HA h.na k
      rw [m₀, my] at this
      exact absurd hq.2 (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hH.le).1 this))
    show y < y₀ + ε
    linarith
  have e2 := label_low h.nb hm h0 (hq.2.trans_lt hHm) (x₀ := inv φ a b y) (by rw [harc y hy, my]) fun x hx => by
    obtain ⟨z, hz, rfl⟩ := (himg y hy).ge hx
    rw [harc z (mem_Iio.2 ((mem_Iio.1 hz).trans (mem_Iio.1 hy))), ← my]; exact arc_lt hL HA h.na (mem_Iio.1 hz)
  have e3 : lab νB b m true q = pp b (inv φ a b y) := by simpa [lab] using e2
  have e4 : lab νA a L true q = pp a y := by simpa [lab] using e
  rw [e3, e4, h.inv_spec (hJ y hy)]

theorem high_lt (hL : 0 < L) (HA : CircleLength νA L) (ha : ‖a‖ = 1) {x y : ℝ} (h : x < y) :
    νA (pp a '' Ici y) < νA (pp a '' Ici x) := by
  have : IsFiniteMeasure νA := P91.CircleLength.finite HA
  have h1 := high_mass HA.1 ha x
  have h2 := high_mass HA.1 ha y
  by_contra hle
  rw [not_lt] at hle
  have : νA univ < νA univ := by
    calc νA univ = νA (arc a x) + νA (pp a '' Ici x) := h1.symm
      _ < νA (arc a y) + νA (pp a '' Ici x) := ENNReal.add_lt_add_right (measure_ne_top _ _) (arc_lt hL HA ha h)
      _ ≤ νA (arc a y) + νA (pp a '' Ici y) := by gcongr
      _ = νA univ := h2
  exact lt_irrefl _ this

theorem high_case (h : Rel φ O a b) (hL : 0 < L) (HA : CircleLength νA L) (hB : νB boundaryCircleᶜ = 0)
    (hm : νB univ = ENNReal.ofReal m)
    (htr : Transports φ O νA νB) {H : ℝ} (hH : 0 < H) (hHL : H < L)
    (hO : ∀ q ∈ Icc 0 H, lab νA a L false q ∈ O) :
    H < m ∧ ∀ q ∈ Icc 0 H, φ (lab νB b m false q) = lab νA a L false q := by
  have : IsFiniteMeasure νA := P91.CircleLength.finite HA
  obtain ⟨y₀, e₀, m₀⟩ := exists_high hL HA h.na hH hHL
  have hle : ∀ y ≥ y₀, pp a y ∈ O := fun y hy => by
    set q' := (νA (pp a '' Ici y)).toReal with hq'
    have e1 : νA (pp a '' Ici y) = ENNReal.ofReal q' := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    have h1 : 0 < q' := ENNReal.toReal_pos (zero_le.trans_lt (high_lt hL HA h.na (lt_add_one y))).ne' (measure_ne_top _ _)
    have h2 : q' ≤ H := by
      rw [hq']; refine ENNReal.toReal_le_of_le_ofReal hH.le ?_
      rw [← m₀]; exact measure_mono (image_mono (Ici_subset_Ici.2 hy))
    have h3 := label_high HA.1 h.na HA.2.1 h1 (h2.trans_lt hHL) e1 fun x hx => by
      rw [← e1]; exact high_lt hL HA h.na hx
    rw [← h3]
    simpa [lab] using hO q' ⟨h1.le, h2⟩
  obtain ⟨ε, hε, hnear⟩ := open_near h.opn (hle y₀ le_rfl)
  let J : Set ℝ := Ioi (y₀ - ε)
  have hJ : ∀ y ∈ J, pp a y ∈ O := fun y hy => by
    rcases le_or_gt y₀ y with k | k
    · exact hle y k
    · refine hnear y ?_
      rw [abs_of_neg (sub_neg.2 k)]; linarith [show y₀ - ε < y from hy]
  have hmono := h.inv_mono isOpen_Ioi (convex_Ioi _) hJ
  have himg : ∀ y ∈ J, inv φ a b '' Ici y = Ici (inv φ a b y) := fun y hy => by
    refine image_high (h.inv_cont hJ) hmono (fun y hy z hz => mem_Ioi.2 ((mem_Ioi.1 hy).trans_le (mem_Ici.1 hz))) (fun l y hy => ?_) hy
    obtain ⟨M, hM, hMN⟩ := h.inv_away (inv φ a b y) l
    obtain ⟨y', h1, h2⟩ := pp_high a hM y
    have h3 : y' ∈ J := mem_Ioi.2 ((mem_Ioi.1 hy).trans_le h1)
    refine ⟨y', h1, not_le.1 fun k => hMN y' (hJ y' h3) h2 ⟨hmono.monotoneOn hy h3 h1, k⟩⟩
  have harc : ∀ y ∈ J, νB (pp b '' Ici (inv φ a b y)) = νA (pp a '' Ici y) := fun y hy => by
    have e1 : φ '' (pp b '' Ici (inv φ a b y)) = pp a '' Ici y := by
      rw [← himg y hy, image_image, image_image]
      exact image_congr fun z hz => h.inv_spec (hJ z (mem_Ioi.2 ((mem_Ioi.1 hy).trans_le (mem_Ici.1 hz))))
    rw [htr _ ((embed_pp h.nb).measurableSet_image.2 measurableSet_Ici) fun x hx => ?_, e1]
    refine ⟨by obtain ⟨z, -, rfl⟩ := hx; exact pp_norm h.nb z, ?_⟩
    have : φ x ∈ pp a '' Ici y := e1 ▸ mem_image_of_mem φ hx
    obtain ⟨z, hz, k⟩ := this
    rw [← k]; exact hJ z (mem_Ioi.2 ((mem_Ioi.1 hy).trans_le (mem_Ici.1 hz)))
  have hHm : H < m := by
    have h1 : y₀ - ε / 2 ∈ J := by show y₀ - ε < y₀ - ε / 2; linarith
    have h2 : ENNReal.ofReal H < ENNReal.ofReal m := by
      rw [← m₀, ← hm]
      exact (high_lt hL HA h.na (by linarith : y₀ - ε / 2 < y₀)).trans_le ((harc _ h1).symm.le.trans (measure_mono (subset_univ _)))
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hH.le).1 h2
  refine ⟨hHm, fun q hq => ?_⟩
  rcases hq.1.eq_or_lt with h0 | h0
  · rw [← h0, lab_zero, lab_zero, h.tgt]
  obtain ⟨y, e, my⟩ := exists_high hL HA h.na h0 (hq.2.trans_lt hHL)
  have hy : y ∈ J := by
    have : y₀ ≤ y := not_lt.1 fun k => by
      have := high_lt hL HA h.na k
      rw [m₀, my] at this
      exact absurd hq.2 (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hH.le).1 this))
    show y₀ - ε < y
    linarith
  have hlow : ∀ x < inv φ a b y, ENNReal.ofReal q < νB (pp b '' Ici x) := fun x hx => by
    -- a point `z < y` of `J` whose image is above `x`, by continuity
    have hc := (h.inv_cont hJ).continuousAt (isOpen_Ioi.mem_nhds hy)
    obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := (((hc.eventually (lt_mem_nhds hx)).and
      (isOpen_Ioi.mem_nhds hy)).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin : Iio y ∈ 𝓝[<] y)).exists
    rw [← my]
    calc νA (pp a '' Ici y) < νA (pp a '' Ici z) := high_lt hL HA h.na (mem_Iio.1 hz3)
      _ = νB (pp b '' Ici (inv φ a b z)) := (harc z hz2).symm
      _ ≤ νB (pp b '' Ici x) := measure_mono (image_mono (Ici_subset_Ici.2 (le_of_lt hz1)))
  have e2 := label_high hB h.nb hm h0 (hq.2.trans_lt hHm) (x₀ := inv φ a b y) (by rw [harc y hy, my]) hlow
  have e3 : lab νB b m false q = pp b (inv φ a b y) := by simpa [lab] using e2
  have e4 : lab νA a L false q = pp a y := by simpa [lab] using e
  rw [e3, e4, h.inv_spec (hJ y hy)]

/-- **Labels are inherited.** -/
theorem labels (h : Rel φ O a b) (hL : 0 < L) (HA : CircleLength νA L) (hB : νB boundaryCircleᶜ = 0)
    (hm : νB univ = ENNReal.ofReal m) (htr : Transports φ O νA νB) {H : ℝ} (hH : 0 < H) (hHL : H < L)
    (i : Bool) (hO : ∀ q ∈ Icc 0 H, lab νA a L i q ∈ O) :
    H < m ∧ ∀ q ∈ Icc 0 H, φ (lab νB b m i q) = lab νA a L i q := by
  cases i
  · exact high_case h hL HA hB hm htr hH hHL hO
  · exact low_case h hL HA hm htr hH hHL hO

/-! ### The measure of the prefix -/

theorem cont_map {ν : Measure ℂ} {S : Set ℂ} (hS : MeasurableSet S) {A : ℂ → ℂ} (hA : ContinuousOn A S)
    {F : Set ℂ} (hF : MeasurableSet F) : MeasurableSet (S ∩ A ⁻¹' F) ∧ (ν.restrict S).map A F = ν (S ∩ A ⁻¹' F) := by
  constructor
  · have := hS.subtype_image (hA.domRestrict.measurable hF)
    convert this using 1
    ext z; constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨z, h1⟩, h2, rfl⟩
    · rintro ⟨⟨w, h1⟩, h2, rfl⟩; exact ⟨h1, h2⟩
  · rw [Measure.map_apply_of_aemeasurable (hA.aemeasurable hS) hF, Measure.restrict_apply' hS, inter_comm]

theorem prefix_map (h : Rel φ O a b) (htr : Transports φ O νA νB) {A B : ℂ → ℂ}
    (hA : ContinuousOn A (Metric.closedBall 0 1)) (hAB : ∀ x, ‖x‖ ≤ 1 → B x = A (φ x)) {SA SB : Set ℂ}
    (hSA : IsClosed SA) (hSAO : SA ⊆ O) (hSA1 : ∀ p ∈ SA, ‖p‖ = 1) (hSB1 : ∀ x ∈ SB, ‖x‖ = 1) (e : φ '' SB = SA) :
    (νA.restrict SA).map A = (νB.restrict SB).map B := by
  have hB : ContinuousOn B (Metric.closedBall 0 1) :=
    (hA.comp h.cont fun x hx => mem_closedBall_zero_iff.2 (h.le (mem_closedBall_zero_iff.1 hx))).congr
      fun x hx => hAB x (mem_closedBall_zero_iff.1 hx)
  have hSBc : SB = (Metric.closedBall 0 1 ∩ φ ⁻¹' SA) ∩ Metric.sphere 0 1 := by
    ext x; constructor
    · intro hx
      exact ⟨⟨mem_closedBall_zero_iff.2 (hSB1 x hx).le, e ▸ mem_image_of_mem φ hx⟩, mem_sphere_zero_iff_norm.2 (hSB1 x hx)⟩
    · rintro ⟨⟨-, h1⟩, h2⟩
      obtain ⟨y, hy, k⟩ := e.ge h1
      have := h.inj (hSB1 y hy) (mem_sphere_zero_iff_norm.1 h2) (by rw [k]; exact hSAO h1) k
      exact this ▸ hy
  have hSBm : MeasurableSet SB := by
    rw [hSBc]
    exact ((h.cont.preimage_isClosed_of_isClosed Metric.isClosed_closedBall hSA).inter Metric.isClosed_sphere).measurableSet
  refine Measure.ext fun F hF => ?_
  rw [(cont_map hSA.measurableSet (hA.mono fun p hp => mem_closedBall_zero_iff.2 (hSA1 p hp).le) hF).2]
  obtain ⟨h1, h2⟩ := cont_map (ν := νB) hSBm (hB.mono fun p hp => mem_closedBall_zero_iff.2 (hSB1 p hp).le) hF
  rw [h2, htr _ h1 fun x hx => ⟨hSB1 x hx.1, hSAO (e ▸ mem_image_of_mem φ hx.1)⟩]
  congr 1
  ext p; constructor
  · rintro ⟨hp, hpF⟩
    obtain ⟨x, hx, rfl⟩ := e.ge hp
    exact ⟨x, ⟨hx, by show B x ∈ F; rw [hAB x (hSB1 x hx).le]; exact hpF⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hxF⟩, rfl⟩
    refine ⟨e ▸ mem_image_of_mem φ hx, ?_⟩
    have : B x ∈ F := hxF
    rwa [hAB x (hSB1 x hx).le] at this

end CriticalFK.P114
