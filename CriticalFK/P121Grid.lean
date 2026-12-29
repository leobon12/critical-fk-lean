import CriticalFK.P91Circle
import CriticalFK.S06StatementsImages
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! P121: `U4_7_grid_rotation`. The normalized length of the initial arc is lifted to a strictly
increasing bijection `lift` of the line; the label is the inverse of it, so the wrapping of the
grid modulo one disappears. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical

namespace CriticalFK.P121
open CriticalFK.S04 CriticalFK.S06 CriticalFK.P91

variable {ν : Measure ℂ} {s : ℝ} {x : ℂ}

def lift (ν : Measure ℂ) (s : ℝ) (x : ℂ) (b : ℝ) : ℝ := ⌊b⌋ + cdf ν s x (Int.fract b)

theorem cdf_lt_one (hs : 0 < s) (H : CircleLength ν s) (hx : x ∈ boundaryCircle) {u : ℝ}
    (hu : u ∈ Ico (0 : ℝ) 1) : cdf ν s x u < 1 :=
  (cdf_strict hs H hx ⟨hu.1, hu.2.le⟩ (right_mem_Icc.2 zero_le_one) hu.2).trans_eq (cdf_one hs H)

theorem fract_Ico (b : ℝ) : Int.fract b ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg b, Int.fract_lt_one b⟩

theorem lift_strictMono (hs : 0 < s) (H : CircleLength ν s) (hx : x ∈ boundaryCircle) :
    StrictMono (lift ν s x) := by
  intro a b hab
  have ha := fract_Ico a
  have hb := fract_Ico b
  unfold lift
  rcases (Int.floor_mono hab.le).lt_or_eq with h | h
  · have h1 : (⌊a⌋ : ℝ) + 1 ≤ ⌊b⌋ := by exact_mod_cast h
    have h2 := cdf_lt_one hs H hx ha
    have h3 := (cdf_mem (x := x) hs H ⟨hb.1, hb.2.le⟩).1
    linarith
  · rw [h]
    have h1 : Int.fract a < Int.fract b := by
      have h2 := Int.floor_add_fract a
      have h3 := Int.floor_add_fract b
      rw [h] at h2
      linarith
    have := cdf_strict hs H hx ⟨ha.1, ha.2.le⟩ ⟨hb.1, hb.2.le⟩ h1
    linarith

theorem lift_add_one (b : ℝ) : lift ν s x (b + 1) = lift ν s x b + 1 := by
  unfold lift
  rw [Int.floor_add_one, Int.fract_add_one]
  push_cast; ring

theorem lift_surj (hs : 0 < s) (H : CircleLength ν s) (hx : x ∈ boundaryCircle) (p : ℝ) :
    ∃ b, lift ν s x b = p := by
  have hp := fract_Ico p
  obtain ⟨u, hu, e⟩ := cdf_surj hs H hx ⟨hp.1, hp.2.le⟩
  have h1 : u < 1 := by
    by_contra h
    rw [le_antisymm hu.2 (not_lt.1 h), cdf_one hs H] at e
    linarith [hp.2]
  refine ⟨⌊p⌋ + u, ?_⟩
  have hu' : ⌊u⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨hu.1, h1⟩
  unfold lift
  rw [Int.floor_intCast_add, Int.fract_intCast_add, hu', Int.fract_eq_self.2 ⟨hu.1, h1⟩, e]
  simp

theorem label_periodic (ν : Measure ℂ) (x : ℂ) : Function.Periodic (boundaryLabel ν x) 1 :=
  label_add_one ν x

theorem circleFrom_periodic (x : ℂ) : Function.Periodic (circleFrom x) 1 := by
  intro b
  unfold circleFrom
  have : ((2 * Real.pi * (b + 1) : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * b : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem label_lift (hs : 0 < s) (H : CircleLength ν s) (hx : x ∈ boundaryCircle) (b : ℝ) :
    boundaryLabel ν x (lift ν s x b) = circleFrom x b := by
  have hb := fract_Ico b
  have h1 := (label_periodic ν x).int_mul ⌊b⌋ (cdf ν s x (Int.fract b))
  have h2 := (circleFrom_periodic x).int_mul ⌊b⌋ (Int.fract b)
  rw [mul_one, add_comm] at h1 h2
  unfold lift
  rw [h1, label_cdf hs H hx ⟨hb.1, hb.2.le⟩, ← h2, Int.floor_add_fract]

theorem circleFrom_add (x : ℂ) (a b : ℝ) :
    circleFrom (circleFrom x a) b = circleFrom x (a + b) := by
  unfold circleFrom
  rw [mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- The turn between two points given by parameters less than one turn apart. -/
theorem turn_param (hx : x ∈ boundaryCircle) {a b : ℝ} (h : b ∈ Ico a (a + 1)) :
    turn (circleFrom x a) (circleFrom x b) = b - a := by
  have e : circleFrom x b = circleFrom (circleFrom x a) (b - a) := by
    rw [circleFrom_add]; congr 1; ring
  rw [e, turn_circleFrom (circleFrom_mem hx a) ⟨by linarith [h.1], by linarith [h.2]⟩]

/-! ## The law of the label -/

theorem prob_length (hs : 0 < s) (H : CircleLength ν s) : IsProbabilityMeasure (lengthProbability ν) := by
  refine ⟨?_⟩
  rw [lengthProbability, Measure.smul_apply, smul_eq_mul]
  refine ENNReal.inv_mul_cancel ?_ ?_ <;> rw [H.2.1]
  · exact (ENNReal.ofReal_pos.2 hs).ne'
  · exact ENNReal.ofReal_ne_top

theorem prob_unit (a : ℝ) : IsProbabilityMeasure (volume.restrict (Ico a (a + 1))) :=
  ⟨by simp⟩

/-- A finite measure on the circle is determined by the law of the turn. -/
theorem ext_turn (hx : x ∈ boundaryCircle) {μ₁ μ₂ : Measure ℂ} (h1 : μ₁ boundaryCircleᶜ = 0)
    (h2 : μ₂ boundaryCircleᶜ = 0) (h : μ₁.map (turn x) = μ₂.map (turn x)) : μ₁ = μ₂ := by
  have key : ∀ μ : Measure ℂ, μ boundaryCircleᶜ = 0 →
      (μ.map (turn x)).map (circleFrom x) = μ := by
    intro μ hμ
    rw [Measure.map_map (continuous_circleFrom x).measurable (measurable_turn_right x)]
    have : (circleFrom x ∘ turn x) =ᵐ[μ] id := by
      have h3 : ∀ᵐ z ∂μ, z ∈ boundaryCircle := hμ
      filter_upwards [h3] with z hz
      exact circleFrom_turn hx hz
    rw [Measure.map_congr this, Measure.map_id]
  rw [← key μ₁ h1, h, key μ₂ h2]

theorem isProbabilityMeasure_map' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

theorem law_zero (hs : 0 < s) (H : CircleLength ν s) (hx : x ∈ boundaryCircle) :
    (volume.restrict (Ico (0 : ℝ) 1)).map (boundaryLabel ν x) = lengthProbability ν := by
  have hm := (label_cont hs H hx).measurable
  have hP := prob_length hs H
  have hV : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) := by
    simpa using prob_unit 0
  have hl : lengthProbability ν boundaryCircleᶜ = 0 := by
    rw [lengthProbability, Measure.smul_apply, H.1, smul_zero]
  have hl' : (volume.restrict (Ico (0 : ℝ) 1)).map (boundaryLabel ν x) boundaryCircleᶜ = 0 := by
    rw [Measure.map_apply hm measurableSet_circle.compl]
    convert measure_empty (μ := volume.restrict (Ico (0 : ℝ) 1))
    ext t
    simpa using label_mem ν hx t
  refine ext_turn hx hl' hl ?_
  have ht := measurable_turn_right x
  have : IsProbabilityMeasure ((volume.restrict (Ico (0 : ℝ) 1)).map (boundaryLabel ν x)) :=
    isProbabilityMeasure_map' hm.aemeasurable
  have i1 : IsProbabilityMeasure
      (((volume.restrict (Ico (0 : ℝ) 1)).map (boundaryLabel ν x)).map (turn x)) :=
    isProbabilityMeasure_map' ht.aemeasurable
  have i2 : IsProbabilityMeasure ((lengthProbability ν).map (turn x)) :=
    isProbabilityMeasure_map' ht.aemeasurable
  refine Measure.ext_of_Iic _ _ fun u => ?_
  rcases lt_or_ge u 0 with hu | hu
  · have e : turn x ⁻¹' Iic u = ∅ := by
      ext z; simpa using hu.trans_le (turn_mem x z).1
    rw [Measure.map_apply ht measurableSet_Iic, Measure.map_apply ht measurableSet_Iic, e]
    simp
  rcases lt_or_ge u 1 with hu1 | hu1
  swap
  · have e : turn x ⁻¹' Iic u = univ := by
      ext z; simpa using ((turn_mem x z).2.le.trans hu1)
    rw [Measure.map_apply ht measurableSet_Iic, Measure.map_apply ht measurableSet_Iic, e,
      measure_univ, measure_univ]
  have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu, hu1.le⟩
  have hG := cdf_mem (x := x) hs H hu'
  have hG1 := cdf_lt_one hs H hx ⟨hu, hu1⟩
  have e1 : ((volume.restrict (Ico (0 : ℝ) 1)).map (boundaryLabel ν x)).map (turn x) (Iic u) =
      ENNReal.ofReal (cdf ν s x u) := by
    rw [Measure.map_apply ht measurableSet_Iic, Measure.map_apply hm (ht measurableSet_Iic),
      Measure.restrict_apply (hm (ht measurableSet_Iic))]
    have : boundaryLabel ν x ⁻¹' (turn x ⁻¹' Iic u) ∩ Ico 0 1 = Icc 0 (cdf ν s x u) := by
      ext t
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ico, mem_Icc]
      have h0 : ∀ ht : t ∈ Ico (0 : ℝ) 1, (turn x (boundaryLabel ν x t) ≤ u ↔ t ≤ cdf ν s x u) := by
        intro ht
        have h1 := turn_mem x (boundaryLabel ν x t)
        rw [← (cdf_strict hs H hx).le_iff_le ⟨h1.1, h1.2.le⟩ hu', turn_label hs H hx ht]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2.1, (h0 h2).1 h1⟩
      · rintro ⟨h1, h2⟩
        have h3 : t ∈ Ico (0 : ℝ) 1 := ⟨h1, h2.trans_lt hG1⟩
        exact ⟨(h0 h3).2 h2, h3⟩
    rw [this, Real.volume_Icc, sub_zero]
  have e2 : (lengthProbability ν).map (turn x) (Iic u) = ENNReal.ofReal (cdf ν s x u) := by
    have h1 : ν.map (turn x) (Iic u) = ν (initialArc x u) := by
      rw [← Iio_union_right, arc_map H]
      refine le_antisymm ((measure_union_le _ _).trans ?_) (measure_mono subset_union_left)
      rw [map_turn_noAtom H hx, add_zero]
    rw [lengthProbability, Measure.map_smul _ ht.aemeasurable, Measure.smul_apply, h1, arc_eq hs H, H.2.1,
      smul_eq_mul, mul_comm, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hs,
      mul_div_cancel_right₀ _ hs.ne']
  rw [e1, e2]

theorem law_shift (hs : 0 < s) (H : CircleLength ν s) (hx : x ∈ boundaryCircle) (a : ℝ) :
    (volume.restrict (Ico (0 : ℝ) 1)).map (fun u => boundaryLabel ν x (u + a)) =
      lengthProbability ν := by
  rw [← law_zero hs H hx]
  have hm := (label_cont hs H hx).measurable
  have hm' : Measurable fun u => boundaryLabel ν x (u + a) := hm.comp (measurable_id.add_const a)
  ext B hB
  rw [Measure.map_apply hm' hB, Measure.map_apply hm hB,
    Measure.restrict_apply (hm' hB), Measure.restrict_apply (hm hB)]
  have h1 : (fun u => boundaryLabel ν x (u + a)) ⁻¹' B ∩ Ico 0 1 =
      (fun u => u + a) ⁻¹' (boundaryLabel ν x ⁻¹' B ∩ Ico a (a + 1)) := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Ico]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
  rw [h1, measure_preimage_add_right]
  have ae : ∀ c : ℝ, volume (boundaryLabel ν x ⁻¹' B ∩ Ico c (c + 1)) =
      volume (boundaryLabel ν x ⁻¹' B ∩ Ioc c (c + 1)) := fun c =>
    by
      refine measure_congr ?_
      filter_upwards [(Ico_ae_eq_Ioc (μ := volume) (a := c) (b := c + 1)).mem_iff] with u hu
      exact propext (and_congr_right fun _ => hu)
  have h2 := ae 0
  rw [zero_add] at h2
  rw [ae a, h2]
  have h3 := (isAddFundamentalDomain_Ioc (zero_lt_one' ℝ) a).measure_set_eq
    (isAddFundamentalDomain_Ioc (zero_lt_one' ℝ) 0) (hm hB) (by
      rintro ⟨g, hg⟩
      obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hg
      ext u
      have := (label_periodic ν x).zsmul n u
      simp only [mem_preimage, AddSubgroup.mk_vadd, vadd_eq_add]
      rw [add_comm, this])
  rwa [zero_add] at h3

/-! ## Arcs -/

theorem arc_param (hx : x ∈ boundaryCircle) (a : ℝ) {t : ℝ} (ht : t ≤ 1) :
    initialArc (circleFrom x a) t = circleFrom x '' Ico a (a + t) := by
  ext z
  constructor
  · rintro ⟨hz, h⟩
    refine ⟨a + turn (circleFrom x a) z, ⟨by linarith [(turn_mem (circleFrom x a) z).1], by linarith⟩, ?_⟩
    rw [← circleFrom_add, circleFrom_turn (circleFrom_mem hx a) hz]
  · rintro ⟨b, hb, rfl⟩
    refine ⟨circleFrom_mem hx b, ?_⟩
    rw [turn_param hx ⟨hb.1, by linarith [hb.2]⟩]
    linarith [hb.2]

theorem closure_arc (hx : x ∈ boundaryCircle) (a : ℝ) {t : ℝ} (ht : t ≤ 1) :
    closure (initialArc (circleFrom x a) t) ⊆ circleFrom x '' Icc a (a + t) := by
  rw [arc_param hx a ht]
  exact closure_minimal (image_mono Ico_subset_Icc_self)
    (isCompact_Icc.image (continuous_circleFrom x)).isClosed

theorem closure_arc_mass (H : CircleLength ν s) (hx : x ∈ boundaryCircle) (a : ℝ) {t : ℝ}
    (ht : t ≤ 1) : ν (closure (initialArc (circleFrom x a) t)) ≤ ν (initialArc (circleFrom x a) t) := by
  have h : closure (initialArc (circleFrom x a) t) ⊆
      initialArc (circleFrom x a) t ∪ {circleFrom x (a + t)} := by
    intro z hz
    obtain ⟨b, hb, rfl⟩ := closure_arc hx a ht hz
    rcases hb.2.lt_or_eq with h | h
    · rw [arc_param hx a ht]; exact Or.inl ⟨b, ⟨hb.1, h⟩, rfl⟩
    · exact Or.inr (by rw [h]; rfl)
  refine (measure_mono h).trans ((measure_union_le _ _).trans ?_)
  rw [H.2.2.1, add_zero]

/-- The length of an arc is the increment of the lift, also when it crosses the origin. -/
theorem arc_mass (hs : 0 < s) (H : CircleLength ν s) (hx : x ∈ boundaryCircle) (a : ℝ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ν (initialArc (circleFrom x a) t) =
      ENNReal.ofReal ((lift ν s x (a + t) - lift ν s x a) * s) := by
  have hL := lift_strictMono hs H hx
  have h1 : ν (initialArc (circleFrom x a) t) =
      lengthProbability ν (initialArc (circleFrom x a) t) * ENNReal.ofReal s := by
    rw [lengthProbability, Measure.smul_apply, smul_eq_mul, H.2.1, mul_comm, ← mul_assoc,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hs).ne' ENNReal.ofReal_ne_top, one_mul]
  have hm' : Measurable fun u => boundaryLabel ν x (u + lift ν s x a) :=
    (label_cont hs H hx).measurable.comp (measurable_id.add_const _)
  have h2 : lengthProbability ν (initialArc (circleFrom x a) t) =
      ENNReal.ofReal (lift ν s x (a + t) - lift ν s x a) := by
    rw [← law_shift hs H hx (lift ν s x a), Measure.map_apply hm' (measurableSet_arc _ _),
      Measure.restrict_apply (hm' (measurableSet_arc _ _))]
    have : (fun u => boundaryLabel ν x (u + lift ν s x a)) ⁻¹' initialArc (circleFrom x a) t ∩
        Ico 0 1 = Ico 0 (lift ν s x (a + t) - lift ν s x a) := by
      ext p
      obtain ⟨b, hb⟩ := lift_surj hs H hx (p + lift ν s x a)
      have ha1 := lift_add_one (ν := ν) (s := s) (x := x) a
      have hle : lift ν s x (a + t) ≤ lift ν s x a + 1 := by
        rw [← ha1]; exact hL.monotone (by linarith [ht.2])
      have key : p ∈ Ico (0 : ℝ) 1 →
          (boundaryLabel ν x (p + lift ν s x a) ∈ initialArc (circleFrom x a) t ↔
            p < lift ν s x (a + t) - lift ν s x a) := by
        intro hp
        have h3 : a ≤ b := hL.le_iff_le.1 (by linarith [hp.1])
        have h4 : b < a + 1 := hL.lt_iff_lt.1 (by linarith [hp.2])
        rw [← hb, label_lift hs H hx]
        have h5 : b < a + t ↔ p + lift ν s x a < lift ν s x (a + t) := by
          rw [← hb]; exact hL.lt_iff_lt.symm
        constructor
        · rintro ⟨-, h6⟩
          rw [turn_param hx ⟨h3, h4⟩] at h6
          linarith [h5.1 (by linarith)]
        · intro h6
          refine ⟨circleFrom_mem hx b, ?_⟩
          rw [turn_param hx ⟨h3, h4⟩]
          linarith [h5.2 (by linarith)]
      constructor
      · rintro ⟨h3, h4⟩; exact ⟨h4.1, (key h4).1 h3⟩
      · rintro ⟨h3, h4⟩
        have h5 : p ∈ Ico (0 : ℝ) 1 := ⟨h3, by linarith⟩
        exact ⟨(key h5).2 h4, h5⟩
    rw [this, Real.volume_Ico, sub_zero]
  rw [h1, h2, ENNReal.ofReal_mul (sub_nonneg.2 (hL.monotone (by linarith [ht.1])))]

/-! ## The grid -/

/-- Arcs of `k` grid steps are covered by `k + 1` grid steps, starting at a grid point. -/
theorem grid_cover_general (hs : 0 < s) (H : CircleLength ν s) (hx : x ∈ boundaryCircle) {N k : ℕ}
    (hN : k + 1 < N) (u : ℝ) {A : Set ℂ} (hA : ShortArc ν ((k : ℝ) / (N : ℝ)) A) : ∃ j : Fin N,
      let a := boundaryLabel ν x (u + (j : ℕ) / (N : ℝ))
      let b := boundaryLabel ν x (u + ((j : ℕ) + (k + 1)) / (N : ℝ))
      A ⊆ closure (initialArc a (turn a b)) ∧
        ν (closure (initialArc a (turn a b))) ≤ ENNReal.ofReal ((k + 1) * s / N) := by
  have hL := lift_strictMono hs H hx
  have hN0 : 0 < N := by omega
  have hNr : (k : ℝ) + 1 < N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN0
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨⟨c, hc, t, ht, rfl⟩, hm⟩ := hA
  -- the parameter of the first point of the arc
  set β := turn x c
  have hβ : circleFrom x β = c := circleFrom_turn hx hc
  rw [← hβ] at hm ⊢
  have hsmall : lift ν s x (β + t) ≤ lift ν s x β + k / N := by
    have h1 := (measure_mono subset_closure).trans hm
    rw [arc_mass hs H hx β ht, H.2.1, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity), mul_le_mul_iff_left₀ hs] at h1
    linarith
  set m : ℤ := ⌊(N : ℝ) * (lift ν s x β - u)⌋
  have hm1 : u + m / N ≤ lift ν s x β := by
    have := Int.floor_le ((N : ℝ) * (lift ν s x β - u))
    have h2 : (m : ℝ) / N ≤ lift ν s x β - u := by rw [div_le_iff₀ hNp]; linarith
    linarith
  have hm2 : lift ν s x β + k / N < u + (m + (k + 1)) / N := by
    have := Int.lt_floor_add_one ((N : ℝ) * (lift ν s x β - u))
    have h2 : lift ν s x β - u < ((m : ℝ) + 1) / N := by rw [lt_div_iff₀ hNp]; linarith
    have h3 : ((m : ℝ) + (k + 1)) / N = (m + 1) / N + k / N := by ring
    linarith
  have hNz : (N : ℤ) ≠ 0 := by exact_mod_cast hN0.ne'
  have hr0 := Int.emod_nonneg m hNz
  have hr1 := Int.emod_lt_of_pos m (by exact_mod_cast hN0 : (0 : ℤ) < N)
  refine ⟨⟨(m % N).toNat, by omega⟩, ?_⟩
  have hj : (((m % N).toNat : ℕ) : ℝ) = m - N * (m / N : ℤ) := by
    have h1 : (((m % N).toNat : ℕ) : ℤ) = m - N * (m / N) := by
      rw [Int.toNat_of_nonneg hr0, Int.emod_def]
    exact_mod_cast h1
  have shift : ∀ d : ℝ, boundaryLabel ν x (u + (((m % N).toNat : ℕ) + d) / (N : ℝ)) =
      boundaryLabel ν x (u + (m + d) / N) := by
    intro d
    have h1 := (label_periodic ν x).int_mul (m / N) (u + (((m % N).toNat : ℕ) + d) / (N : ℝ))
    rw [← h1, hj]
    congr 1
    field_simp
    ring
  obtain ⟨α, hα⟩ := lift_surj hs H hx (u + m / N)
  obtain ⟨α', hα'⟩ := lift_surj hs H hx (u + (m + (k + 1)) / N)
  have ea : boundaryLabel ν x (u + (((m % N).toNat : ℕ) : ℝ) / (N : ℝ)) = circleFrom x α := by
    have := shift 0
    rw [add_zero, add_zero] at this
    rw [this, ← hα, label_lift hs H hx]
  have eb : boundaryLabel ν x (u + ((((m % N).toNat : ℕ) : ℝ) + (k + 1)) / (N : ℝ)) =
      circleFrom x α' := by rw [shift (k + 1), ← hα', label_lift hs H hx]
  have hdiff : u + (m + (k + 1)) / N = (u + m / N) + (k + 1) / N := by ring
  have h2N : ((k : ℝ) + 1) / N < 1 := by rw [div_lt_one hNp]; linarith
  have h2N0 : (0 : ℝ) < ((k : ℝ) + 1) / N := by positivity
  have hαα' : α < α' := hL.lt_iff_lt.1 (by rw [hα, hα']; linarith)
  have hα'1 : α' < α + 1 := hL.lt_iff_lt.1 (by rw [hα', lift_add_one, hα]; linarith)
  have hαβ : α ≤ β := hL.le_iff_le.1 (by rw [hα]; exact hm1)
  have hβα' : β + t < α' := hL.lt_iff_lt.1 (by rw [hα']; linarith)
  simp only [ea, eb]
  rw [turn_param hx ⟨hαα'.le, hα'1⟩]
  have hτ : α' - α ≤ 1 := by linarith
  constructor
  · refine Subset.trans ?_ subset_closure
    refine (closure_arc hx β ht.2).trans ?_
    rw [arc_param hx α hτ]
    refine image_mono fun b hb => ⟨hαβ.trans hb.1, ?_⟩
    linarith [hb.2]
  · refine (closure_arc_mass H hx α hτ).trans ?_
    rw [arc_mass hs H hx α ⟨by linarith, hτ⟩]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [add_sub_cancel, hα, hα', hdiff]
    ring

/-- Repair for the use in `U4_7_grid`: arcs of relative length at
most 2/N, `16 ≤ N`, are covered by three steps, of relative length at most 3/16 < 1/4. -/
def GridRotationFine : Prop :=
  ∀ (ν : Measure ℂ) (s : ℝ), 0 < s → CircleLength ν s → ∀ N : ℕ, 16 ≤ N →
    (∀ j : Fin N,
      Measurable (fun u : ℝ => boundaryLabel ν (-1) (u + (j : ℕ) / (N : ℝ))) ∧
      (volume.restrict (Ico (0 : ℝ) 1)).map
        (fun u => boundaryLabel ν (-1) (u + (j : ℕ) / (N : ℝ))) = lengthProbability ν) ∧
    ∀ u : ℝ, ∀ A : Set ℂ, ShortArc ν (2 / (N : ℝ)) A → ∃ j : Fin N,
      let a := boundaryLabel ν (-1) (u + (j : ℕ) / (N : ℝ))
      let b := boundaryLabel ν (-1) (u + ((j : ℕ) + 3) / (N : ℝ))
      A ⊆ closure (initialArc a (turn a b)) ∧
        ν (closure (initialArc a (turn a b))) ≤ ENNReal.ofReal (3 * s / N)

theorem base_mem : (-1 : ℂ) ∈ boundaryCircle := by simp [boundaryCircle]

theorem grid_law (hs : 0 < s) (H : CircleLength ν s) (c : ℝ) :
    Measurable (fun u : ℝ => boundaryLabel ν (-1) (u + c)) ∧
      (volume.restrict (Ico (0 : ℝ) 1)).map (fun u => boundaryLabel ν (-1) (u + c)) =
        lengthProbability ν :=
  ⟨(label_cont hs H base_mem).measurable.comp (measurable_id.add_const _),
    law_shift hs H base_mem _⟩

theorem gridRotationFine : GridRotationFine := by
  intro ν s hs H N hN
  refine ⟨fun j => grid_law hs H _, fun u A hA => ?_⟩
  have h := grid_cover_general hs H base_mem (N := N) (k := 2) (by omega) u (by exact_mod_cast hA)
  norm_num at h ⊢
  exact h

theorem U4_7_grid_rotation_of : CriticalFK.S06.U4_7_grid_rotation := by
  intro ν s hs H N hN
  refine ⟨fun j => grid_law hs H _, fun u A hA => ?_⟩
  have h := grid_cover_general hs H base_mem (N := N) (k := 1) (by omega) u (by exact_mod_cast hA)
  norm_num at h ⊢
  exact h

end CriticalFK.P121
