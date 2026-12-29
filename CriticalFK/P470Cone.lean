import CriticalFK.P470Corner
import CriticalFK.P470Path
import CriticalFK.P143Transfer
import CriticalFK.S44Splits

/-! P470: the split at a first passage avoids a null set of ratios. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P470
open F04 (positiveQuadrant CadlagPath IsCauchyPairLaw survivingDensity)
open S05 (LengthPath sideValue total)
open S07 (cornerLaw rawCauchyLaw CornerPath)
open P156 (dz dl dz_quad)
open P143 (stop measurable_stop)

/-- The path from `z`. -/
def tr (z : ℝ × ℝ) (w : LengthPath) : LengthPath := P143.trans z w
theorem tr_val (z : ℝ × ℝ) (w : LengthPath) (t : ℝ≥0) : (tr z w).val t = z + w.val t := rfl

/-- The ratio of a split. -/
def ratio (z : ℝ × ℝ) : ℝ := z.1 / (z.1 + z.2)

/-- The paths whose value at the first passage has its ratio in `B`. -/
def Hb (a : Bool) (r : ℝ) (B : Set ℝ) : Set LengthPath :=
  {v | ∃ e, IsHit a r v e ∧ v.val e ∈ positiveQuadrant ∧ ratio (v.val e) ∈ B}

theorem measurable_ratio : Measurable ratio := measurable_fst.div (measurable_fst.add measurable_snd)
theorem measurableSet_quad : MeasurableSet positiveQuadrant :=
  (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_const measurable_snd)

theorem measurableSet_Hb (a : Bool) (r : ℝ) {B : Set ℝ} (hB : MeasurableSet B) : MeasurableSet (Hb a r B) := by
  have e : Hb a r B = {v | hit a r v < ⊤} ∩ (fun v : LengthPath => v.val (hit a r v).toNNReal) ⁻¹' (positiveQuadrant ∩ ratio ⁻¹' B) := by
    ext v
    constructor
    · rintro ⟨e, h1, h2, h3⟩
      have h := hit_eq.2 h1
      refine ⟨show hit a r v < ⊤ by rw [h]; exact ENNReal.coe_lt_top, ?_⟩
      show v.val (hit a r v).toNNReal ∈ positiveQuadrant ∩ ratio ⁻¹' B
      rw [h, ENNReal.toNNReal_coe]; exact ⟨h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨_, hit_eq.1 (ENNReal.coe_toNNReal (ne_of_lt h1)).symm, h2, h3⟩
  rw [e]
  exact (measurableSet_lt (measurable_hit a r) measurable_const).inter
    ((P104.measurable_eval measurable_id (measurable_hit a r).ennreal_toNNReal) (measurableSet_quad.inter (measurable_ratio hB)))

/-! ### The raw pair -/

/-- For a fixed raw path only a null set of starts is bad. -/
theorem start_null (a : Bool) (r : ℝ) {B : Set ℝ} (hB : MeasurableSet B) (h0 : volume B = 0) (w : LengthPath) :
    volume {z : ℝ × ℝ | tr z w ∈ Hb a r B} = 0 := by
  have hm : MeasurableSet {z : ℝ × ℝ | tr z w ∈ Hb a r B} := by
    refine (measurable_lp (f := fun z : ℝ × ℝ => tr z w) fun t => ?_) (measurableSet_Hb a r hB)
    exact measurable_id.add_const (w.val t)
  -- the image of `B`
  have key : ∀ f : ℝ → ℝ, DifferentiableOn ℝ f (Ioo 0 1) → ∀ S : Set ℝ, (∀ β ∈ S, ∃ t ∈ B ∩ Ioo 0 1, f t = β) → volume S = 0 := by
    intro f hf S hS
    refine measure_mono_null (t := f '' (B ∩ Ioo 0 1)) (fun β hβ => hS β hβ) ?_
    exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (hf.mono inter_subset_right) (measure_mono_null inter_subset_left h0)
  rw [Measure.volume_eq_prod]
  cases a
  · rw [Measure.measure_prod_null hm]
    refine ae_of_all _ fun α => ?_
    show volume {β : ℝ | tr (α, β) w ∈ Hb false r B} = 0
    rcases Set.eq_empty_or_nonempty {β : ℝ | tr (α, β) w ∈ Hb false r B} with h | ⟨β₀, e₀, h1, -, -⟩
    · rw [h]; exact measure_empty
    refine key (fun t => (α + (w.val e₀).1) * (1 - t) / t - (w.val e₀).2) ?_ _ ?_
    · intro t ht
      have : t ≠ 0 := ht.1.ne'
      exact (((differentiableAt_const _).mul ((differentiableAt_const _).sub differentiableAt_id)).div differentiableAt_id this |>.sub
        (differentiableAt_const _)).differentiableWithinAt
    · rintro β ⟨e, k1, ⟨k2, k3⟩, k4⟩
      obtain rfl : e = e₀ := IsHit.uniq (a := false) (r := r) (v := tr (α, β₀) w) k1 h1
      change 0 < α + (w.val e).1 at k2
      change 0 < β + (w.val e).2 at k3
      refine ⟨_, ⟨k4, ?_⟩, ?_⟩
      · show (α + (w.val e).1) / ((α + (w.val e).1) + (β + (w.val e).2)) ∈ _
        exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
      · show (α + (w.val e).1) * (1 - (α + (w.val e).1) / ((α + (w.val e).1) + (β + (w.val e).2))) / ((α + (w.val e).1) / ((α + (w.val e).1) + (β + (w.val e).2))) - _ = β
        have h5 := k2.ne'
        have h6 : (α + (w.val e).1) + (β + (w.val e).2) ≠ 0 := by positivity
        field_simp
        ring
  · have hsw := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).measure_preimage hm.nullMeasurableSet
    rw [← hsw, Measure.measure_prod_null (measurable_swap hm)]
    refine ae_of_all _ fun α => ?_
    show volume {β : ℝ | tr (β, α) w ∈ Hb true r B} = 0
    rcases Set.eq_empty_or_nonempty {β : ℝ | tr (β, α) w ∈ Hb true r B} with h | ⟨β₀, e₀, h1, -, -⟩
    · rw [h]; exact measure_empty
    refine key (fun t => (α + (w.val e₀).2) * t / (1 - t) - (w.val e₀).1) ?_ _ ?_
    · intro t ht
      have : 1 - t ≠ 0 := by have := ht.2; linarith
      exact (((differentiableAt_const _).mul differentiableAt_id).div ((differentiableAt_const _).sub differentiableAt_id) this |>.sub
        (differentiableAt_const _)).differentiableWithinAt
    · rintro β ⟨e, k1, ⟨k2, k3⟩, k4⟩
      obtain rfl : e = e₀ := IsHit.uniq (a := true) (r := r) (v := tr (β₀, α) w) k1 h1
      change 0 < β + (w.val e).1 at k2
      change 0 < α + (w.val e).2 at k3
      refine ⟨_, ⟨k4, ?_⟩, ?_⟩
      · show (β + (w.val e).1) / ((β + (w.val e).1) + (α + (w.val e).2)) ∈ _
        exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
      · show (α + (w.val e).2) * ((β + (w.val e).1) / ((β + (w.val e).1) + (α + (w.val e).2))) / (1 - (β + (w.val e).1) / ((β + (w.val e).1) + (α + (w.val e).2))) - _ = β
        have h5 := k3.ne'
        have h6 : (β + (w.val e).1) + (α + (w.val e).2) ≠ 0 := by positivity
        have h7 : 1 - (β + (w.val e).1) / ((β + (w.val e).1) + (α + (w.val e).2)) = (α + (w.val e).2) / ((β + (w.val e).1) + (α + (w.val e).2)) := by
          field_simp; ring
        rw [h7]
        field_simp
        ring

theorem hb_scale {l : ℝ≥0} (hl : 0 < l) (a : Bool) (r : ℝ) (B : Set ℝ) {v v' : LengthPath} (h : ∀ t, v'.val (l * t) = dz l (v.val t)) :
    v' ∈ Hb a r B ↔ v ∈ Hb a r B := by
  have hl' : (0 : ℝ) < l := hl
  have hs : ∀ t, sideValue (v'.val (l * t)) a = l * sideValue (v.val t) a := fun t => by rw [h]; cases a <;> rfl
  have h0 : sideValue (v'.val 0) a = l * sideValue (v.val 0) a := by have := hs 0; rwa [mul_zero] at this
  have hi : ∀ e, IsHit a r v' (l * e) ↔ IsHit a r v e := by
    intro e
    unfold IsHit
    rw [hs, h0, mul_left_comm]
    refine and_congr (mul_lt_mul_iff_right₀ hl') ⟨fun k s hs' => ?_, fun k s hs' => ?_⟩
    · have := k (l * s) ((mul_lt_mul_iff_right₀ hl).2 hs')
      rw [hs] at this
      exact (mul_le_mul_iff_right₀ hl').1 this
    · have e1 : s = l * (s / l) := (mul_div_cancel₀ s hl.ne').symm
      rw [e1, hs]
      refine mul_le_mul_of_nonneg_left (k _ ?_) hl'.le
      exact (div_lt_iff₀' hl).2 hs'
  have hr : ∀ x : ℝ × ℝ, ratio (dz l x) = ratio x := fun x => by
    show l * x.1 / (l * x.1 + l * x.2) = _
    rw [← mul_add, mul_div_mul_left _ _ hl'.ne']; rfl
  constructor
  · rintro ⟨e, h1, h2, h3⟩
    have e1 : e = l * (e / l) := (mul_div_cancel₀ e hl.ne').symm
    rw [e1] at h1 h2 h3
    rw [h] at h2 h3
    exact ⟨_, (hi _).1 h1, (dz_quad hl _).1 h2, by rwa [hr] at h3⟩
  · rintro ⟨e, h1, h2, h3⟩
    exact ⟨l * e, (hi e).2 h1, by rw [h]; exact (dz_quad hl _).2 h2, by rw [h, hr]; exact h3⟩

/-- For almost every ratio and every total length the raw path avoids the bad set. -/
theorem raw_null (a : Bool) (r : ℝ) {B : Set ℝ} (hB : MeasurableSet B) (h0 : volume B = 0) :
    S44.ForSplits fun z => rawCauchyLaw {w | tr z w ∈ Hb a r B} = 0 := by
  have hP := P164.rawCauchyLaw_spec
  have := hP.1
  refine S44.forSplits_of_scale (fun l hl z _ hz => ?_) ?_
  · have hl2 : (0 : ℝ≥0) < l.toNNReal := Real.toNNReal_pos.2 hl
    have hc : (l.toNNReal : ℝ) = l := Real.coe_toNNReal l hl.le
    have e : (l * z.1, l * z.2) = dz l.toNNReal z := by unfold dz; rw [hc]
    have m : ∀ z, MeasurableSet {w : LengthPath | tr z w ∈ Hb a r B} := fun z => (P143.measurable_trans z) (measurableSet_Hb a r hB)
    rw [e]
    conv_lhs => rw [← P156.raw_scale hP hl2]
    rw [Measure.map_apply (P156.measurable_dl hl2) (m _), ← hz]
    congr 1
    ext w
    exact hb_scale hl2 a r B fun t => P156.dl_val hl2 z w t
  · have hm : MeasurableSet {p : (ℝ × ℝ) × LengthPath | tr p.1 p.2 ∈ Hb a r B} := by
      refine (measurable_lp (f := fun p : (ℝ × ℝ) × LengthPath => tr p.1 p.2) fun t => ?_) (measurableSet_Hb a r hB)
      exact measurable_fst.add (P104.measurable_eval measurable_snd measurable_const)
    refine ae_restrict_of_ae ?_
    have h1 : ((volume : Measure (ℝ × ℝ)).prod rawCauchyLaw) {p | tr p.1 p.2 ∈ Hb a r B} = 0 := by
      rw [Measure.prod_apply_symm hm]
      exact (lintegral_congr fun w => start_null a r hB h0 w).trans lintegral_zero
    exact (Measure.measure_prod_null hm).1 h1

/-! ### The law of the lengths -/

/-- The value at the first passage has a good ratio. -/
theorem corner_null (a : Bool) (r : ℝ) {B : Set ℝ} (hB : MeasurableSet B) {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant)
    (h : rawCauchyLaw {w | tr z w ∈ Hb a r B} = 0) :
    ∀ᵐ v ∂cornerLaw z, ∀ e : ℝ≥0, IsHit a r v.2 e → (e : ℝ≥0∞) < v.1 → ratio (v.2.val e) ∉ B := by
  have hQ := P229.cornerLaw_spec hz
  have hP := P164.rawCauchyLaw_spec
  have := hQ.1; have := hP.1
  have hstop : ∀ (q : ℝ≥0) (v : LengthPath) (t : ℝ≥0), (stop q v).val t = v.val (min t q) := fun q v t => rfl
  have hag : ∀ (q : ℝ≥0) (v : LengthPath), Agree q v (stop q v) := fun q v t ht => by rw [hstop, min_eq_left ht]
  have key : ∀ q : ℝ≥0, ∀ᵐ v ∂cornerLaw z, (q : ℝ≥0∞) < v.1 → stop q v.2 ∉ Hb a r B := by
    intro q
    have hm1 : Measurable fun v : CornerPath => stop q v.2 := (measurable_stop q).comp measurable_snd
    have hm2 : Measurable fun w => stop q (P143.trans z w) := (measurable_stop q).comp (P143.measurable_trans z)
    have e : ((cornerLaw z).restrict {v | (q : ℝ≥0∞) < v.1}).map (fun v => stop q v.2) =
        (rawCauchyLaw.withDensity (survivingDensity z q)).map fun w => stop q (P143.trans z w) := by
      apply P143.ext_val
      rw [Measure.map_map measurable_subtype_coe hm1, Measure.map_map measurable_subtype_coe hm2]
      exact hQ.2.2.2 q
    have hE := measurableSet_Hb a r hB
    have hz0 : ((cornerLaw z).restrict {v | (q : ℝ≥0∞) < v.1}).map (fun v => stop q v.2) (Hb a r B) = 0 := by
      rw [e, Measure.map_apply hm2 hE]
      apply withDensity_absolutelyContinuous
      refine measure_mono_null ?_ h
      rintro w ⟨e, h1, h2, h3⟩
      have heq : e ≤ q := by
        by_contra hc
        have hc := not_le.1 hc
        have h4 := h1.2 q hc
        have h5 : (stop q (P143.trans z w)).val e = (stop q (P143.trans z w)).val q := by rw [hstop, hstop, min_eq_right hc.le, min_self]
        have h6 := h1.1
        rw [h5] at h6
        exact absurd h6 (not_lt.2 h4)
      have h7 := (hag q (P143.trans z w)).mono heq
      exact ⟨e, h1.agree h7.symm, by rw [show (tr z w).val e = _ from h7 e le_rfl]; exact h2, by rw [show (tr z w).val e = _ from h7 e le_rfl]; exact h3⟩
    have h1 := ae_of_ae_map hm1.aemeasurable (measure_eq_zero_iff_ae_notMem.1 hz0)
    exact (ae_restrict_iff' (measurableSet_lt measurable_const measurable_fst)).1 h1
  have key2 := ae_all_iff.2 fun q : ℚ => key (Real.toNNReal q)
  filter_upwards [key2, hQ.2.2.1] with v hv hp e he hlt hB'
  obtain ⟨n, -, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hlt
  have h7 := (hag (Real.toNNReal n) v.2).mono (ENNReal.coe_lt_coe.1 h1).le
  exact hv n h2 ⟨e, he.agree h7, by rw [← h7 e le_rfl]; exact hp.2.2.2.1 e hlt, by rw [← h7 e le_rfl]; exact hB'⟩

/-! ### A closed null set -/

abbrev Frac := {q : ℚ // 0 < q ∧ q < 1}

/-- What a set `B` of bad ratios asks of the ratio `u`. -/
structure Avoid (B : Set ℝ) (u : ℝ) : Prop where
  hit : ∀ (a : Bool) (r : Frac), ∀ s : ℝ, 0 < s → ∀ᵐ v ∂cornerLaw (s * u, s * (1 - u)), ∀ e : ℝ≥0, IsHit a (r.1 : ℝ) v.2 e →
    (e : ℝ≥0∞) < v.1 → ratio (v.2.val e) ∉ B
  left : ∀ r : Frac, (1 - (r.1 : ℝ)) * u ∉ B
  right : ∀ r : Frac, 1 - (1 - (r.1 : ℝ)) * (1 - u) ∉ B

theorem avoid_ae {B : Set ℝ} (hB : MeasurableSet B) (h0 : volume B = 0) : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), Avoid B u := by
  have h1 : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), ∀ (a : Bool) (r : Frac), rawCauchyLaw {w | tr (1 * u, 1 * (1 - u)) w ∈ Hb a (r.1 : ℝ) B} = 0 :=
    ae_all_iff.2 fun a => ae_all_iff.2 fun r => raw_null a _ hB h0 1 one_pos
  have hpos : ∀ r : Frac, (0 : ℝ) < 1 - (r.1 : ℝ) := fun r => by
    have : (r.1 : ℝ) < 1 := by exact_mod_cast r.2.2
    linarith
  have h2 : ∀ r : Frac, ∀ᵐ u : ℝ, (1 - (r.1 : ℝ)) * u ∉ B := fun r => by
    have : Measure.QuasiMeasurePreserving (fun u : ℝ => (1 - (r.1 : ℝ)) * u) volume volume :=
      ⟨measurable_const_mul _, by
        rw [Real.map_volume_mul_left (hpos r).ne']; exact Measure.smul_absolutelyContinuous⟩
    exact this.ae (measure_eq_zero_iff_ae_notMem.1 h0)
  have h3 : ∀ r : Frac, ∀ᵐ u : ℝ, 1 - (1 - (r.1 : ℝ)) * (1 - u) ∉ B := fun r => by
    have e : (fun u : ℝ => 1 - (1 - (r.1 : ℝ)) * (1 - u)) = fun u => (r.1 : ℝ) + (1 - (r.1 : ℝ)) * u := by funext u; ring
    have : Measure.QuasiMeasurePreserving (fun u : ℝ => (1 - (r.1 : ℝ)) * u) volume volume :=
      ⟨measurable_const_mul _, by
        rw [Real.map_volume_mul_left (hpos r).ne']; exact Measure.smul_absolutelyContinuous⟩
    have h4 := ((measurePreserving_add_left volume (r.1 : ℝ)).quasiMeasurePreserving.comp this).ae (measure_eq_zero_iff_ae_notMem.1 h0)
    filter_upwards [h4] with u hu
    rw [congrFun e u]; exact hu
  filter_upwards [h1, ae_restrict_of_ae (ae_all_iff.2 h2), ae_restrict_of_ae (ae_all_iff.2 h3), ae_restrict_mem measurableSet_Ioo] with u k1 k2 k3 hu
  refine ⟨fun a r s hs => ?_, k2, k3⟩
  have hz : ∀ s : ℝ, 0 < s → (s * u, s * (1 - u)) ∈ positiveQuadrant := fun s hs => ⟨mul_pos hs hu.1, mul_pos hs (by linarith [hu.2])⟩
  have hP := P164.rawCauchyLaw_spec
  refine corner_null a _ hB (hz s hs) ?_
  have hl2 : (0 : ℝ≥0) < s.toNNReal := Real.toNNReal_pos.2 hs
  have hc : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.le
  have e : (s * u, s * (1 - u)) = dz s.toNNReal (1 * u, 1 * (1 - u)) := by unfold dz; rw [hc]; simp
  have m : ∀ z, MeasurableSet {w : LengthPath | tr z w ∈ Hb a (r.1 : ℝ) B} := fun z => (P143.measurable_trans z) (measurableSet_Hb a _ hB)
  rw [e]
  conv_lhs => rw [← P156.raw_scale hP hl2]
  rw [Measure.map_apply (P156.measurable_dl hl2) (m _), ← k1 a r]
  congr 1
  ext w
  exact hb_scale hl2 a _ B fun t => P156.dl_val hl2 _ w t

/-- **A null set of ratios which no first passage and no change of the target enters.** -/
theorem closed_null {B₀ : Set ℝ} (h0 : volume B₀ = 0) : ∃ B : Set ℝ, B₀ ⊆ B ∧ MeasurableSet B ∧ volume B = 0 ∧
    ∀ u ∈ Ioo (0 : ℝ) 1, u ∉ B → Avoid B u := by
  let nx : Set ℝ → Set ℝ := fun B => toMeasurable volume (B ∪ {u | u ∈ Ioo (0 : ℝ) 1 ∧ ¬ Avoid B u})
  let C : ℕ → Set ℝ := fun n => nx^[n] (toMeasurable volume B₀)
  have hC : ∀ n, MeasurableSet (C n) ∧ volume (C n) = 0 := by
    intro n
    induction n with
    | zero => exact ⟨measurableSet_toMeasurable _ _, by show volume (toMeasurable volume B₀) = 0; rw [measure_toMeasurable, h0]⟩
    | succ n ih =>
      have e : C (n + 1) = nx (C n) := Function.iterate_succ_apply' nx n _
      rw [e]
      refine ⟨measurableSet_toMeasurable _ _, ?_⟩
      show volume (toMeasurable volume _) = 0
      rw [measure_toMeasurable]
      refine measure_union_null ih.2 ?_
      have := (ae_restrict_iff' measurableSet_Ioo).1 (avoid_ae ih.1 ih.2)
      refine measure_mono_null (fun u hu => ?_) this
      exact fun h => hu.2 (h hu.1)
  have hsub : ∀ n u, u ∈ Ioo (0 : ℝ) 1 → u ∉ C (n + 1) → Avoid (C n) u := by
    intro n u hu hn
    by_contra hc
    have e : C (n + 1) = nx (C n) := Function.iterate_succ_apply' nx n _
    exact hn (e ▸ subset_toMeasurable _ _ (Or.inr ⟨hu, hc⟩))
  refine ⟨⋃ n, C n, (subset_toMeasurable _ _).trans (subset_iUnion C 0), .iUnion fun n => (hC n).1, measure_iUnion_null fun n => (hC n).2,
    fun u hu hn => ?_⟩
  have hA : ∀ n, Avoid (C n) u := fun n => hsub n u hu fun h => hn (mem_iUnion.2 ⟨_, h⟩)
  refine ⟨fun a r s hs => ?_, fun r h => ?_, fun r h => ?_⟩
  · filter_upwards [ae_all_iff.2 fun n => (hA n).hit a r s hs] with v hv e h1 h2 h3
    obtain ⟨n, hn⟩ := mem_iUnion.1 h3
    exact hv n e h1 h2 hn
  · obtain ⟨n, hn⟩ := mem_iUnion.1 h
    exact (hA n).left r hn
  · obtain ⟨n, hn⟩ := mem_iUnion.1 h
    exact (hA n).right r hn

end CriticalFK.P470
