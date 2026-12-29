import CriticalFK.P435Test

/-! P435, second cut, part 6: the readings `run (et s) k (bt s k (tl l))` of a chain (points of the ray sampled by the length from the start of the
chain) determine the ordered chain of beads. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.S05M5
open MoT.POIA (nexp nexp_add nexp_le_one measurable_nexp nexp_zero nexp_nsmul nexp_ne_top nexp_injective)
open scoped ENNReal NNReal Classical unitInterval

namespace CriticalFK.P435

variable {s : Side} {g g' : HField}

/-- What is needed of a chain: a length on the ray `s` in every bead, different labels, finite total length. -/
structure Chn (s : Side) (r : RawChain HField) : Prop where
  ray : ∀ i : Occ r, Ry s (ob r i)
  tot : ∑' n, S05M5.len (et s) r n < ⊤
  inj : ∀ i j : Occ r, lab r i = lab r j → i = j

theorem Ry.et_pos (H : Ry s g) : 0 < et s g :=
  (H.full' isOpen_Ioi ⟨1, show (0 : ℝ) < 1 from one_pos⟩ subset_rfl).trans_le (measure_mono (subset_univ _))

theorem Chn.tidy {r : RawChain HField} (H : Chn s r) : S05M5.Tidy (et s) r where
  pos i := (H.ray i).et_pos
  fin i := (ENNReal.tsum_le_tsum fun j => by split_ifs; exacts [le_rfl, bot_le]).trans_lt H.tot
  inj := H.inj

/-- The length up to `y` increases strictly. -/
theorem Ry.eu_lt (H : Ry s g) {a b : ℝ} (ha : 0 < a) (hab : a < b) : eu s a g < eu s b g := by
  unfold eu
  have h1 := H.full' isOpen_Ioo (nonempty_Ioo.2 hab) (fun x hx => ha.trans hx.1)
  have h2 : el s g (Iio a) + el s g (Ioo a b) ≤ el s g (Iio b) := by
    rw [← measure_union (show Disjoint (Iio a) (Ioo a b) from disjoint_left.2 fun x hx hx' => lt_asymm hx hx'.1) measurableSet_Ioo]
    exact measure_mono (union_subset (Iio_subset_Iio hab.le) fun x hx => hx.2)
  exact (ENNReal.lt_add_right (measure_ne_top _ _) h1.ne').trans_le h2

theorem Ry.dl_inj (H : Ry s g) : InjOn (fun a : ℝ => dl a g) (Ioi 0) := by
  have key : ∀ a b : ℝ, 0 < a → a < b → dl a g ≠ dl b g := fun a b ha hab e => by
    have h1 := H.eu_dil ha 1
    rw [e, H.eu_dil (ha.trans hab), mul_one, mul_one] at h1
    exact (H.eu_lt ha hab).ne' h1
  intro a ha b hb e
  rcases lt_trichotomy a b with h | h | h
  · exact absurd e (key a b ha h)
  · exact h
  · exact absurd e.symm (key b a hb h)

/-! ## The measure of the readings -/

/-- The point at distance `y` of a bead which starts at `p`: its position and the field in its chart. -/
def pnt (s : Side) (p : ℝ≥0∞) (g : HField) (y : ℝ) : ℝ≥0∞ × HField := (p + eu s y g, dp y g)

theorem measurable_pnt (s : Side) (p : ℝ≥0∞) (g : HField) : Measurable (pnt s p g) := by
  have h1 : Measurable fun y : ℝ => eu s y g :=
    Measurable.comp (g := fun q : HField × ℝ => eu s q.2 q.1) (f := fun y : ℝ => (g, y)) (measurable_eu s) measurable_prodMk_left
  exact (h1.const_add p).prodMk (measurable_dp1 g)

/-- All points of the chain. -/
def lam (s : Side) (r : RawChain HField) : Measure (ℝ≥0∞ × HField) :=
  Measure.sum fun i : Occ r => (el s (ob r i)).map (pnt s (S05M5.pre (et s) r i) (ob r i))

variable {r r' : RawChain HField}

theorem lam_int (s : Side) (r : RawChain HField) (k : ℕ) {Θ : HField → ℝ≥0∞} (hΘ : Measurable Θ) :
    ∫⁻ q, nexp (k * q.1) * Θ q.2 ∂lam s r = rawRun (et s) k (bt s k Θ) r := by
  have mt : Measurable fun q : ℝ≥0∞ × HField => nexp (k * q.1) * Θ q.2 :=
    (measurable_nexp.comp (measurable_fst.const_mul _)).mul (hΘ.comp measurable_snd)
  unfold lam rawRun
  rw [lintegral_sum_measure, tsum_occ r fun n hn => by rw [len_none hn, mul_zero]]
  refine tsum_congr fun i => ?_
  rw [lintegral_map mt (measurable_pnt _ _ _), len_occ, bt, ← lintegral_const_mul']
  · refine lintegral_congr fun y => ?_
    show nexp (k * (_ + eu s y _)) * Θ (dp y _) = _
    rw [mul_add, nexp_add, mul_assoc]
  · exact nexp_ne_top _

theorem lam_fin (H : Chn s r) : IsFiniteMeasure (lam s r) := ⟨by
  have h := lam_int s r 0 (Θ := fun _ => 1) measurable_const
  simp only [Nat.cast_zero, zero_mul, nexp_zero, one_mul, lintegral_const] at h
  rw [h]
  refine lt_of_eq_of_lt (tsum_congr fun n => ?_) H.tot
  rw [Nat.cast_zero, zero_mul, nexp_zero, one_mul]
  congr 1; funext g; simp [bt, et]⟩

/-- The points of one bead. -/
def seg (s : Side) (p : ℝ≥0∞) (g : HField) : Set (ℝ≥0∞ × HField) := pnt s p g '' Ioi 0

theorem Ry.seg_meas (H : Ry s g) (p : ℝ≥0∞) : MeasurableSet (seg s p g) := by
  have := std_field
  refine measurableSet_Ioi.image_of_measurable_injOn (measurable_pnt s p g) fun a ha b hb e => H.dl_inj ha hb ?_
  have h := congrArg Prod.snd e
  simpa only [pnt, dp_eq (show 0 < a from ha), dp_eq (show 0 < b from hb)] using h

/-- Almost every point lies in a bead. -/
theorem lam_seg (H : Chn s r) : lam s r (⋃ i : Occ r, seg s (S05M5.pre (et s) r i) (ob r i))ᶜ = 0 := by
  have hm : MeasurableSet (⋃ i : Occ r, seg s (S05M5.pre (et s) r i) (ob r i)) := MeasurableSet.iUnion fun i => (H.ray i).seg_meas _
  unfold lam
  rw [Measure.sum_apply _ hm.compl, ENNReal.tsum_eq_zero]
  intro i
  rw [Measure.map_apply (measurable_pnt _ _ _) hm.compl]
  have h2 : pnt s (S05M5.pre (et s) r i) (ob r i) ⁻¹' (⋃ i : Occ r, seg s (S05M5.pre (et s) r i) (ob r i))ᶜ ⊆ (Ioi 0)ᶜ :=
    fun y hy hy' => hy (mem_iUnion.2 ⟨i, y, hy', rfl⟩)
  exact measure_mono_null h2 (el_off s _)

/-- A common point of two beads: same start, same surface. -/
theorem seg_common (H : Ry s g) (H' : Ry s g') {p p' : ℝ≥0∞} {y y' : ℝ} (hy : 0 < y) (hy' : 0 < y') (e : pnt s p g y = pnt s p' g' y') :
    p = p' ∧ Bead.of 2 g = Bead.of 2 g' := by
  have h1 : dp y g = dp y' g' := congrArg Prod.snd e
  have h2 : p + eu s y g = p' + eu s y' g' := congrArg Prod.fst e
  rw [dp_eq hy, dp_eq hy'] at h1
  have h3 : eu s y g = eu s y' g' := by
    have a := H.eu_dil hy 1
    have b := H'.eu_dil hy' 1
    rw [mul_one] at a b
    rw [← a, ← b, h1]
  rw [h3] at h2
  exact ⟨(ENNReal.add_left_inj (measure_ne_top _ _)).1 h2, by rw [← of_dl hy, ← of_dl hy' g', h1]⟩

theorem match_one (H : Chn s r) (H' : Chn s r') (h : lam s r = lam s r') (i : Occ r) :
    ∃ j : Occ r', S05M5.pre (et s) r i = S05M5.pre (et s) r' j ∧ Bead.of 2 (ob r i) = Bead.of 2 (ob r' j) := by
  have hm : MeasurableSet (⋃ i : Occ r', seg s (S05M5.pre (et s) r' i) (ob r' i)) := MeasurableSet.iUnion fun i => (H'.ray i).seg_meas _
  have h1 := lam_seg H'
  rw [← h] at h1
  unfold lam at h1
  rw [Measure.sum_apply _ hm.compl, ENNReal.tsum_eq_zero] at h1
  have h2 := h1 i
  rw [Measure.map_apply (measurable_pnt _ _ _) hm.compl] at h2
  have : (ae (el s (ob r i))).NeBot := ae_neBot.2 fun h => (H.ray i).et_pos.ne' (by unfold et; rw [h]; rfl)
  obtain ⟨y, hy, hy'⟩ := ((show ∀ᵐ y ∂el s (ob r i), pnt s (S05M5.pre (et s) r i) (ob r i) y ∈ ⋃ i : Occ r', seg s (S05M5.pre (et s) r' i) (ob r' i) from
    mem_ae_iff.2 h2).and (el_pos s _)).exists
  obtain ⟨j, y', hj, e⟩ := mem_iUnion.1 hy
  exact ⟨j, seg_common (H.ray i) (H'.ray j) hy' hj e.symm⟩

/-- **The readings by length determine the chain.** -/
theorem chain_ext (H : Chn s r) (H' : Chn s r') (h : ∀ k l, rawRun (et s) k (bt s k (tl l)) r = rawRun (et s) k (bt s k (tl l)) r') :
    plainBeads 2 r = plainBeads 2 r' := by
  have := lam_fin H
  have := lam_fin H'
  have e : lam s r = lam s r' := pair_ext fun k l => by rw [lam_int s r k (measurable_tl l), lam_int s r' k (measurable_tl l)]; exact h k l
  choose f hf1 hf2 using match_one H H' e
  have hp : ∀ {r : RawChain HField}, Chn s r → ∀ i j : Occ r, S05M5.pre (et s) r i = S05M5.pre (et s) r j → i = j := fun {r} H i j h => by
    have h1 := (S05M5.pre_lt_iff H.tidy i j).not.1 (by rw [h]; exact lt_irrefl _)
    have h2 := (S05M5.pre_lt_iff H.tidy j i).not.1 (by rw [h]; exact lt_irrefl _)
    exact H.inj i j (le_antisymm (not_lt.1 h2) (not_lt.1 h1))
  have hb : Function.Bijective f := by
    refine ⟨fun i j hij => hp H i j (by rw [hf1, hf1, hij]), fun j => ?_⟩
    obtain ⟨i, h1, -⟩ := match_one H' H e.symm j
    exact ⟨i, hp H' _ _ (by rw [← hf1, h1])⟩
  refine Quotient.sound (sameChain_of_iso ((occMap (Bead.of 2) r).symm.trans ((Equiv.ofBijective f hb).trans (occMap (Bead.of 2) r'))) (fun j => ?_)
    fun i j => ?_)
  · obtain ⟨j, rfl⟩ := (occMap (Bead.of 2) r).surjective j
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [ob_map, ob_map]; exact hf2 j
  · obtain ⟨i, rfl⟩ := (occMap (Bead.of 2) r).surjective i
    obtain ⟨j, rfl⟩ := (occMap (Bead.of 2) r).surjective j
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    have hl : ∀ (u : RawChain HField) (i : Occ u), lab (u.map (Bead.of 2)) (occMap (Bead.of 2) u i) = lab u i := fun u i => lab_map (Bead.of 2) u i
    rw [hl, hl, hl, hl, ← S05M5.pre_lt_iff H.tidy, ← S05M5.pre_lt_iff H'.tidy, hf1, hf1]; rfl

end CriticalFK.P435
