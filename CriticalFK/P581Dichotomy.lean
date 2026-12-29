import CriticalFK.P581Unit
import CriticalFK.P581Half

/-! P581: distances which are read behind the aperture of a positive half do not depend on the level,
so by stationarity and recurrence their rescaled limits are zero or infinite (pp. 183--184). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P581
open I01

variable {c : S20.ScaleParameters} {buffers : S19.Buffers} {s : ℕ → S20.LargeParameters}
  {interval : ℕ → ℕ}

/-- Base `a` of a sampled point as a natural number. -/
def base (p : ℕ × Point c) (a : Fin c.moment) : ℕ := (p.2.1.2 a).toNat

theorem near_placed (hb : buffers.Admissible) (hs : S20.AdmissibleSequence c s) (j : ℕ) {K : ℝ}
    (hK : 1 ≤ K) (x : PassageArray c.moment) : ∀ᶠ p in near c buffers s interval x, ∀ a,
      ((base p a : ℕ) : ℤ) = p.2.1.2 a ∧
      P580.Placed p.2.1.1.main (base p a) j (rad s p) (unit s p) K :=
  near_ev (Q := fun n z => ∀ a, ((z.1.2 a).toNat : ℤ) = z.1.2 a ∧
      P580.Placed z.1.1.main ((z.1.2 a).toNat : ℤ) j (levelTime c (s n) z.2)
        (levelPerimeter c (s n) z.2) K) (supp_placed hb hs j hK) x

/-- The positive half on a large range, with bounds. -/
theorem near_half (hb : buffers.Admissible) (hs : S20.AdmissibleSequence c s)
    (x : PassageArray c.moment) (a : Fin c.moment) {b : S21.Bit} (hF : S20.FiniteCore (x 0 a).main)
    (hT : S20.TangentPositive (x 0 a).main b) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (J : ℕ) :
    ∃ j ≥ J, ∃ M : ℝ, 0 < M ∧ ∀ᶠ p in near c buffers s interval x,
      ((base p a : ℕ) : ℤ) = p.2.1.2 a ∧
      P580.Placed p.2.1.1.main (base p a) j (rad s p) (unit s p) (2*M+4) ∧
      ∀ m : ℕ, δ * rad s p ≤ m → (m:ℝ) ≤ S20.windowOuter j * rad s p →
        0 < P580.incr (labelPath p.2.1.1.main) (base p a) b m ∧
          (P580.incr (labelPath p.2.1.1.main) (base p a) b m : ℝ) < M * unit s p := by
  obtain ⟨n,hn⟩ := exists_nat_ge (1/δ)
  set j := max n J with hj
  have hjδ : S20.windowInner j ≤ δ := by
    unfold S20.windowInner
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hδ] at hn
    have : (n:ℝ) ≤ j := by exact_mod_cast le_max_left _ _
    nlinarith
  obtain ⟨M,hM,hB⟩ := P580.near_bound (hF.1 j)
  refine ⟨j, le_max_right _ _, M, hM, ?_⟩
  filter_upwards [near_placed (interval := interval) hb hs j (K := 2*M+4) (by linarith) x,
    near_main (buffers := buffers) (interval := interval) hs x a (hB.and (near_positive hF.1 hT j hδ hδ1)),
    rad_large (buffers := buffers) (interval := interval) hs 1 x] with p h1 h2 h3
  obtain ⟨h4,h5⟩ := h1 a
  rw [← h4] at h2
  refine ⟨h4,h5,fun m h6 h7 => ⟨h2.2 m h6 h7, (abs_lt.1 (h2.1 b m ?_ h7)).2⟩⟩
  have h8 : S20.windowInner j * rad s p ≤ m :=
    (mul_le_mul_of_nonneg_right hjδ (by linarith)).trans h6
  exact Nat.floor_le_of_le h8

/-- The aperture of a label behind a sampled base, seen from distance `r`. -/
def apert (p : ℕ × Point c) (a : Fin c.moment) (i : Fin 2) (past : Bool) (r : ℝ) : Aperture :=
  p.2.1.1.trace.aperture (p.2.1.1.trace.label (base p a) i) past
    (if past then base p a - ⌈r⌉₊ else base p a + ⌈r⌉₊)

theorem near_same (hb : buffers.Admissible) (hs : S20.AdmissibleSequence c s)
    (x : PassageArray c.moment) (a : Fin c.moment) {b : S21.Bit} (hF : S20.FiniteCore (x 0 a).main)
    (hT : S20.TangentPositive (x 0 a).main b) (m : ℕ) : ∀ᶠ p in near c buffers s interval x,
      apert p a b.coordinate (!b.forward) (levelTime c (s p.1) (p.2.2+m)) =
        apert p a b.coordinate (!b.forward) (rad s p) := by
  have hR := ratio_ge hs
  have hRm : (1:ℝ) ≤ (c.shellRatio:ℝ)^m := one_le_pow₀ (by linarith)
  have hRp : (0:ℝ) < (c.shellRatio:ℝ)^m := by linarith
  obtain ⟨j,hj,M,-,h⟩ := near_half (interval := interval) hb hs x a hF hT (δ := ((c.shellRatio:ℝ)^m)⁻¹)
    (by positivity) (inv_le_one_of_one_le₀ hRm) 1
  filter_upwards [h, rad_large (buffers := buffers) (interval := interval) hs 1 x] with p ⟨_,h2,h3⟩ h4
  have e : levelTime c (s p.1) (p.2.2+m) = ((c.shellRatio:ℝ)^m)⁻¹ * rad s p := by
    unfold rad; rw [← level_shift hR (s p.1) p.2.2 m]; field_simp
  have hle : levelTime c (s p.1) (p.2.2+m) ≤ rad s p := by
    rw [e]; exact mul_le_of_le_one_left (by linarith) (inv_le_one_of_one_le₀ hRm)
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have h5 : (⌈rad s p⌉₊:ℝ) ≤ S20.windowOuter j * rad s p := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ rad s p)
    unfold S20.windowOuter; nlinarith
  refine same_aperture b h2 le_rfl (Nat.ceil_mono hle) (fun k h6 h7 => h3 k ?_ ?_) h5
  · rw [← e]; exact Nat.ceil_le.1 h6
  · exact (Nat.cast_le.2 h7).trans h5

/-- Rescaling of a distance which is read behind the aperture. -/
theorem rescale {P P' : ℝ} (hP : 0 < P) (hP' : 0 < P') (y : ℝ≥0∞) :
    y / ENNReal.ofReal P' = y / ENNReal.ofReal P * ENNReal.ofReal (P/P') := by
  rw [ENNReal.ofReal_div_of_pos hP', div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
    ← mul_assoc _ (ENNReal.ofReal P), ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hP).ne' ENNReal.ofReal_ne_top,
    one_mul]

theorem helper_shift {d : ℕ} (z : HelperSample) (t : Fin d → ℤ) {r r' P P' : ℝ} (hP : 0 < P)
    (hP' : 0 < P') (a : Fin d) (i : Fin 2) (past : Bool) (k : ℕ)
    (h : z.trace.aperture (z.trace.label (t a).toNat i) past
        (if past then (t a).toNat - ⌈r'⌉₊ else (t a).toNat + ⌈r'⌉₊) =
      z.trace.aperture (z.trace.label (t a).toNat i) past
        (if past then (t a).toNat - ⌈r⌉₊ else (t a).toNat + ⌈r⌉₊)) :
    (helperReading z t r' P' a i past k).consumption =
        (helperReading z t r P a i past k).consumption * ENNReal.ofReal (P/P') ∧
      (helperReading z t r' P' a i past k).ladder =
        (helperReading z t r P a i past k).ladder * ENNReal.ofReal (P/P') := by
  have hr : ENNReal.ofReal (P/P') ≠ 0 := (ENNReal.ofReal_pos.2 (div_pos hP hP')).ne'
  have hc : chargeAt z t r' a i past k = chargeAt z t r a i past k := by
    unfold chargeAt; simp only [h]
  unfold helperReading
  simp only [h, hc]
  split
  · simp [noReading, ENNReal.top_mul hr]
  · split
    · exact ⟨rescale hP hP' _, by simp [noReading, ENNReal.top_mul hr]⟩
    · exact ⟨rescale hP hP' _, rescale hP hP' _⟩

/-- Consumption and ladder errors. -/
def dist2 : Bool → HelperReading → ℝ≥0∞
  | true, y => y.consumption
  | false, y => y.ladder

theorem continuous_dist2 (e : Bool) : Continuous (dist2 e) := by
  have h := P574.helperHomeo.continuous.snd.snd.snd.snd.snd.snd
  cases e
  · exact h.snd.snd
  · exact h.fst

/-- The distance at base `a` and shift `m`. -/
def dst {d : ℕ} (e : Bool) (a : Fin d) (b : S21.Bit) (k : Fin (2*d)) (m : ℤ) (x : PassageArray d) : ℝ≥0∞ :=
  dist2 e (((x m a).aperture b.coordinate (!b.forward)).helper k)

theorem continuous_helper {d : ℕ} (k : Fin (2*d)) :
    Continuous fun g : ApertureReading d => g.helper k :=
  (continuous_apply k).comp (P574.apertureHomeo d).continuous.snd.snd.snd

theorem continuous_aperture {d : ℕ} (i : Fin 2) (past : Bool) :
    Continuous fun y : BaseReading d => y.aperture i past :=
  (continuous_apply past).comp ((continuous_apply i).comp (P574.baseHomeo d).continuous.snd)

theorem continuous_dst {d : ℕ} (e : Bool) (a : Fin d) (b : S21.Bit) (k : Fin (2*d)) (m : ℤ) :
    Continuous (dst e a b k m) :=
  (continuous_dist2 e).comp ((continuous_helper k).comp ((continuous_aperture _ _).comp
    ((continuous_apply a).comp (continuous_apply m))))

/-- Exact covariance of the limits. -/
theorem dst_shift (hb : buffers.Admissible) (hs : S20.AdmissibleSequence c s)
    {x : PassageArray c.moment} (hx : (near c buffers s interval x).NeBot) {a : Fin c.moment}
    {b : S21.Bit} (hF : S20.FiniteCore (x 0 a).main) (hT : S20.TangentPositive (x 0 a).main b)
    (e : Bool) (k : Fin (2*c.moment)) (m : ℕ) :
    dst e a b k m x = dst e a b k 0 x * ENNReal.ofReal ((c.shellRatio:ℝ)^m) := by
  have hR := ratio_ge hs
  have hRp : (0:ℝ) < (c.shellRatio:ℝ)^m := by positivity
  have h1 := (((continuous_dst e a b k m).continuousAt (x := x)).tendsto).comp
    (near_reading (buffers := buffers) (s := s) (interval := interval) x)
  have h2 := (((continuous_dst e a b k 0).continuousAt (x := x)).tendsto).comp
    (near_reading (buffers := buffers) (s := s) (interval := interval) x)
  have h3 := ENNReal.Tendsto.mul h2 (Or.inr ENNReal.ofReal_ne_top)
    (ENNReal.tendsto_ofReal (unit_ratio (buffers := buffers) (interval := interval) hs m x))
    (Or.inl (ENNReal.ofReal_pos.2 hRp).ne')
  refine tendsto_nhds_unique (h1.congr' ?_) h3
  have hpos : ∀ᶠ p in near c buffers s interval x, 0 < levelPerimeter c (s p.1) (p.2.2+m) := by
    filter_upwards [(unit_ratio (buffers := buffers) (interval := interval) hs m x).eventually
      (lt_mem_nhds hRp), unit_large (buffers := buffers) (interval := interval) hs 1 x] with p h4 h5
    exact (div_pos_iff_of_pos_left (by linarith)).1 h4
  filter_upwards [near_same (interval := interval) hb hs x a hF hT m, hpos,
    unit_large (buffers := buffers) (interval := interval) hs 1 x] with p h4 h5 h6
  have h7 := helper_shift p.2.1.1 p.2.1.2 (r := rad s p) (r' := levelTime c (s p.1) (p.2.2+m))
    (P := unit s p) (by linarith) h5 a b.coordinate (!b.forward) k h4
  have e0 : dst e a b k 0 (passageReading c (s p.1) p.2) = dist2 e (helperReading p.2.1.1 p.2.1.2
      (rad s p) (unit s p) a b.coordinate (!b.forward) k) := by
    unfold dst; simp only [passageReading, add_zero]; rfl
  change dst e a b k m (passageReading c (s p.1) p.2) =
    dst e a b k 0 (passageReading c (s p.1) p.2) * _
  rw [e0]
  cases e
  · exact h7.2
  · exact h7.1

theorem dichotomy (hb : buffers.Admissible) (hs : S20.AdmissibleSequence c s)
    (hf : PersistentFailure c buffers s interval) {ν : Measure (PassageArray c.moment)}
    (hν : IsPassageExtraction c buffers s interval id ν) :
    ∀ᵐ x ∂ν, ∀ (a : Fin c.moment) (b : S21.Bit) (e : Bool) (k : Fin (2*c.moment)),
      S20.FiniteCore (x 0 a).main → S20.TangentPositive (x 0 a).main b →
        dst e a b k 0 x = 0 ∨ dst e a b k 0 x = ∞ := by
  have := hν.2.1
  have hR := ratio_ge hs
  have hT : MeasurePreserving shift ν ν := ⟨continuous_shift.measurable, shift_invariant hs hf hν⟩
  have hN := near_neBot hs hf hν
  rw [ae_all_iff]; intro a
  rw [ae_all_iff]; intro b
  rw [ae_all_iff]; intro e
  rw [ae_all_iff]; intro k
  have hm : Measurable fun x : PassageArray c.moment => (x 0 a).main :=
    (P574.continuous_main.comp ((continuous_apply a).comp (continuous_apply 0))).measurable
  let E : ℚ → Set (PassageArray c.moment) := fun q => {x | (S20.FiniteCore (x 0 a).main ∧
    S20.TangentPositive (x 0 a).main b) ∧ ENNReal.ofReal q ≤ dst e a b k 0 x ∧
      dst e a b k 0 x < ENNReal.ofReal (2*q)}
  have hE : ∀ q : {q : ℚ // 0 < q}, ν (E q) = 0 := by
    intro q
    have hq : (0:ℝ) < (q.1:ℝ) := by exact_mod_cast q.2
    refine null_of_recur hT ?_ fun m hm0 => ?_
    · exact ((hm P574.measurableSet_finite).inter (hm (P574.measurableSet_positive b))).inter
        ((measurableSet_le measurable_const (continuous_dst e a b k 0).measurable).inter
          (measurableSet_lt (continuous_dst e a b k 0).measurable measurable_const))
    · refine measure_mono_null (fun x hx => ?_) hN
      obtain ⟨⟨⟨h1,h2⟩,h3,-⟩,⟨-,-,h5⟩⟩ := hx
      intro hx'
      have h6 := dst_shift (interval := interval) hb hs hx' h1 h2 e k m
      have h7 : dst e a b k 0 (shift^[m] x) = dst e a b k m x := by
        unfold dst; rw [shift_iterate, zero_add]
      rw [h7, h6] at h5
      refine absurd h5 (not_lt.2 ?_)
      rw [mul_comm (2:ℝ), ENNReal.ofReal_mul hq.le]
      exact mul_le_mul' h3 (ENNReal.ofReal_le_ofReal (hR.trans (le_self_pow₀ (by linarith) hm0)))
  have h := ae_all_iff.2 fun q => measure_eq_zero_iff_ae_notMem.1 (hE q)
  filter_upwards [h] with x hx h1 h2
  by_contra h0
  rw [not_or] at h0
  set y := (dst e a b k 0 x).toReal
  have hy : 0 < y := ENNReal.toReal_pos h0.1 h0.2
  obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn (show y/2 < y by linarith)
  have hq0 : (0:ℝ) < q := by linarith
  refine hx ⟨q, by exact_mod_cast hq0⟩ ⟨⟨h1,h2⟩, ?_, ?_⟩
  · rw [← ENNReal.ofReal_toReal h0.2]; exact ENNReal.ofReal_le_ofReal hq2.le
  · rw [← ENNReal.ofReal_toReal h0.2]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by change y < _; linarith)

end CriticalFK.P581
