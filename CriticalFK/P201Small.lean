import CriticalFK.P201Hyp
import CriticalFK.P201Int

/-! P201: **a domain with a small area has no large cell, with a large probability**; and in every domain
with a finite area almost surely the set of points which see a large cell has a finite hyperbolic area. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P201
open CriticalFK.P25 hiding Typed

/-- A cell whose image has a diameter of at least `r`. -/
def Lg (D : Set ℂ) (F : ℂ → ℂ) (r : ℝ) : Prop :=
  ∃ u ∈ D, ∃ v ∈ connectedComponentIn D u, r ≤ ‖F u - F v‖

/-- The point `z` sees a large cell. -/
def Bad (D : Set ℂ) (F : ℂ → ℂ) (θ r : ℝ) (z : ℂ) : Prop :=
  r < kap θ * sz F z ∨ Cross D z.re (4 * z.im) (farR F θ r z)

theorem bad_of_sees {D : Set ℂ} {F : ℂ → ℂ} {θ r : ℝ} {u v z : ℂ} (hu : u ∈ D)
    (hv : v ∈ connectedComponentIn D u) (h : Sees F θ r u v z) : Bad D F θ r z := by
  have hvD := connectedComponentIn_subset _ _ hv
  have hu' : u ∈ connectedComponentIn D v := by
    rw [← connectedComponentIn_eq hv]; exact mem_connectedComponentIn hu
  rcases h with h | ⟨h1 | h1, h2 | h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨u, hu, u, mem_connectedComponentIn hu, h1, h2⟩
  · exact Or.inr ⟨u, hu, v, hv, h1, h2⟩
  · exact Or.inr ⟨v, hvD, u, hu', h1, h2⟩
  · exact Or.inr ⟨v, hvD, v, mem_connectedComponentIn hvD, h1, h2⟩

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {D : Ω → Set ℂ} {m : Ω → ℂ → ℝ} {α C : ℝ}

omit [StandardBorelSpace Ω] [IsProbabilityMeasure P] in
/-- The relation "in the same cell" is measurable. -/
theorem meas_same {a b : ℝ} (hR : Rgn P a b D m) {u v : ℂ} (hu : u ∈ H) (hv : v ∈ H) :
    MeasurableSet {ω | v ∈ connectedComponentIn (D ω) u} := by
  obtain ⟨φ, hφ⟩ := exists_chart bd_dWin
  let s : ℕ → ℂ := fun n => if n = 0 then u else v
  have hs : ∀ i, s i ∈ H := fun i => by simp only [s]; split_ifs <;> assumption
  have h1 : Measurable fun ω => LC dWin (fun i => φ (s i)) (0 + 0) (mkL dWin φ 0 (D ω) (m ω)) :=
    (meas_LC _ _ _).comp (hR.measL hφ 0)
  have e : ∀ ω, LC dWin (fun i => φ (s i)) (0 + 0) (mkL dWin φ 0 (D ω) (m ω)) = Cd s 0 (D ω) (m ω) := fun ω =>
    LC_mk hφ (hR.op ω) (hR.sub ω) (hR.two ω) (hR.lc ω) hs fun _ => rfl
  have h2 := h1 (meas_r1 0 1)
  convert h2 using 1
  ext ω
  show _ ↔ (LC dWin (fun i => φ (s i)) (0 + 0) (mkL dWin φ 0 (D ω) (m ω))).1 0 1
  rw [e]; rfl

theorem meas_farR (F : ℂ → ℂ) (θ r : ℝ) : Measurable (farR F θ r) := by
  unfold farR
  exact Complex.measurable_im.mul (((measurable_const.div ((meas_sz F).const_mul _))).pow_const _)

omit [StandardBorelSpace Ω] [IsProbabilityMeasure P] in
/-- Joint measurability. -/
theorem meas_bad {a b : ℝ} (hR : Rgn P a b D m) (F : ℂ → ℂ) (θ r : ℝ) :
    MeasurableSet {q : Ω × ℂ | Bad (D q.1) F θ r q.2} := by
  obtain ⟨s, hs, -⟩ := exists_dq I_mem_H
  have e : {q : Ω × ℂ | Bad (D q.1) F θ r q.2} = {q : Ω × ℂ | r < kap θ * sz F q.2} ∪ ⋃ (i : ℕ) (j : ℕ),
      ({q : Ω × ℂ | dist (s i) (q.2.re : ℂ) < 4 * q.2.im ∧ farR F θ r q.2 < dist (s j) (q.2.re : ℂ)} ∩
        Prod.fst ⁻¹' {ω | s j ∈ connectedComponentIn (D ω) (s i)}) := by
    ext q
    simp only [Bad, cross_iff hs (hR.op _) (hR.sub _), mem_ofPred_eq, mem_union, mem_iUnion, mem_inter_iff,
      mem_preimage]
  have hre : Measurable fun q : Ω × ℂ => (q.2.re : ℂ) :=
    Complex.measurable_ofReal.comp (Complex.measurable_re.comp measurable_snd)
  have him : Measurable fun q : Ω × ℂ => q.2.im := Complex.measurable_im.comp measurable_snd
  rw [e]
  refine (measurableSet_lt measurable_const (((meas_sz F).comp measurable_snd).const_mul _)).union
    (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => ?_)
  exact ((measurableSet_lt (measurable_const.dist hre) (him.const_mul 4)).inter
    (measurableSet_lt ((meas_farR F θ r).comp measurable_snd) (measurable_const.dist hre))).inter
    (measurable_fst (meas_same hR (hs.mem i) (hs.mem j)))

/-- The constant of the area estimate. -/
def Kc (α C : ℝ) : ℝ := (16 * C + 1) * kap (α / 4) ^ 2

theorem Kc_nonneg (hE : Est α C) : 0 ≤ Kc α C := by have := hE.one; unfold Kc; positivity

/-- The probability that a point sees a large cell. -/
theorem prob_bad (hE : Est α C) {y : ℝ} (hy : y ∈ Xs.X) (hR : Rgn P (2 * lm4 + y) (2 * lm4 - y) D m)
    {F : ℂ → ℂ} (hn : ∀ z ∈ H, deriv F z ≠ 0) {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ H) :
    P {ω | Bad (D ω) F (α / 4) r z} ≤ ENNReal.ofReal (Kc α C / r ^ 2) * ENNReal.ofReal (sz F z ^ 2) := by
  have hC := hE.one
  have hα := hE.pos
  have hα1 := hE.le
  have hz0 : 0 < z.im := hz
  have hκ := kap_pos (by linarith : 0 < α / 4)
  set κ := kap (α / 4) with hκd
  have hs : 0 < sz F z := mul_pos hz0 (norm_pos_iff.2 (hn z hz))
  set t := κ * sz F z / r with ht
  have ht0 : 0 < t := by positivity
  rw [← ENNReal.ofReal_mul (by have := Kc_nonneg hE; positivity)]
  have e0 : Kc α C / r ^ 2 * sz F z ^ 2 = (16 * C + 1) * t ^ 2 := by
    unfold Kc; rw [← hκd, ht]; field_simp
  rw [e0]
  by_cases hc : r < κ * sz F z
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 ≤ t := by rw [ht, one_le_div₀ hr]; exact hc.le
    nlinarith [mul_le_mul h1 h1 zero_le_one ht0.le]
  · have hf : 0 < farR F (α / 4) r z := by unfold farR; positivity
    refine (measure_mono fun ω hω => ?_).trans ((cross_est hE hy hR z.re (ρ := 4 * z.im) (by positivity) hf).trans
      (ENNReal.ofReal_le_ofReal ?_))
    · exact hω.resolve_left hc
    · have e1 : 4 * z.im / farR F (α / 4) r z = 4 * t ^ (4 / α) := by
        unfold farR
        rw [← hκd, show r / (κ * sz F z) = t⁻¹ by rw [ht, inv_div], Real.inv_rpow ht0.le, one_div_div]
        field_simp
      have e2 : (4 * t ^ (4 / α)) ^ (α / 2) = 4 ^ (α / 2) * t ^ 2 := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ht0.le, ← Real.rpow_natCast t 2]
        congr 2
        push_cast; field_simp; norm_num
      have h4 : (4 : ℝ) ^ (α / 2) ≤ 2 := by
        calc (4 : ℝ) ^ (α / 2) ≤ 4 ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := by rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [e1, e2]
      calc 8 * C * (4 ^ (α / 2) * t ^ 2) ≤ 8 * C * (2 * t ^ 2) := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg t]

/-- The mean of the area of the points which see a large cell. -/
theorem int_bad (hE : Est α C) {y : ℝ} (hy : y ∈ Xs.X) (hR : Rgn P (2 * lm4 + y) (2 * lm4 - y) D m)
    {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F H) (hi : InjOn F H) {r : ℝ} (hr : 0 < r) :
    ∫⁻ ω, hyp {z | Bad (D ω) F (α / 4) r z} ∂P ≤ ENNReal.ofReal (Kc α C / r ^ 2) * volume (F '' H) := by
  have := hyp_sigma
  have hn : ∀ z ∈ H, deriv F z ≠ 0 := fun z hz => QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H hd hi hz
  have hm := meas_bad hR F (α / 4) r
  have e1 := Measure.prod_apply (μ := P) (ν := hyp) hm
  have e2 := Measure.prod_apply_symm (μ := P) (ν := hyp) hm
  calc ∫⁻ ω, hyp {z | Bad (D ω) F (α / 4) r z} ∂P = ∫⁻ z, P {ω | Bad (D ω) F (α / 4) r z} ∂hyp :=
        e1.symm.trans e2
    _ ≤ ∫⁻ z, ENNReal.ofReal (Kc α C / r ^ 2) * ENNReal.ofReal (sz F z ^ 2) ∂hyp :=
        lintegral_mono_ae (ae_hyp fun z hz => prob_bad hE hy hR hn hr hz)
    _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, area hd hi]

/-- A large cell is seen from a set of definite area. -/
theorem lg_area (hE : Est α C) {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F H) (hi : InjOn F H) {r : ℝ} (hr : 0 < r)
    {D : Set ℂ} (hDH : D ⊆ H) {u v : ℂ} (hu : u ∈ D) (hv : v ∈ connectedComponentIn D u)
    (h : r ≤ ‖F u - F v‖) : ENNReal.ofReal (1 / 9) ≤ hyp {z | Sees F (α / 4) r u v z} := by
  have hn : ∀ z ∈ H, deriv F z ≠ 0 := fun z hz => QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H hd hi hz
  obtain ⟨z₀, h0, h1⟩ := big_cell hd hi hn (by linarith [hE.pos] : 0 < α / 4) (by linarith [hE.le]) hr
    (hDH hu) (hDH (connectedComponentIn_subset _ _ hv)) h
  exact (hyp_ball h0).trans (measure_mono h1)

/-- **A domain with a small area has no large cell, with a large probability.** -/
theorem prob_lg (hE : Est α C) {y : ℝ} (hy : y ∈ Xs.X) (hR : Rgn P (2 * lm4 + y) (2 * lm4 - y) D m)
    {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F H) (hi : InjOn F H) {r : ℝ} (hr : 0 < r) :
    P {ω | Lg (D ω) F r} ≤ ENNReal.ofReal (9 * Kc α C / r ^ 2) * volume (F '' H) := by
  have := hyp_sigma
  have hsub : {ω | Lg (D ω) F r} ⊆ {ω | ENNReal.ofReal (1 / 9) ≤ hyp {z | Bad (D ω) F (α / 4) r z}} := by
    rintro ω ⟨u, hu, v, hv, h⟩
    exact (lg_area hE hd hi hr (hR.sub ω) hu hv h).trans (measure_mono fun z hz => bad_of_sees hu hv hz)
  have h1 := mul_meas_ge_le_lintegral (μ := P) (measurable_measure_prodMk_left (ν := hyp)
    (meas_bad hR F (α / 4) r)) (ENNReal.ofReal (1 / 9))
  have h2 := h1.trans (int_bad hE hy hR hd hi hr)
  have h9 : ENNReal.ofReal 9 * ENNReal.ofReal (1 / 9) = 1 := by
    rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  calc P {ω | Lg (D ω) F r} ≤ P {ω | ENNReal.ofReal (1 / 9) ≤ hyp {z | Bad (D ω) F (α / 4) r z}} :=
        measure_mono hsub
    _ = ENNReal.ofReal 9 * (ENNReal.ofReal (1 / 9) *
        P {ω | ENNReal.ofReal (1 / 9) ≤ hyp {z | Bad (D ω) F (α / 4) r z}}) := by rw [← mul_assoc, h9, one_mul]
    _ ≤ ENNReal.ofReal 9 * (ENNReal.ofReal (Kc α C / r ^ 2) * volume (F '' H)) :=
        mul_le_mul' le_rfl h2
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; congr 2; ring

/-- Almost surely the points which see a large cell have a finite area. -/
theorem ae_bad (hE : Est α C) {y : ℝ} (hy : y ∈ Xs.X) (hR : Rgn P (2 * lm4 + y) (2 * lm4 - y) D m)
    {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F H) (hi : InjOn F H) (hA : volume (F '' H) ≠ ∞) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂P, hyp {z | Bad (D ω) F (α / 4) r z} < ∞ := by
  have := hyp_sigma
  have h1 := int_bad hE hy hR hd hi hr
  have hm := measurable_measure_prodMk_left (ν := hyp) (meas_bad hR F (α / 4) r)
  generalize volume (F '' H) = A at h1 hA
  have h2 : ENNReal.ofReal (Kc α C / r ^ 2) * A ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA
  exact ae_lt_top hm (ne_top_of_le_ne_top h2 h1)

end CriticalFK.P201
