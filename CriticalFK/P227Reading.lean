import CriticalFK.P227LogTest
import CriticalFK.P212Fibre
import CriticalFK.P201Good

/-! The real height of a layered field is read off the field near the layer, by tests which are
selected from the window V only. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint LQGMetric
open scoped ENNReal Classical
namespace CriticalFK.P227
open S10

abbrev Code := ℕ × ℕ × ℕ
def code (i : ℕ) : Code := Denumerable.ofNat Code i
theorem code_surj (c : Code) : ∃ i, code i = c := ⟨Encodable.encode c, Denumerable.ofNat_encode c⟩
def tst (c : Code) : PlaneTest := avg (rationalPoint c.1) c.2.1 c.2.2

/-- The test c is good at stage n: it lies in the window, starts at the layer, has many scales. -/
def Cnd (V D : Window) (A : Layer) (n : ℕ) (c : Code) : Prop :=
  closedBall (rationalPoint c.1) (2 * rad c.2.1) ⊆ points D ∩ points V ∧
  (A.trace ∩ ball (rationalPoint c.1) (rad (c.2.1 + c.2.2) / 2)).Nonempty ∧ 4 ^ n ≤ c.2.2 + 1

def Fir (V D : Window) (A : Layer) (n i : ℕ) : Prop :=
  Cnd V D A n (code i) ∧ ∀ j < i, ¬ Cnd V D A n (code j)

/-- The residual of the field after its layer. -/
def res (D : Window) (A : Layer) (h : Fld D) (φ : PlaneTest) : ℝ :=
  P211.ev D φ h - ∫ z, layerMean D A z * φ z

def Rd (V D : Window) (A : Layer) (h : Fld D) : Prop :=
  ∀ j : ℕ, ∃ M : ℕ, ∀ n, M ≤ n → ∀ i, Fir V D A n i → |res D A h (tst (code i))| ≤ 1 / ((j : ℝ) + 1)

theorem tst_supp {V D : Window} {A : Layer} {n : ℕ} {c : Code} (h : Cnd V D A n c) :
    tsupport (tst c : ℂ → ℝ) ⊆ points D ∩ points V := by
  intro w hw
  refine h.1 ?_
  rw [mem_closedBall, dist_eq_norm]
  exact (avg_supp _ _ _ hw).2.le

theorem fir_unique {V D : Window} {A : Layer} {n i j : ℕ} (hi : Fir V D A n i) (hj : Fir V D A n j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (hj.2 _ h hi.1).elim
  · exact h
  · exact (hi.2 _ h hj.1).elim

/-- There is a good test at every stage if the layer enters the window. -/
theorem exists_fir {V D : Window} {A : Layer} (h : (A.trace ∩ (points D ∩ points V)).Nonempty) (n : ℕ) :
    ∃ i, Fir V D A n i := by
  obtain ⟨z, hzA, hz⟩ := h
  obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.1 (D.isOpen.inter V.isOpen) z hz
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 3 by positivity) (show (1 / 4 : ℝ) < 1 by norm_num)
  have hk : rad k < ε / 3 := hk
  obtain ⟨q, hq⟩ := P201.rat_dense (z := z) (show 0 < rad (k + 4 ^ n) / 2 from half_pos (rad_pos _))
  have hq' : dist (rationalPoint q) z < rad (k + 4 ^ n) / 2 := hq
  have h1 := rad_anti (Nat.le_add_right k (4 ^ n))
  have h2 := rad_pos k
  have hc : Cnd V D A n (q, k, 4 ^ n) := by
    refine ⟨fun w hw => hs ?_, ⟨z, hzA, ?_⟩, Nat.le_succ _⟩
    · have h3 := dist_triangle w (rationalPoint q) z
      have h4 : dist w (rationalPoint q) ≤ 2 * rad k := hw
      rw [mem_ball]; linarith
    · rw [mem_ball, dist_comm]; exact hq'
  obtain ⟨i, hi⟩ := code_surj (q, k, 4 ^ n)
  have hex : ∃ i, Cnd V D A n (code i) := ⟨i, by rw [hi]; exact hc⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun _ hj => Nat.find_min hex hj⟩

/-- A variable with Gaussian characters is near its mean. -/
theorem gauss_far {Ω : Type} [MeasurableSpace Ω] {κ : Measure Ω} [IsProbabilityMeasure κ]
    {X : Ω → ℝ} (hX : Measurable X) {a v ε : ℝ} (hv : 0 ≤ v) (hε : 0 < ε)
    (h : ∀ t : ℝ, ∫ ω, cis (t * X ω) ∂κ = charGaussian (t * a) (t ^ 2 * v)) :
    κ {ω | ε < |X ω - a|} ≤ ENNReal.ofReal (v / ε ^ 2) := by
  have : IsProbabilityMeasure (κ.map X) := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  have e : κ.map X = gaussianReal a v.toNNReal := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_apply_real, charFun_gaussianReal, integral_map hX.aemeasurable (by fun_prop)]
    have h1 := h t
    unfold cis charGaussian at h1
    simp only [Complex.ofReal_mul] at h1
    rw [h1]; congr 1
    rw [Real.coe_toNNReal v hv]; push_cast; ring
  have h2 : MemLp (fun x : ℝ => x) 2 (gaussianReal a v.toNNReal) := memLp_id_gaussianReal 2
  have h3 := meas_ge_le_variance_div_sq h2 hε
  rw [variance_fun_id_gaussianReal, integral_id_gaussianReal, Real.coe_toNNReal v hv] at h3
  refine le_trans ?_ h3
  rw [← e, Measure.map_apply hX (s := {x : ℝ | ε ≤ |x - a|}) (measurableSet_le measurable_const (measurable_id.sub measurable_const).abs)]
  exact measure_mono fun ω hω => (show ε < |X ω - a| from hω).le

/-- **The reading.** -/
theorem rd_of_char {V D : Window} (hD : ZBAdmissible D) (hne : (points D)ᶜ.Nonempty) {A : Layer}
    (hc : IsPreconnected (A.trace ∪ (points D)ᶜ)) {Q : Measure (Fld D)} [IsProbabilityMeasure Q]
    (hQ : ∀ φ : Test D, ∫ T, cis (T φ) ∂Q =
      charGaussian (∫ z, layerMean D A z * φ z) (greenCov (points D \ A.trace) φ φ)) :
    ∀ᵐ T ∂Q, Rd V D A T := by
  have hG : ∀ n i, Fir V D A n i → Q {T | 1 / ((n : ℝ) + 1) < |res D A T (tst (code i))|} ≤
      ENNReal.ofReal (avC * (((n : ℝ) + 1) ^ 2 * (1 / 4) ^ n)) := fun n i hi => by
    set c := code i with hcdef
    have hs : tsupport (tst c : ℂ → ℝ) ⊆ points D := (tst_supp hi.1).trans inter_subset_left
    set φ := P209.testIn D (tst c) hs with hφ
    have hev : ∀ T, P211.ev D (tst c) T = T φ := fun T => by unfold P211.ev; rw [dite_eq_left hs]
    let O : Window := P201.off D A
    have hOD : O ≤ D := fun z hz => hz.1
    have hv0 : 0 ≤ greenCov (points D \ A.trace) φ φ := Lib.N26_1Fin.greenCov_nonneg hD hOD φ
    have hchar : ∀ t : ℝ, ∫ T, cis (t * T φ) ∂Q =
        charGaussian (t * ∫ z, layerMean D A z * φ z) (t ^ 2 * greenCov (points D \ A.trace) φ φ) := fun t => by
      have h1 := hQ (t • φ)
      have e1 : ∀ T : Fld D, T (t • φ) = t * T φ := fun T => by rw [map_smul]; rfl
      have e2 : ∫ z, layerMean D A z * (t • φ) z = t * ∫ z, layerMean D A z * φ z := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        show layerMean D A z * (t * φ z) = _; ring
      have e3 : greenCov (points D \ A.trace) (t • φ : Test D) (t • φ : Test D) =
          t ^ 2 * greenCov (points D \ A.trace) φ φ := by
        have a1 := Lib.N26_1Fin.greenCov_smul_left hD hOD t φ (t • φ)
        have a2 := Lib.N26_1Fin.greenCov_smul_left hD hOD t φ φ
        have a3 : greenCov (points O) φ (t • φ : Test D) = greenCov (points O) (t • φ : Test D) φ :=
          Lib.N26_1Fin.greenCov_comm hD hOD _ _
        show greenCov (points O) (t • φ : Test D) (t • φ : Test D) = t ^ 2 * greenCov (points O) φ φ
        rw [a1, a3, a2]; ring
      simp only [e1, e2, e3] at h1
      exact h1
    have hcov : greenCov (points D \ A.trace) φ φ ≤ avC / ((c.2.2 : ℝ) + 1) := by
      obtain ⟨x, hxA, hx⟩ := hi.1.2.1
      obtain ⟨y, hy⟩ := hne
      refine avg_cov hD (A := O) hOD hs (K := A.trace ∪ (points D)ᶜ) ?_ hc
        ⟨x, Or.inl hxA, (mem_ball.1 hx).le⟩ ⟨y, Or.inr hy, ?_⟩
      · rintro z (hz | hz) ⟨h1, h2⟩
        · exact h2 hz
        · exact hz h1
      · by_contra hh
        exact hy (hi.1.1 (mem_closedBall.2 (not_le.1 hh).le)).1
    have h4 : (4 : ℝ) ^ n ≤ (c.2.2 : ℝ) + 1 := by exact_mod_cast hi.1.2.2
    have h5 := gauss_far (κ := Q) (X := fun T : Fld D => T φ) (measurable_distOn_apply φ) hv0
      (show 0 < 1 / ((n : ℝ) + 1) by positivity) hchar
    have e5 : {T : Fld D | 1 / ((n : ℝ) + 1) < |res D A T (tst c)|} =
        {T : Fld D | 1 / ((n : ℝ) + 1) < |T φ - ∫ z, layerMean D A z * φ z|} := by
      ext T; show _ < |P211.ev D (tst c) T - _| ↔ _; rw [hev]; rfl
    rw [e5]
    refine h5.trans (ENNReal.ofReal_le_ofReal ?_)
    have h6 : avC / ((c.2.2 : ℝ) + 1) ≤ avC * (1 / 4) ^ n := by
      rw [one_div_pow, ← div_eq_mul_one_div]
      exact div_le_div_of_nonneg_left avC_nonneg (by positivity) h4
    rw [div_le_iff₀ (by positivity)]
    refine (hcov.trans h6).trans (le_of_eq ?_)
    field_simp
  have hsum : Summable fun n : ℕ => avC * (((n : ℝ) + 1) ^ 2 * (1 / 4 : ℝ) ^ n) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 2 (r := (1 / 4 : ℝ)) (by norm_num)
    have h2 := (summable_nat_add_iff 1).2 h1
    refine ((h2.mul_left 4).congr fun n => ?_).mul_left avC
    push_cast; rw [pow_succ (1 / 4 : ℝ)]; ring
  let E : ℕ → Set (Fld D) := fun n => {T | ∃ i, Fir V D A n i ∧ 1 / ((n : ℝ) + 1) < |res D A T (tst (code i))|}
  have hE : ∀ n, Q (E n) ≤ ENNReal.ofReal (avC * (((n : ℝ) + 1) ^ 2 * (1 / 4) ^ n)) := fun n => by
    by_cases h : ∃ i, Fir V D A n i
    · obtain ⟨i, hi⟩ := h
      refine (measure_mono ?_).trans (hG n i hi)
      rintro k ⟨i', hi', hk⟩
      exact fir_unique hi' hi ▸ hk
    · have : E n = ∅ := eq_empty_of_forall_notMem fun k ⟨i, hi, _⟩ => h ⟨i, hi⟩
      rw [this, measure_empty]; exact zero_le
  have hfin : ∑' n, Q (E n) ≠ ∞ := by
    refine ne_of_lt ((ENNReal.tsum_le_tsum hE).trans_lt ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg avC_nonneg (by positivity)) hsum]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_eventually_notMem hfin] with k hk j
  obtain ⟨M, hM⟩ := eventually_atTop.1 hk
  refine ⟨max M j, fun n hn i hi => ?_⟩
  have h1 := fun h => hM n ((le_max_left _ _).trans hn) ⟨i, hi, h⟩
  refine (not_lt.1 h1).trans (one_div_le_one_div_of_le (by positivity) ?_)
  have : (j : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  linarith

/-- **Two layered fields with the same local picture have the same local height.** -/
theorem height_eq {V D D' : Window} {A A' : Layer} {h : Fld D} {h' : Fld D'} (r : Rd V D A h) (r' : Rd V D' A' h')
    (hD : points D ∩ points V = points D' ∩ points V)
    (hA : A.trace ∩ (points D ∩ points V) = A'.trace ∩ (points D ∩ points V))
    (hne : (A.trace ∩ (points D ∩ points V)).Nonempty) {κ μ : ℝ}
    (hf : ∀ φ : PlaneTest, tsupport (φ : ℂ → ℝ) ⊆ points D ∩ points V →
      P211.ev D φ h = P211.ev D' φ h' + κ * mass φ)
    (hm : ∀ φ : PlaneTest, tsupport (φ : ℂ → ℝ) ⊆ points D ∩ points V →
      ∫ z, layerMean D A z * φ z = (∫ z, layerMean D' A' z * φ z) + μ * mass φ) : κ = μ := by
  have hcnd : ∀ n c, Cnd V D A n c ↔ Cnd V D' A' n c := fun n c => by
    unfold Cnd
    rw [← hD]
    refine and_congr_right fun h1 => and_congr_left fun _ => ?_
    have hb : ball (rationalPoint c.1) (rad (c.2.1 + c.2.2) / 2) ⊆ points D ∩ points V :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by
        have := rad_anti (Nat.le_add_right c.2.1 c.2.2); have := rad_pos c.2.1; linarith))).trans h1
    have key : ∀ x ∈ points D ∩ points V, (x ∈ A.trace ↔ x ∈ A'.trace) := fun x hx =>
      ⟨fun h => (hA.subset ⟨h, hx⟩).1, fun h => (hA.superset ⟨h, hx⟩).1⟩
    exact ⟨fun ⟨x, a, b⟩ => ⟨x, (key x (hb b)).1 a, b⟩, fun ⟨x, a, b⟩ => ⟨x, (key x (hb b)).2 a, b⟩⟩
  by_contra hk
  have hd : 0 < |κ - μ| := abs_pos.2 (sub_ne_zero.2 hk)
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hd)
  obtain ⟨M, hM⟩ := r j
  obtain ⟨M', hM'⟩ := r' j
  obtain ⟨i, hi⟩ := exists_fir hne (max M M')
  have hi' : Fir V D' A' (max M M') i := ⟨(hcnd _ _).1 hi.1, fun j hj h => hi.2 j hj ((hcnd _ _).2 h)⟩
  have h1 := hM _ (le_max_left _ _) i hi
  have h2 := hM' _ (le_max_right _ _) i hi'
  have e1 := hf _ (tst_supp hi.1)
  have e2 := hm _ (tst_supp hi.1)
  have e3 : mass (tst (code i)) = 1 := mass_avg _ _ _
  rw [e3, mul_one] at e1 e2
  have h3 : κ - μ = res D A h (tst (code i)) - res D' A' h' (tst (code i)) := by
    unfold res; rw [e1, e2]; ring
  have h4 := abs_sub (res D A h (tst (code i))) (res D' A' h' (tst (code i)))
  rw [← h3] at h4
  linarith

end CriticalFK.P227
#print axioms CriticalFK.P227.rd_of_char
#print axioms CriticalFK.P227.height_eq
