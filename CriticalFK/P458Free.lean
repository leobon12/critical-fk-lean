import CriticalFK.P458Good
import MoT.POIA
import MoT.S04J0B

/-! P458, part 3: almost every chain under `freeChain` is good, and its beads avoid a given null set. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P458
open S42 S41

theorem quad_prod : volume.restrict quadrant = (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))) := by
  rw [Measure.prod_restrict]; rfl

theorem measurableSet_quadrant : MeasurableSet quadrant := measurableSet_Ioi.prod measurableSet_Ioi

variable {n1 n3 : ℝ → ℝ → ℝ≥0∞} {c : ℝ}

theorem m3 (H : Masses n1 n3 c) : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (1 - Real.exp (-(p.1 + p.2))) * n3 p.1 p.2 :=
  Measurable.mul (by fun_prop) H.meas3

theorem m1 (H : Masses n1 n3 c) : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (-(p.1 + p.2))) * n1 p.1 p.2 :=
  Measurable.mul (by fun_prop) H.meas1

theorem expo_eq (H : Masses n1 n3 c) : ∃ Φ : ℝ, 0 < Φ ∧
    ∫⁻ p in quadrant, ENNReal.ofReal (1 - Real.exp (-(p.1 + p.2))) * n3 p.1 p.2 = ENNReal.ofReal Φ ∧
    ∫⁻ p in quadrant, ENNReal.ofReal (Real.exp (-(p.1 + p.2))) * n1 p.1 p.2 = ENNReal.ofReal Φ⁻¹ := by
  obtain ⟨Φ, h0, h3, h1⟩ := H.exponent 1 1 zero_le_one zero_le_one (by norm_num)
  simp only [one_mul] at h3 h1
  refine ⟨Φ, h0, ?_, ?_⟩
  · rw [quad_prod, lintegral_prod _ (m3 H).aemeasurable]; exact h3
  · rw [quad_prod, lintegral_prod _ (m1 H).aemeasurable]; exact h1

theorem fin3 (H : Masses n1 n3 c) : ∀ᵐ p ∂volume.restrict quadrant, n3 p.1 p.2 < ⊤ := by
  obtain ⟨Φ, -, h3, -⟩ := expo_eq H
  have h := ae_lt_top (μ := volume.restrict quadrant) (m3 H)
    (by rw [h3]; exact ENNReal.ofReal_ne_top)
  filter_upwards [h, ae_restrict_mem measurableSet_quadrant] with p hp hq
  have h1 : 0 < ENNReal.ofReal (1 - Real.exp (-(p.1 + p.2))) := by
    rw [ENNReal.ofReal_pos, sub_pos, Real.exp_lt_one_iff]
    have a : 0 < p.1 := hq.1
    have b : 0 < p.2 := hq.2
    linarith
  exact (ENNReal.mul_lt_top_iff.1 hp).elim (fun h => h.2) fun h => h.elim (fun h => absurd h h1.ne') fun h => by rw [h]; exact ENNReal.zero_lt_top

theorem fin1 (H : Masses n1 n3 c) : ∀ᵐ p ∂volume.restrict quadrant, n1 p.1 p.2 < ⊤ := by
  obtain ⟨Φ, -, -, h3⟩ := expo_eq H
  have h := ae_lt_top (μ := volume.restrict quadrant) (m1 H)
    (by rw [h3]; exact ENNReal.ofReal_ne_top)
  filter_upwards [h] with p hp
  have h1 : 0 < ENNReal.ofReal (Real.exp (-(p.1 + p.2))) := ENNReal.ofReal_pos.2 (Real.exp_pos _)
  exact (ENNReal.mul_lt_top_iff.1 hp).elim (fun h => h.2) fun h => h.elim (fun h => absurd h h1.ne') fun h => by rw [h]; exact ENNReal.zero_lt_top

/-- The law of the lengths of a bead. -/
abbrev beadM (n3 : ℝ → ℝ → ℝ≥0∞) : Measure (ℝ × ℝ) := (volume.restrict quadrant).withDensity fun p => n3 p.1 p.2

theorem sf3 (H : Masses n1 n3 c) : SigmaFinite (beadM n3) := SigmaFinite.withDensity_of_ne_top ((fin3 H).mono fun _ h => h.ne)

/-- Both lengths of an entry. -/
def size (u : ℝ) (q : ℝ × (ℝ × ℝ)) : ℝ≥0∞ := if q.1 ≤ u then ENNReal.ofReal q.2.1 + ENNReal.ofReal q.2.2 else 0

theorem meas_size (u : ℝ) : Measurable (size u) :=
  Measurable.ite (measurableSet_le measurable_fst measurable_const) (by fun_prop) measurable_const

theorem size_fin (H : Masses n1 n3 c) (u : ℝ) :
    ∫⁻ q, (1 - POIA.nexp (size u q)) ∂(volume.restrict (Ioi (0 : ℝ))).prod (beadM n3) ≠ ⊤ := by
  have := sf3 H
  obtain ⟨Φ, -, h3, -⟩ := expo_eq H
  have m1 : Measurable fun q => 1 - POIA.nexp (size u q) := measurable_const.sub (POIA.continuous_nexp.measurable.comp (meas_size u))
  have mE : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (1 - Real.exp (-(p.1 + p.2))) := by fun_prop
  have e1 : ∫⁻ p, ENNReal.ofReal (1 - Real.exp (-(p.1 + p.2))) ∂beadM n3 = ENNReal.ofReal Φ := by
    rw [lintegral_withDensity_eq_lintegral_mul _ H.meas3 mE, ← h3]
    exact lintegral_congr fun p => mul_comm _ _
  have e2 : ∀ x : ℝ, ∫⁻ p, (1 - POIA.nexp (size u (x, p))) ∂beadM n3 ≤ (Iic u).indicator (fun _ => ENNReal.ofReal Φ) x := fun x => by
    by_cases hx : x ≤ u
    · rw [indicator_of_mem (show x ∈ Iic u from hx), ← e1]
      have hq : ∀ᵐ p ∂beadM n3, p ∈ quadrant := (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_quadrant)
      refine lintegral_mono_ae (hq.mono fun p hp => ?_)
      have a : 0 < p.1 := hp.1
      have b : 0 < p.2 := hp.2
      rw [size, ite_eq_left (show (x, p).1 ≤ u from hx), ← ENNReal.ofReal_add a.le b.le, POIA.nexp_ofReal (by linarith), ← ENNReal.ofReal_one,
        ENNReal.ofReal_sub _ (Real.exp_pos _).le]
    · rw [indicator_of_notMem (show x ∉ Iic u from hx)]
      simp [size, hx]
  rw [lintegral_prod _ m1.aemeasurable]
  refine ((lintegral_mono e2).trans_lt ?_).ne
  rw [lintegral_indicator_const measurableSet_Iic, Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi, Real.volume_Ioc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

theorem line_null (t : ℝ) : (volume : Measure (ℝ × ℝ)) {p | p.2 = t} = 0 := by
  have : {p : ℝ × ℝ | p.2 = t} = univ ×ˢ {t} := by ext; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

theorem upTo_some {u : ℝ} {r : LChain} {n : ℕ} {p : ℝ × (ℝ × ℝ)} (h : upTo u r n = some p) : r n = some p := by
  unfold upTo at h
  split_ifs at h
  exact h

theorem size_sum (u : ℝ) (r : LChain) : ∫⁻ q, size u q ∂pointMeasure r = outer (upTo u r) + trunk (upTo u r) := by
  rw [S04J0.lintegral_pointMeasure _ (meas_size u)]
  unfold outer trunk
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun n => ?_
  unfold upTo size
  cases h : r n with
  | none => simp
  | some q =>
    rw [lab_some h]
    by_cases h' : q.1 ≤ u <;> simp [h']

theorem meas_upTo : Measurable fun p : ℝ × LChain => upTo p.1 p.2 :=
  measurable_pi_iff.2 fun n => Measurable.ite (measurableSet_le ((meas_lab n).comp measurable_snd) measurable_fst)
    ((measurable_pi_apply n).comp measurable_snd) measurable_const

theorem poisson_good (H : Masses n1 n3 c) {A : Set (ℝ × ℝ)} (hA : ∀ᵐ p ∂beadM n3, p ∈ A) :
    ∀ᵐ r ∂poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod (beadM n3)), ∀ u, Good (upTo u r) ∧ ∀ n p, upTo u r n = some p → p.2 ∈ A := by
  have := sf3 H
  have hP := S04J0.isPoisson_poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod (beadM n3))
  have h1 : ∀ᵐ r ∂poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod (beadM n3)), ∀ k : ℕ, ∫⁻ q, size k q ∂pointMeasure r < ⊤ :=
    ae_all_iff.2 fun k => POIA.ae_lintegral_lt_top hP (meas_size k) (fun q => by unfold size; split_ifs <;> simp) (size_fin H k)
  have h0 : ∀ᵐ p ∂beadM n3, p ∈ quadrant := (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_quadrant)
  have h2 : ∀ᵐ p ∂beadM n3, p ∈ quadrant ∧ p ∈ A := h0.and hA
  have h3 := S04J0.ae_mark (beadM n3) h2
  have h4 := S04J0.ae_labels_ne (beadM n3)
  have h5 := S04J0.ae_label_injective ((volume.restrict (Ioi (0 : ℝ))).prod (beadM n3)) (f := fun q => q.2.2) (by fun_prop) fun t => by
    have e : ((fun q : ℝ × (ℝ × ℝ) => q.2.2) ⁻¹' {t}) = univ ×ˢ {p : ℝ × ℝ | p.2 = t} := by ext; simp
    have e2 : beadM n3 {p : ℝ × ℝ | p.2 = t} = 0 :=
      (withDensity_absolutelyContinuous _ _) (Measure.restrict_le_self.absolutelyContinuous (line_null t))
    rw [e, Measure.prod_prod, e2, mul_zero]
  filter_upwards [h1, h3, h4, h5] with r h1 h3 h4 h5 u
  have hfin : outer (upTo u r) + trunk (upTo u r) < ⊤ := by
    obtain ⟨k, hk⟩ := exists_nat_ge u
    refine lt_of_le_of_lt ?_ (h1 k)
    rw [← size_sum]
    refine lintegral_mono fun q => ?_
    unfold size
    by_cases hq : q.1 ≤ u
    · rw [ite_eq_left hq, ite_eq_left (hq.trans hk)]
    · rw [ite_eq_right hq]; exact zero_le
  have h6 := ENNReal.add_lt_top.1 hfin
  exact ⟨⟨h6.2, h6.1, fun n p hp => (h3 n p.1 p.2 (upTo_some hp)).2.1,
    fun n m p q hp hq h => h4 n m p.1 p.2 q.2 (upTo_some hp) (by rw [h]; exact upTo_some hq),
    fun n m p q hp hq h => h5 n m p q (upTo_some hp) (upTo_some hq) h⟩, fun n p hp => (h3 n p.1 p.2 (upTo_some hp)).2.2⟩

/-- **Almost every chain is good and has its beads in a set of full measure.** -/
theorem free_good (H : Masses n1 n3 c) {A : Set (ℝ × ℝ)} (mA : MeasurableSet A) (hA : ∀ᵐ p ∂beadM n3, p ∈ A) :
    ∀ᵐ r ∂freeChain n3, Good r ∧ ∀ n p, r n = some p → p.2 ∈ A := by
  have hm : MeasurableSet {r : LChain | Good r ∧ ∀ n p, r n = some p → p.2 ∈ A} := by
    refine MeasurableSet.inter (s₂ := {r : LChain | ∀ n p, r n = some p → p.2 ∈ A}) meas_good ?_
    have : {r : LChain | ∀ n p, r n = some p → p.2 ∈ A} = ⋂ n, {r | ∀ p, r n = some p → p ∈ (Prod.snd ⁻¹' A : Set (ℝ × (ℝ × ℝ)))} := by
      ext r; simp only [mem_iInter]; rfl
    rw [this]
    exact MeasurableSet.iInter fun n => meas_entry n (measurable_snd mA)
  unfold freeChain
  rw [ae_map_iff meas_upTo.aemeasurable hm]
  exact (Measure.quasiMeasurePreserving_snd.ae (poisson_good H hA)).mono fun q hq => hq q.1

end CriticalFK.P458
