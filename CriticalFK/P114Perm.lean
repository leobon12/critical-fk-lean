import CriticalFK.P100Link
import CriticalFK.P100Disint
import CriticalFK.P105Excursion
import CriticalFK.P107Good

/-! P114: the scaling of a branch sample with a MEASURABLE choice of the permutation of the signs. So almost sure
statements about the scaled sample are almost sure statements about the sample. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace CriticalFK.P114
open CriticalFK.S05
open P100 (Ex scaleP scaleB)

theorem meas_Ex (n : ℕ) : MeasurableSet {w : RadialPath | Ex w n} :=
  (measurableSet_lt measurable_const (P100.measurable_evalR _)).inter ((P105.meas_label _) (measurableSet_singleton n))

open scoped Classical in
/-- number of unused indices below `n` -/
def cnt (w : RadialPath) (n : ℕ) : ℕ := Nat.count (fun k => ¬ Ex w k) n

theorem meas_cnt (n : ℕ) : Measurable fun w : RadialPath => cnt w n := by
  classical
  unfold cnt
  induction n with
  | zero => simp only [Nat.count_zero]; exact measurable_const
  | succ n ih =>
    simp only [Nat.count_succ]
    refine ih.add (Measurable.ite (meas_Ex n).compl measurable_const measurable_const)

open scoped Classical in
/-- the measurable choice -/
def sig (c : ℝ≥0) (w : RadialPath) (n : ℕ) : ℕ :=
  if w 0 = 0 then
    if Ex (scaleP c w) n then excursionIndex w (c * rationalTime n)
    else Nat.nth (fun k => ¬ Ex w k) (cnt (scaleP c w) n)
  else n

theorem inf_compl {w : RadialPath} (h0 : w 0 = 0) : {n | ¬ Ex w n}.Infinite :=
  infinite_coe_iff.1 (P100.infinite_compl h0)

theorem scale_zero {c : ℝ≥0} {w : RadialPath} (h0 : w 0 = 0) : scaleP c w 0 = 0 := by simp [P100.scaleP_apply, h0]

theorem sig_ex {c : ℝ≥0} {w : RadialPath} (h0 : w 0 = 0) {n : ℕ} (h : Ex (scaleP c w) n) :
    sig c w n = excursionIndex w (c * rationalTime n) := by unfold sig; rw [ite_eq_left h0, ite_eq_left h]

theorem sig_not {c : ℝ≥0} {w : RadialPath} (h0 : w 0 = 0) {n : ℕ} (h : ¬ Ex (scaleP c w) n) :
    sig c w n = Nat.nth (fun k => ¬ Ex w k) (cnt (scaleP c w) n) := by unfold sig; rw [ite_eq_left h0, ite_eq_right h]

theorem sig_bij {c : ℝ≥0} (hc : 0 < c) (w : RadialPath) : Function.Bijective (sig c w) := by
  classical
  by_cases h0 : w 0 = 0
  swap
  · have : sig c w = id := funext fun n => by unfold sig; rw [ite_eq_right h0]; rfl
    rw [this]; exact Function.bijective_id
  have i1 := inf_compl h0
  have i2 := inf_compl (scale_zero (c := c) h0)
  have e1 : ∀ n (h : Ex (scaleP c w) n), sig c w n = P100.indexEquiv hc w ⟨n, h⟩ := fun n h => sig_ex h0 h
  have n1 : ∀ n, ¬ Ex (scaleP c w) n → ¬ Ex w (sig c w n) := fun n h => by
    rw [sig_not h0 h]; exact Nat.nth_mem_of_infinite i1 _
  constructor
  · intro n m e
    by_cases hn : Ex (scaleP c w) n <;> by_cases hm : Ex (scaleP c w) m
    · rw [e1 n hn, e1 m hm] at e
      exact congrArg Subtype.val ((P100.indexEquiv hc w).injective (Subtype.ext e))
    · exact absurd (by rw [← e, e1 n hn]; exact Subtype.prop _) (n1 m hm)
    · exact absurd (by rw [e, e1 m hm]; exact Subtype.prop _) (n1 n hn)
    · rw [sig_not h0 hn, sig_not h0 hm] at e
      exact Nat.count_injective hn hm (Nat.nth_injective i1 e)
  · intro m
    by_cases hm : Ex w m
    · refine ⟨(P100.indexEquiv hc w).symm ⟨m, hm⟩, ?_⟩
      rw [e1 _ (Subtype.prop _)]; simp
    · refine ⟨Nat.nth (fun k => ¬ Ex (scaleP c w) k) (cnt w m), ?_⟩
      have h1 := Nat.nth_mem_of_infinite i2 (cnt w m)
      rw [sig_not h0 h1]
      have h2 : cnt (scaleP c w) (Nat.nth (fun k => ¬ Ex (scaleP c w) k) (cnt w m)) = cnt w m :=
        Nat.count_nth_of_infinite i2 _
      rw [h2]
      exact Nat.nth_count hm

theorem meas_sig (c : ℝ≥0) (n : ℕ) : Measurable fun w : RadialPath => sig c w n := by
  classical
  refine measurable_to_countable' fun m => ?_
  have m0 : MeasurableSet {w : RadialPath | w 0 = 0} := (P100.measurable_evalR 0) (measurableSet_singleton 0)
  have mE : MeasurableSet {w : RadialPath | Ex (scaleP c w) n} := P100.measurable_scaleP c (meas_Ex n)
  have key : (fun w : RadialPath => sig c w n) ⁻¹' {m} =
      ({w | w 0 = 0} ∩ (({w | Ex (scaleP c w) n} ∩ {w | excursionIndex w (c * rationalTime n) = m}) ∪
        ({w | Ex (scaleP c w) n}ᶜ ∩ ({w | Ex w m}ᶜ ∩ {w | cnt w m = cnt (scaleP c w) n})))) ∪
      ({w | w 0 = 0}ᶜ ∩ {_w | n = m}) := by
    ext w
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_ofPred_eq, mem_compl_iff]
    by_cases h0 : w 0 = 0
    swap
    · have : sig c w n = n := by unfold sig; rw [ite_eq_right h0]
      simp [h0, this]
    by_cases h : Ex (scaleP c w) n
    · rw [sig_ex h0 h]; simp [h0, h]
    · rw [sig_not h0 h]
      simp only [h0, h, not_true_eq_false, false_and, or_false, true_and, not_false_eq_true, false_or]
      constructor
      · intro e
        rw [← e]
        exact ⟨Nat.nth_mem_of_infinite (inf_compl h0) _, Nat.count_nth_of_infinite (inf_compl h0) _⟩
      · rintro ⟨a, b⟩
        rw [← b]; exact Nat.nth_count a
  rw [key]
  refine (m0.inter ((mE.inter ((P105.meas_label _) (measurableSet_singleton m))).union
    (mE.compl.inter ((meas_Ex m).compl.inter ?_)))).union (m0.compl.inter (MeasurableSet.const _))
  exact measurableSet_eq_fun (meas_cnt m) ((meas_cnt n).comp (P100.measurable_scaleP c))

/-- the scaled sample -/
def scl (c : ℝ≥0) (b : BranchSample) : BranchSample := (scaleP c b.1, b.2 ∘ sig c b.1)

theorem meas_scl (c : ℝ≥0) : Measurable (scl c) := by
  refine ((P100.measurable_scaleP c).comp measurable_fst).prodMk (measurable_pi_iff.2 fun n => ?_)
  have h1 : Measurable fun q : (ℕ → Bool) × ℕ => q.1 q.2 := by
    refine measurable_from_prod_countable_left fun m => measurable_pi_apply m
  exact h1.comp (measurable_snd.prodMk ((meas_sig c n).comp measurable_fst))

theorem signedGap_scl {c : ℝ≥0} (hc : 0 < c) {b : BranchSample} (h0 : b.1 0 = 0) :
    signedGap (scl c b) = signedGap (scaleB c b) := by
  funext t
  unfold signedGap scl scaleB
  by_cases ht : 0 < b.1 (c * t)
  · have h1 : Ex (scaleP c b.1) (excursionIndex (scaleP c b.1) t) := P100.index_mem ((P100.scale_pos hc _ t).2 ht)
    simp only [Function.comp, P100.signPerm_spec hc h0 ht, sig_ex h0 h1, P100.index_scale hc ht]
  · have : Real.sqrt (scaleP c b.1 t) = 0 := Real.sqrt_eq_zero_of_nonpos (not_lt.1 fun k => ht ((P100.scale_pos hc _ t).1 k))
    dsimp only
    rw [this, mul_zero, mul_zero]

/-- The geometry sees the signs through the gap only. -/
theorem geo_scl {κ : ℝ} {c : ℝ≥0} (hc : 0 < c) {b : BranchSample} (h0 : b.1 0 = 0) :
    branchGeometry κ (scl c b) = branchGeometry κ (scaleB c b) := by
  have e := signedGap_scl hc h0
  have e1 : pvIntegral (scl c b) = pvIntegral (scaleB c b) := by
    funext t; unfold pvIntegral pvApprox; rw [e]
  have e2 : branchForce κ (scl c b) = branchForce κ (scaleB c b) := by funext t; unfold branchForce; rw [e1]
  have e3 : branchDriver κ (scl c b) = branchDriver κ (scaleB c b) := by funext t; unfold branchDriver; rw [e, e2]
  have e4 : fullTrace κ (scl c b) = fullTrace κ (scaleB c b) := by unfold fullTrace; rw [e3]
  have e5 : localTime κ (scl c b) = localTime κ (scaleB c b) := by funext t; unfold localTime; rw [e]
  have e6 : inverseLocalTime κ (scl c b) = inverseLocalTime κ (scaleB c b) := by funext t; unfold inverseLocalTime; rw [e5]
  have e7 : trunkTrace κ (scl c b) = trunkTrace κ (scaleB c b) := by funext t; unfold trunkTrace; rw [e4, e6]
  have e8 : excursionInterval (scl c b) = excursionInterval (scaleB c b) := rfl
  unfold branchGeometry
  rw [e2, e3, e4, e5, e6, e7, e8]

/-- Null sets of the scaled samples are null sets. -/
theorem scl_quasi (κ : ℝ) {c : ℝ≥0} (hc : 0 < c) :
    Measure.QuasiMeasurePreserving (scl c) (branchSampleLaw κ) (branchSampleLaw κ) := by
  refine ⟨meas_scl c, Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_⟩
  rw [Measure.map_apply (meas_scl c) hN]
  have h1 := (Measure.measure_prod_null hN).1 h0
  refine (Measure.measure_prod_null (meas_scl c hN)).2 ?_
  filter_upwards [(P100.mp_scaleP (3 - 8 / κ) hc).quasiMeasurePreserving.ae h1] with w hw
  set τ : Equiv.Perm ℕ := Equiv.ofBijective _ (sig_bij hc w)
  have := (P100.mp_signs τ).measure_preimage (s := Prod.mk (scaleP c w) ⁻¹' N) (measurable_prodMk_left hN).nullMeasurableSet
  rw [show fairSigns (Prod.mk (scaleP c w) ⁻¹' N) = 0 from hw] at this
  refine Eq.trans ?_ this
  congr 1
  ext ε
  simp only [mem_preimage, P100.permSigns_apply]
  rfl

/-- **Transfer.** What holds for almost every scaled geometry holds, read on the scaled side, for almost every sample. -/
theorem ae_scaled (h0 : U4_4_exploration) {γ : ℝ} (hγ : Subcritical γ) {c : ℝ≥0} (hc : 0 < c) {p : Geometry → Prop}
    (h : ∀ᵐ g ∂branchLaw (kappa γ), p g) :
    ∀ᵐ b ∂branchSampleLaw (kappa γ), p (branchGeometry (kappa γ) (scaleB c b)) := by
  have hm := ((h0.2.2 γ hγ).2.2.1)
  have h1 : ∀ᵐ b ∂branchSampleLaw (kappa γ), p (branchGeometry (kappa γ) b) := ae_of_ae_map hm h
  filter_upwards [(scl_quasi (kappa γ) hc).ae h1, P100.ae_conv h0 hγ] with b hb hb0
  rwa [geo_scl hc hb0.1] at hb

end CriticalFK.P114
