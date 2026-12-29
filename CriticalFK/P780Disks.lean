import CriticalFK.P758
import CriticalFK.P624Measure
import CriticalFK.P623Unweight
import CriticalFK.P189Length

/-! P780: the two disks of the pair law have their boundary length and lie in `H^{-1/8}_loc`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P780
open S04 S08

/-- What `S49.E5_valid` asks of a disk of perimeter `s`. -/
def DiskOk (s : ℝ) (d : DiskState) : Prop := CircleLength d.2.2 s ∧ NegSobolev (1 / 8) d.1

theorem ok_of_good {s : ℝ} (hs : 0 < s) {d : DiskState}
    (h : P758.Good (P230.resc (-Real.log s) d)) : DiskOk s d := by
  set D := P230.resc (-Real.log s) d with hD
  have e : d = P230.resc (Real.log s) D := by
    rw [hD, P230.resc_resc, neg_add_cancel, P230.resc_zero]
  constructor
  · have h1 := P470.circle_smul h.2.1 (Real.log s)
    rw [Real.exp_log hs, mul_one] at h1
    have e2 : (d.2.2 : Measure ℂ) = ENNReal.ofReal s • (D.2.2 : Measure ℂ) := by
      conv_lhs => rw [e]
      change ((P230.fac (Real.log s) • D.2.2 : FiniteMeasure ℂ) : Measure ℂ) = _
      rw [FiniteMeasure.toMeasure_smul]
      have : ((P230.fac (Real.log s) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal s := by
        rw [ENNReal.ofReal, ENNReal.coe_inj]
        refine NNReal.eq ?_
        rw [P230.fac_coe, Real.exp_log hs, Real.coe_toNNReal _ hs.le]
      rw [← this]; rfl
    rw [e2]; exact h1
  · have h1 : NegSobolev (1 / 8) D.1 := by
      have h2 := S15O3.chg_neg 2 S06P9.conf_exp (by norm_num) (by norm_num) h.2.2.2
      have h3 : chg 2 quantumStrip Complex.exp (chg 2 hWin Complex.log D.1) = D.1 :=
        S06P9.toStrip_ofStrip 2 _
      rwa [h3] at h2
    have h4 : d.1 = IGBlueprint.shift D.1 (Real.log s) := congrArg Prod.fst e
    rw [h4]
    exact S15O3.add_cont continuousOn_const (by norm_num) h1

/-- One Borel set of pairs (perimeter, disk). -/
theorem exists_okSet : ∃ S : Set (ℝ × DiskState), MeasurableSet S ∧
    (∀ p ∈ S, 0 < p.1 → DiskOk p.1 p.2) ∧ ∀ s : ℝ, 0 < s → ∀ᵐ d ∂diskLaw 2 s, (s, d) ∈ S := by
  obtain ⟨S, mS, hS, h1⟩ := P758.exists_good
  refine ⟨{p | P230.resc (-Real.log p.1) p.2 ∈ S}, ?_, fun p hp h0 => ok_of_good h0 (hS _ hp), ?_⟩
  · exact (P758.measurable_resc_joint.comp
      ((Real.measurable_log.comp measurable_fst).neg.prodMk measurable_snd)) mS
  · intro l hl
    have e : diskLaw 2 l = (diskLaw 2 1).map (P230.resc (Real.log l)) := by
      have h := P230.criticalDisk_resc P430.disk_limit one_pos (Real.log l)
      rwa [Real.exp_log hl, mul_one] at h
    change ∀ᵐ D ∂diskLaw 2 l, P230.resc (-Real.log l) D ∈ S
    rw [e, ae_map_iff (P230.measurable_resc _).aemeasurable (P230.measurable_resc _ mS)]
    filter_upwards [h1] with D hD
    rwa [P230.resc_resc, add_neg_cancel, P230.resc_zero]

/-- The kernels at almost every parameter charge only the good set. -/
theorem palm_param {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) (C : ℝ)
    (h : ∀ s : ℝ, 0 < s → ∀ᵐ v : ℝ, 0 < v → (s, v) ∈ A) :
    ∀ᵐ p ∂palmParameterLaw (shape 2) C, 0 < p.1 ∧ p ∈ A ∧ (p.1, 1 - p.2) ∈ A := by
  have h2 : ∀ᵐ p : ℝ × ℝ, 0 < p.1 → 0 < p.2 → p ∈ A := by
    rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae]
    · refine ae_of_all _ fun s => ?_
      by_cases hs : 0 < s
      · filter_upwards [h s hs] with v hv _ h0 using hv h0
      · exact ae_of_all _ fun v k => absurd k hs
    · have e : {p : ℝ × ℝ | 0 < p.1 → 0 < p.2 → p ∈ A} = {p | 0 < p.1}ᶜ ∪ ({p | 0 < p.2}ᶜ ∪ A) := by
        ext p; simp only [mem_ofPred_eq, mem_union, mem_compl_iff]; tauto
      rw [e]
      exact (measurableSet_lt measurable_const measurable_fst).compl.union
        ((measurableSet_lt measurable_const measurable_snd).compl.union hA)
  have hq : MeasurePreserving (fun p : ℝ × ℝ => (p.1, 1 - p.2)) volume volume :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_sub_left volume 1)
  have h3 := hq.quasiMeasurePreserving.ae h2
  rw [palmParameterLaw, ae_withDensity_iff (P170.measurable_palmDensity (shape 2) C)]
  filter_upwards [h2, h3] with p a b hd
  have hp : 0 < p.1 ∧ 0 < p.2 ∧ p.2 < 1 := by
    by_contra hn
    exact hd (by rw [palmDensity, ite_eq_right_of_eq_false _ _ (eq_false hn)])
  exact ⟨hp.1, a hp.1 hp.2.1, b hp.1 (by simpa using hp.2.2)⟩

theorem kernel_ok (hK : IsDiskAreaKernel 2 (diskAreaKernel 2)) {S : Set (ℝ × DiskState)}
    (h : ∀ s : ℝ, 0 < s → ∀ᵐ d ∂diskLaw 2 s, (s, d) ∈ S)
    {s : ℝ} (hs : 0 < s) :
    ∀ᵐ v : ℝ, 0 < v → ∀ᵐ d ∂diskAreaKernel 2 s v, (s, d) ∈ S := by
  obtain ⟨m, -, e, -⟩ := hK.2 s hs
  have h1 := h s hs
  rw [e] at h1
  have h2 := Measure.ae_ae_of_ae_bind m.aemeasurable h1
  have hd : Measurable (areaDensity (shape 2) s) :=
    (P170.measurable_areaDensity _).comp (measurable_const.prodMk measurable_id)
  rw [diskAreaLaw, ae_withDensity_iff hd] at h2
  filter_upwards [h2] with v hv h0
  refine hv ?_
  rw [areaDensity, ite_eq_left_of_eq_true _ _ (eq_true h0)]
  have hr : 0 < shape 2 := by norm_num [shape]
  have := Real.Gamma_pos_of_pos hr
  have h3 := Real.rpow_pos_of_pos hs (2 * shape 2)
  have h4 := Real.rpow_pos_of_pos h0 (-1 - shape 2)
  exact (ENNReal.ofReal_pos.2 (by positivity)).ne'

/-- **The disks of the pair law are good.** -/
theorem quantumPair_ok (C : ℝ) : ∀ᵐ q ∂quantumPairLaw 2 C,
    DiskOk q.1.1 q.2.1.1 ∧ DiskOk q.1.1 q.2.1.2 := by
  rcases P170.kernel_cases 2 with hK | hK
  swap
  · simp [quantumPairLaw, matchedPairLaw, hK]
  obtain ⟨S, mS, hS, hfull⟩ := exists_okSet
  have hm : Measurable fun p : ℝ × ℝ => diskAreaKernel 2 p.1 p.2 := hK.1
  -- a version of the kernels which consists of probabilities
  let k : Kernel (ℝ × ℝ) DiskState := ⟨fun p =>
    if P170.GoodKernel 2 p then diskAreaKernel 2 p.1 p.2 else Measure.dirac (0, 0, 0),
    Measurable.ite (P170.measurableSet_good hK) hm measurable_const⟩
  have hk (p : ℝ × ℝ) (hp : P170.GoodKernel 2 p) : k p = diskAreaKernel 2 p.1 p.2 :=
    ite_eq_left_of_eq_true _ _ (eq_true hp)
  have : IsMarkovKernel k := ⟨fun p => by
    by_cases h : P170.GoodKernel 2 p
    · rw [hk p h]; exact h.1
    · change IsProbabilityMeasure (if P170.GoodKernel 2 p then _ else _)
      rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; infer_instance⟩
  have r : Measurable fun p : ℝ × ℝ => (p.1, 1 - p.2) := by fun_prop
  let q : Kernel (ℝ × ℝ) QuantumPair :=
    Kernel.deterministic id measurable_id ×ₖ ((k ×ₖ k.comap _ r) ×ₖ Kernel.const _ phaseLaw)
  have hq (p : ℝ × ℝ) : q p =
      (((k p).prod (k (p.1, 1 - p.2))).prod phaseLaw).map (fun d => (p, d.1, d.2)) := by
    rw [Kernel.prod_apply, Kernel.prod_apply, Kernel.prod_apply, Kernel.deterministic_apply,
      Kernel.const_apply, Measure.dirac_prod]
    rfl
  have hgood := P170.good_ae (C := C) rfl (by norm_num [shape]) hK
  have e : quantumPairLaw 2 C = (palmParameterLaw (shape 2) C).bind q := by
    refine Measure.bind_congr_right ?_
    filter_upwards [hgood] with p h
    rw [hq, hk p h.2.1, hk _ h.2.2]
  let A : Set (ℝ × ℝ) := {p | P170.GoodKernel 2 p}ᶜ ∪ {p | k p {d | (p.1, d) ∈ S}ᶜ = 0}
  have mA : MeasurableSet A := by
    have h : Measurable fun p : ℝ × ℝ => k p (Prod.mk p ⁻¹' {x : (ℝ × ℝ) × DiskState | (x.1.1, x.2) ∈ S}ᶜ) :=
      Kernel.measurable_kernel_prodMk_left
        ((mS.preimage (measurable_fst.fst.prodMk measurable_snd)).compl)
    exact (P170.measurableSet_good hK).compl.union (h (measurableSet_singleton 0))
  have hA : ∀ s : ℝ, 0 < s → ∀ᵐ v : ℝ, 0 < v → (s, v) ∈ A := by
    intro s hs
    filter_upwards [kernel_ok hK hfull hs] with v hv h0
    by_cases h : P170.GoodKernel 2 (s, v)
    · refine Or.inr ?_
      change k (s, v) _ = 0
      rw [hk _ h]; exact hv h0
    · exact Or.inl h
  have mB : MeasurableSet {q : QuantumPair | (q.1.1, q.2.1.1) ∈ S ∧ (q.1.1, q.2.1.2) ∈ S} :=
    (mS.preimage (measurable_fst.fst.prodMk measurable_snd.fst.fst)).inter
      (mS.preimage (measurable_fst.fst.prodMk measurable_snd.fst.snd))
  rw [e]
  refine P189.ae_bind q.measurable.aemeasurable (N := {q : QuantumPair | 0 < q.1.1 ∧
    (q.1.1, q.2.1.1) ∈ S ∧ (q.1.1, q.2.1.2) ∈ S}ᶜ)
    ((measurableSet_lt measurable_const measurable_fst.fst).inter mB).compl
    (fun x hx => ?_) ?_
  · have hx := not_not.1 hx
    exact ⟨hS _ hx.2.1 hx.1, hS _ hx.2.2 hx.1⟩
  · filter_upwards [palm_param mA C hA, hgood] with p ⟨h0, h1, h2⟩ hg
    have mT : Measurable fun d : (DiskState × DiskState) × ℝ => ((p, d.1, d.2) : QuantumPair) := by
      fun_prop
    have a1 : ∀ᵐ d ∂k p, (p.1, d) ∈ S := h1.resolve_left (fun h => h hg.2.1)
    have a2 : ∀ᵐ d ∂k (p.1, 1 - p.2), (p.1, d) ∈ S := h2.resolve_left (fun h => h hg.2.2)
    have a3 : ∀ᵐ d ∂((k p).prod (k (p.1, 1 - p.2))).prod phaseLaw,
        (p.1, d.1.1) ∈ S ∧ (p.1, d.1.2) ∈ S :=
      Measure.quasiMeasurePreserving_fst.ae
        ((Measure.quasiMeasurePreserving_fst.ae a1).and (Measure.quasiMeasurePreserving_snd.ae a2))
    have mN : MeasurableSet {q : QuantumPair | 0 < q.1.1 ∧ (q.1.1, q.2.1.1) ∈ S ∧ (q.1.1, q.2.1.2) ∈ S}ᶜ :=
      ((measurableSet_lt measurable_const measurable_fst.fst).inter mB).compl
    rw [hq, Measure.map_apply mT mN]
    exact measure_mono_null (fun d hd h => hd ⟨h0, h⟩) a3

#print axioms quantumPair_ok
end CriticalFK.P780
