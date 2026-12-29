import CriticalFK.P230Unshift
import CriticalFK.P229Slot

/-! P230: the map which removes the constants is a measurable bijection; the marginals of the
callers and the coupling of the ends are carried to those of the comparison without constants. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P230
open S11 S04

theorem measurable_fmsmul (c : ℝ≥0) : Measurable fun μ : FiniteMeasure ℂ => c • μ := by
  refine Measurable.subtype_mk ?_
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  exact ((Measure.measurable_coe hA).comp measurable_subtype_coe).const_mul (c : ℝ≥0∞)

theorem measurable_shift_const {U : Window} (c : ℝ) : Measurable fun h : Fld U => shift h c :=
  Lib.N25_2.measurable_shiftMap.comp (measurable_id.prodMk measurable_const)

theorem measurable_resc (c : ℝ) : Measurable (resc c) :=
  ((measurable_shift_const c).comp measurable_fst).prodMk
    (((measurable_fmsmul _).comp measurable_snd.fst).prodMk
      ((measurable_fmsmul _).comp measurable_snd.snd))

theorem fac_mul (x y : ℝ) : fac x * fac y = fac (x + y) := by
  apply NNReal.eq
  rw [NNReal.coe_mul, fac_coe, fac_coe, fac_coe, Real.exp_add]

theorem resc_resc (x y : ℝ) (D : DiskState) : resc x (resc y D) = resc (y + x) D := by
  refine Prod.ext (P130.shift_shift _ _ _) (Prod.ext ?_ ?_)
  · show fac (2 * x) • fac (2 * y) • D.2.1 = fac (2 * (y + x)) • D.2.1
    rw [smul_smul, fac_mul]; congr 2; ring
  · show fac x • fac y • D.2.2 = fac (y + x) • D.2.2
    rw [smul_smul, fac_mul, add_comm]

theorem resc_zero (D : DiskState) : resc 0 D = D := by
  have h : fac 0 = 1 := NNReal.eq (by rw [fac_coe, Real.exp_zero]; rfl)
  refine Prod.ext (P130.shift_zero _) (Prod.ext ?_ ?_)
  · show fac (2 * 0) • D.2.1 = _
    rw [mul_zero, h, one_smul]
  · show fac 0 • D.2.2 = _
    rw [h, one_smul]

theorem measurable_unshQ (c : ℝ) : Measurable (unshQ c) := by
  have h : Measurable fun q : QuantumChart => (q.disk, q.chart) := comap_measurable _
  exact measurable_comap_iff.2 (((measurable_resc (-c)).comp h.fst).prodMk h.snd)

theorem measurable_unsh (a : ℕ → ℝ) : Measurable (unsh a) := by
  have h : Measurable fun b : ComparisonBase => (b.scalar, b.liouville, b.roots, b.quantum) :=
    comap_measurable _
  refine measurable_comap_iff.2 (h.fst.prodMk ((Measurable.of_eval fun s => ?_).prodMk
    (h.snd.snd.fst.prodMk (Measurable.of_eval fun s => Measurable.of_eval fun n => ?_))))
  · exact (measurable_shift_const (-a s)).comp ((measurable_pi_apply s).comp h.snd.fst)
  · exact (measurable_unshQ (a s)).comp
      ((measurable_pi_apply n).comp ((measurable_pi_apply s).comp h.snd.snd.snd))

theorem unshQ_unshQ (c : ℝ) (q : QuantumChart) : unshQ (-c) (unshQ c q) = q := by
  obtain ⟨D, f⟩ := q
  show (⟨resc (- -c) (resc (-c) D), f⟩ : QuantumChart) = _
  rw [resc_resc, add_neg_cancel, resc_zero]

theorem unsh_unsh (a : ℕ → ℝ) (b : ComparisonBase) : unsh (fun s => -a s) (unsh a b) = b := by
  obtain ⟨J, h, r, q⟩ := b
  have e1 : (fun s => shift (shift (h s) (-a s)) (- -a s)) = h := by
    funext s; rw [P130.shift_shift, add_neg_cancel, P130.shift_zero]
  have e2 : (fun s n => unshQ (-a s) (unshQ (a s) (q s n))) = q := by
    funext s n; exact unshQ_unshQ _ _
  show (⟨J, fun s => shift (shift (h s) (-a s)) (- -a s), r,
    fun s n => unshQ (-a s) (unshQ (a s) (q s n))⟩ : ComparisonBase) = _
  rw [e1, e2]

/-- Removing the constants, as an equivalence. -/
def unshE (a : ℕ → ℝ) : ComparisonBase ≃ᵐ ComparisonBase where
  toFun := unsh a
  invFun := unsh fun s => -a s
  left_inv := unsh_unsh a
  right_inv b := by
    have h := unsh_unsh (fun s => -a s) b
    simpa only [neg_neg] using h
  measurable_toFun := measurable_unsh a
  measurable_invFun := measurable_unsh _

theorem embedding_unsh (a : ℕ → ℝ) : MeasurableEmbedding (unsh a) := (unshE a).measurableEmbedding

/-- Mixtures and maps: base point and sample are mapped together. -/
theorem map_mixture {X X' Y Y' : Type*} [MeasurableSpace X] [MeasurableSpace X']
    [MeasurableSpace Y] [MeasurableSpace Y'] {μ : Measure X} {κ : X → Measure Y}
    {κ' : X' → Measure Y'} {T : X → X'} {S : Y → Y'} (hT : Measurable T) (hS : Measurable S)
    (hκ : Measurable fun x => (κ x).map (Prod.mk x))
    (hκ' : Measurable fun x => (κ' x).map (Prod.mk x))
    (h : ∀ᵐ x ∂μ, κ' (T x) = (κ x).map S) :
    (μ.bind fun x => (κ x).map (Prod.mk x)).map (Prod.map T S) =
      (μ.map T).bind fun x => (κ' x).map (Prod.mk x) := by
  ext A hA
  have hm : Measurable (Prod.map T S) := hT.prodMap hS
  rw [Measure.map_apply hm hA, Measure.bind_apply (hm hA) hκ.aemeasurable,
    Measure.bind_apply hA hκ'.aemeasurable]
  refine Eq.trans ?_ (lintegral_map (μ := μ) ((Measure.measurable_coe hA).comp hκ') hT).symm
  refine lintegral_congr_ae (h.mono fun x hx => ?_)
  dsimp only [Function.comp]
  rw [Measure.map_apply measurable_prodMk_left (hm hA), Measure.map_apply measurable_prodMk_left hA,
    hx, Measure.map_apply hS (measurable_prodMk_left hA)]
  rfl

/-- The critical disk of another perimeter. -/
theorem criticalDisk_resc (h : S04.L4_4_limit) {l : ℝ} (hl : 0 < l) (c : ℝ) :
    S04.criticalDisk (Real.exp c * l) = (S04.criticalDisk l).map (resc c) := by
  obtain ⟨hb, hs⟩ := P129.critical_facts h
  have hm : ∀ r : ℝ, Measurable fun ω => diskState 2 (diskField 2 r ω) := fun r =>
    (P130.measurable_state 2).comp (P130.measurable_disk 2 (s := fun _ => r) measurable_const)
  have e2 : shapeLaw 2 = stripNoiseLaw := by unfold shapeLaw; exact ite_eq_left rfl
  unfold S04.criticalDisk diskLaw
  rw [e2]
  have hc := Measure.map_map (μ := stripNoiseLaw) (measurable_resc c) (hm l)
  refine Eq.trans ?_ hc.symm
  refine Measure.map_congr (hs.mono fun ω hω => ?_)
  dsimp only [Function.comp]
  rw [P229.diskField_one hl ω hω hb, P229.diskField_one (mul_pos (Real.exp_pos c) hl) ω hω hb,
    Real.log_mul (Real.exp_pos c).ne' hl.ne', Real.log_exp, ← diskState_shift, P130.shift_shift,
    add_comm]

/-- The ends do not see the constant. -/
theorem endpoint_unsh (a : ℕ → ℝ) (b : ComparisonBase) (s n : ℕ) :
    callerEndpointLaw (unsh a b) s n = callerEndpointLaw b s n := by
  have e : (((unsh a b).quantum s n).disk.2.2 : Measure ℂ) =
      (fac (-a s) : ℝ≥0∞) • ((b.quantum s n).disk.2.2 : Measure ℂ) :=
    FiniteMeasure.toMeasure_smul _ _
  show P227.endpointLaw 0 (((unsh a b).quantum s n).disk.2.2 : Measure ℂ) = P227.endpointLaw 0 _
  rw [e]
  exact P229.endpointLaw_smul _ (ENNReal.coe_pos.2 (fac_pos _)).ne' ENNReal.coe_ne_top

theorem measurable_unshS (a : ℕ → ℝ) : Measurable (unshS a) :=
  ((measurable_unsh a).comp measurable_fst).prodMk measurable_snd

theorem coupling_unsh {P : Measure ComparisonBase} {Q : Measure ComparisonSample}
    (h : FreshEndpointCoupling P Q) (a : ℕ → ℝ) :
    FreshEndpointCoupling (P.map (unsh a)) (Q.map (unshS a)) := by
  refine ⟨?_, fun s => ?_⟩
  · rw [Measure.map_map measurable_fst (measurable_unshS a), ← h.1,
      Measure.map_map (measurable_unsh a) measurable_fst]
    rfl
  · have hp : ∀ b : ComparisonBase, ∀ k, IsProbabilityMeasure (callerEndpointLaw b s k) :=
      fun b k => P227.endpointLaw_prob 0 _
    have hk : Measurable fun b : ComparisonBase => Measure.infinitePi (callerEndpointLaw b s) :=
      P227.measurable_infinitePi (ν := fun k b => callerEndpointLaw b s k)
        (fun k => P227.measurable_endpointLaw 0 (measurable_subtype_coe.comp
          (P231.measurable_disk.comp (P227.measurable_quantum s k)).snd.snd)) fun k b => hp b k
    have hk' := P231.measurable_pair hk fun b => inferInstance
    have h1 := map_mixture (μ := P) (T := unsh a) (S := id)
      (κ := fun b => Measure.infinitePi (callerEndpointLaw b s))
      (κ' := fun b => Measure.infinitePi (callerEndpointLaw b s)) (measurable_unsh a)
      measurable_id hk' hk' (ae_of_all _ fun b => by
        rw [Measure.map_id]
        congr 1
        funext n; exact endpoint_unsh a b s n)
    have hm : Measurable fun w : ComparisonSample => (w.1, w.2 s) :=
      measurable_fst.prodMk ((measurable_pi_apply s).comp measurable_snd)
    refine Eq.trans ?_ h1
    rw [← h.2 s, Measure.map_map hm (measurable_unshS a),
      Measure.map_map ((measurable_unsh a).prodMap measurable_id) hm]
    rfl

end CriticalFK.P230
