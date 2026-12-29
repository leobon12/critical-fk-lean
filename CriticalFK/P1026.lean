import CriticalFK.P987Plan
import CriticalFK.P230Law

/-! P1026: nested loops in the charts of the nodes with constant boundary values (`P987.Gap1`).
The chart of a node depends only on `cut ν`; the field in the chart, minus its boundary value, is a zero-boundary field
which is independent of `cut ν` (`P609.fresh_k`). So `RandomChart` applies, with the law of `cut ν` for the charts. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P1026
open CriticalFK.P25 CriticalFK.P25.Tr CriticalFK.P609
open ST3 (mapCollection)

/-- The chart of a node reads the shorter nodes only. -/
theorem ch_agree (T : Tr) {ω ω' : Om} : ∀ ν : Nd, (∀ κ : Nd, κ.length < ν.length → ω κ = ω' κ) → T.ch ν ω = T.ch ν ω'
  | [], _ => rfl
  | i :: ν, h => by
    have h1 := ch_agree T ν fun κ hκ => h κ (hκ.trans (Nat.lt_succ_self _))
    show T.ch ν ω ∘ (T.S ν).kid i (ω ν) = T.ch ν ω' ∘ (T.S ν).kid i (ω' ν)
    rw [h ν (Nat.lt_succ_self _), h1]

theorem cut_ch (T : Tr) (ν : Nd) (ω : Om) : T.ch ν (cut ν ω) = T.ch ν ω :=
  ch_agree T ν fun κ hκ => ite_eq_right fun ⟨μ, h⟩ => by
    rw [h, List.length_append] at hκ; exact absurd hκ (not_lt.2 (Nat.le_add_left _ _))

/-- The characters of the zero-boundary field. -/
theorem zero_char (Φ : HTest) : ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂P460.zeroLaw = gc H (fun _ => 0) Φ := by
  rw [Lib.N37_3.integral_exp_gffLaw (m := fun _ => 0) ((locallyIntegrable_const (0 : ℝ)).locallyIntegrableOn _) Φ]
  unfold gc
  simp only [zero_mul, integral_zero]
  rfl

/-- **The field of a tree with constant boundary value**, minus this value, has zero boundary values. -/
theorem field_law {k : Kn} (hk : k.Vk) (hc : k.val.2 = k.val.1) {N : Kernel Om HField} (hN : Ker k one N) :
    ((TK k one).P ⊗ₘ N).map (fun q => shift q.2 (-k.val.1)) = P460.zeroLaw := by
  have := hN.mar
  have := (ok1 hk).prob
  have := zero_prob
  have hs : Measurable fun q : Om × HField => shift q.2 (-k.val.1) := (P230.measurable_shift_const _).comp measurable_snd
  have : IsProbabilityMeasure (((TK k one).P ⊗ₘ N).map (fun q => shift q.2 (-k.val.1))) :=
    (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).2 inferInstance
  refine field_ext fun Φ => ?_
  have hm : Measurable fun q : Om × HField => Complex.exp (Complex.I * (q.2 Φ : ℂ)) := (P460.meas_exp Φ).comp measurable_snd
  have hint : Integrable (fun q : Om × HField => Complex.exp (Complex.I * (q.2 Φ : ℂ))) ((TK k one).P ⊗ₘ N) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x => P460.norm_exp1 _)
  have e : ∀ u : HField, Complex.exp (Complex.I * ((shift u (-k.val.1)) Φ : ℂ)) =
      Complex.exp (Complex.I * ((-k.val.1 * mass Φ : ℝ) : ℂ)) * Complex.exp (Complex.I * (u Φ : ℂ)) := fun u => by
    rw [Lib.N25_2Pin.shift_apply, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [integral_map hs.aemeasurable (P460.meas_exp Φ).aestronglyMeasurable, zero_char]
  simp only [e]
  rw [integral_const_mul, Measure.integral_compProd hint]
  simp only [hN.ch]
  rw [mean_k hk one_pos' Φ, hc]
  unfold gc
  have e2 : ∫ z in H, two k.val.1 k.val.1 z * Φ z = k.val.1 * mass Φ := by
    have h0 : ∀ z ∉ H, Φ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (Φ.tsupport_subset h)
    simp only [two_same]
    rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero h0]; rfl
  rw [e2, ← Complex.exp_add]
  congr 1
  simp only [zero_mul, integral_zero]
  push_cast; ring

/-- One node. -/
theorem node (hR : RandomChart) {k : Kn} (hk : k.Vk) {N : Kernel Om HField} (hN : Ker k one N) (ν : Nd)
    (hc : (sta k ν).val.2 = (sta k ν).val.1) : ∀ᵐ q ∂(TK k one).P ⊗ₘ N, q.1 ∈ (TK k one).ex ν →
    ∀ (W : Window) (K : Fld W), points W = P460.dsk '' V ((TK k one).ch ν q.1) →
      pullAdd hWin (fun z => P460.dsk (localCoord ((TK k one).ch ν q.1) z)) (fun _ => 0) K = pr ((TK k one).ch ν q.1) q.2 →
      Seen ((TK k one).ch ν q.1) (mapCollection TT' (P38.nestingCollectionReader W (sta k ν).val.1 K))
        (L (shift (pr ((TK k one).ch ν q.1) q.2) (-(sta k ν).val.1))) := by
  have h := ok1 hk
  have hv := sta_vk hk ν
  have := h.prob
  have := (ok1 hv).prob
  have := hN.mar
  have := zero_prob
  obtain ⟨N', h1, h2⟩ := fresh_k hk hN ν
  have := h1.mar
  set c := (sta k ν).val.1
  have hE : MeasurableSet {q : Om × HField | q.1 ∈ (TK k one).ex ν} := measurable_fst (h.mex ν)
  have hct := meas_cut ν
  have : IsProbabilityMeasure ((TK k one).P.map (cut ν)) := (Measure.isProbabilityMeasure_map_iff hct.aemeasurable).2 inferInstance
  -- the random chart, with the law of the outside
  have r := hR Om _ ((TK k one).P.map (cut ν)) ((TK k one).ch ν) inferInstance (h.gd ν)
    (fun z hz => Lib.N34_4.OfChordMeas.measurable_value.comp (h.mch ν z hz)) c
  have r1 := (((Measure.restrict_le_self (s := (TK k one).ex ν)).absolutelyContinuous.map hct).prod
    (Measure.AbsolutelyContinuous.refl P460.zeroLaw)).ae_le r
  have hs : Measurable fun q : Om × HField => shift q.2 (-c) := (P230.measurable_shift_const _).comp measurable_snd
  rw [← field_law hv hc h1, ← Measure.map_id (μ := ((TK k one).P.restrict ((TK k one).ex ν)).map (cut ν)),
    Measure.map_prod_map _ _ measurable_id hs] at r1
  have r2 := ae_of_ae_map (measurable_id.prodMap hs).aemeasurable r1
  rw [← h2] at r2
  have hp : Measurable fun q : Om × HField => pr ((TK k one).ch ν q.1) q.2 := P468.measurable_nodeField h ν
  have r3 := ae_of_ae_map ((hct.comp measurable_fst).prodMk (((P201.meas_sb ν).comp measurable_fst).prodMk hp)).aemeasurable r2
  filter_upwards [(ae_restrict_iff' hE).1 r3] with q hq hx W K hW hK
  have hq' := hq hx W K
  simp only [Prod.map, id, Function.comp_apply, cut_ch] at hq'
  refine hq' hW ?_
  rw [hK, Lib.N25_2Pin.shift_shift, neg_add_cancel, Lib.N25_2Pin.shift_zero]

/-- **`P987.Gap1`.** -/
theorem Gap1_of : CriticalFK.P987.Gap1 := fun hR k hk N hN => by
  refine ae_all_iff.2 fun ν => ?_
  by_cases hc : (sta k ν).val.2 = (sta k ν).val.1
  · filter_upwards [node hR hk hN ν hc] with q hq _ using hq
  · exact ae_of_all _ fun q h => absurd h hc

#print axioms Gap1_of
end CriticalFK.P1026
