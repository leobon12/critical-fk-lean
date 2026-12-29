import CriticalFK.P766JP858Nice

/-! Copy of `P858Core` for the path `jumpReadout` (P766).
P858: from the law of the remaining disk at a time `T` of the path (weights of the path, continuous tests) to the marked factorization at every
time of the exploration which is almost surely `T` (method of `P104Main`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal BoundedContinuousFunction Classical
namespace CriticalFK.P766.J.P858
open CriticalFK.P470
open S05 S07 S11 S44 P470
open P104 (cn ctest rd model jInt)
open LQGMetric (CoordJ pairJ pairJInv)

variable {n : ℕ} {T : LengthPath → ℝ≥0∞}

/-! ### The event and the picks as functions of the path -/

/-- The time, and what the past at this time sees. -/
def tm (T : LengthPath → ℝ≥0∞) (v : LengthPath) : ℝ≥0 := (T v).toNNReal
def see (T : LengthPath → ℝ≥0∞) (v : LengthPath) : ℝ≥0 × (ℝ≥0 → Split) := (tm T v, stoppedPath v (tm T v))

theorem measurable_tm (mT : Measurable T) : Measurable (tm T) := mT.ennreal_toNNReal
theorem measurable_see (mT : Measurable T) : Measurable (see T) :=
  (measurable_tm mT).prodMk (Measurable.of_eval fun _ => P104.measurable_eval measurable_id (measurable_const.min (measurable_tm mT)))
theorem measurable_at (mT : Measurable T) : Measurable fun v : LengthPath => v.val (tm T v) := P104.measurable_eval measurable_id (measurable_tm mT)

/-- The paths on which the event happens and the picks are jumps. -/
def Bs (T : LengthPath → ℝ≥0∞) (S : Set (ℝ≥0 × (ℝ≥0 → Split))) (f : ℝ≥0 × (ℝ≥0 → Split) → Fin n → ℝ≥0 × Bool) : Set LengthPath :=
  {v | T v < ⊤ ∧ see T v ∈ S ∧ v.val (tm T v) ∈ positiveSplits ∧ Function.Injective (f (see T v)) ∧ ∀ i, Jmp v (tm T v) (f (see T v) i)}

variable {S : Set (ℝ≥0 × (ℝ≥0 → Split))} {f : ℝ≥0 × (ℝ≥0 → Split) → Fin n → ℝ≥0 × Bool}

theorem measurable_Bs (mT : Measurable T) (hS : MeasurableSet S) (hf : Measurable f) : MeasurableSet (Bs T S f) := by
  have ms := measurable_see mT
  have mi : ∀ i, Measurable fun v => f (see T v) i := fun i => (measurable_pi_apply i).comp (hf.comp ms)
  refine (measurableSet_lt mT measurable_const).inter ((ms hS).inter (((measurable_at mT) P104.isOpen_positiveSplits.measurableSet).inter (MeasurableSet.inter ?_ ?_)))
  · have e : {v | Function.Injective (f (see T v))} = ⋂ i, ⋂ j, {v | f (see T v) i = f (see T v) j → i = j} := by
      ext v; simp [Function.Injective]
    change MeasurableSet {v | Function.Injective (f (see T v))}
    rw [e]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    by_cases h : i = j
    · simp [h]
    · simp only [h, imp_false]
      exact (measurableSet_eq_fun (mi i) (mi j)).compl
  · change MeasurableSet {v | ∀ i, Jmp v (tm T v) (f (see T v) i)}
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    refine (measurableSet_lt measurable_const (mi i).fst).inter ((measurableSet_le (mi i).fst (measurable_tm mT)).inter ?_)
    exact (P104.measurable_sideJump measurable_id (mi i)) (measurableSet_singleton 0).compl

theorem see_agree {v v' : LengthPath} (h1 : T v' = T v) (h2 : Agree (tm T v) v v') : see T v' = see T v := by
  have e : tm T v' = tm T v := by unfold tm; rw [h1]
  unfold see; rw [e, stopped_agree h2]

theorem Bs_agree {v v' : LengthPath} (h1 : T v' = T v) (h2 : Agree (tm T v) v v') : v' ∈ Bs T S f ↔ v ∈ Bs T S f := by
  have e : tm T v' = tm T v := by unfold tm; rw [h1]
  have hJ : ∀ i, Jmp v' (tm T v) (f (see T v) i) ↔ Jmp v (tm T v) (f (see T v) i) := fun i => by
    unfold Jmp
    refine and_congr_right fun _ => and_congr_right fun h => ?_
    rw [h2.jump h]
  unfold Bs
  simp only [mem_ofPred_eq, h1, e, see_agree h1 h2, ← h2 (tm T v) le_rfl, hJ]

/-- The test with a weight `ψ` of the value at the time. -/
def tst (mT : Measurable T) (hS : MeasurableSet S) (hf : Measurable f) {G : Fin n → S05.D → ℝ≥0∞} (mG : ∀ i, Measurable (G i))
    (iG : ∀ i, RootInvariant 2 (G i)) (lG : ∀ i d, G i d ≤ 1) {ψ : Split → ℝ≥0∞} (mψ : Measurable ψ) (lψ : ∀ x, ψ x ≤ 1) : Tst n where
  θ := (Bs T S f).indicator fun v => ψ (v.val (tm T v))
  p := fun v => f (see T v)
  G := G
  mθ := (mψ.comp (measurable_at mT)).indicator (measurable_Bs mT hS hf)
  mp := hf.comp (measurable_see mT)
  mG := mG
  iG := iG
  lθ := fun v => (indicator_le_self _ _ v).trans (lψ _)
  lG := lG

section Tst
variable (mT : Measurable T) (hS : MeasurableSet S) (hf : Measurable f) {G : Fin n → S05.D → ℝ≥0∞} (mG : ∀ i, Measurable (G i))
    (iG : ∀ i, RootInvariant 2 (G i)) (lG : ∀ i d, G i d ≤ 1) {ψ : Split → ℝ≥0∞} (mψ : Measurable ψ) (lψ : ∀ x, ψ x ≤ 1)

theorem tst_open (hO : StableO T) : (tst mT hS hf mG iG lG mψ lψ).Open T := by
  intro v v' s r h1 h2 h3
  have e1 : T v' = T v := (hO v v' s r h1 h2 h3).trans h1.symm
  have e2 : tm T v = s := by unfold tm; rw [h1, ENNReal.toNNReal_coe]
  have h4 : Agree (tm T v) v v' := e2 ▸ h3.mono h2.le
  have e3 : tm T v' = tm T v := by unfold tm; rw [e1]
  refine ⟨?_, congrArg f (see_agree e1 h4)⟩
  show (Bs T S f).indicator (fun v => ψ (v.val (tm T v))) v' = (Bs T S f).indicator (fun v => ψ (v.val (tm T v))) v
  by_cases h : v ∈ Bs T S f
  · rw [indicator_of_mem h, indicator_of_mem ((Bs_agree e1 h4).2 h), e3, h4 _ le_rfl]
  · rw [indicator_of_notMem h, indicator_of_notMem (mt (Bs_agree e1 h4).1 h)]

theorem tst_ok : (tst mT hS hf mG iG lG mψ lψ).Ok T := by
  intro v hv
  have h : v ∈ Bs T S f := by
    by_contra hc
    exact hv (indicator_of_notMem hc fun v => ψ (v.val (tm T v)))
  exact ⟨tm T v, (ENNReal.coe_toNNReal h.1.ne).symm, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

end Tst

/-! ### Measurability at the time -/

section Meas
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → E}

theorem rd_countable {r : E → ℝ≥0} (hr : Measurable r) (hc : (range r).Countable) : Measurable fun e : E => P104.rd 2 e (r e) := by
  intro B hB
  have e1 : (fun e : E => P104.rd 2 e (r e)) ⁻¹' B = ⋃ v ∈ range r, (r ⁻¹' {v} ∩ (fun e : E => P104.rd 2 e v) ⁻¹' B) := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff, exists_prop]
    exact ⟨fun h => ⟨r x, ⟨x, rfl⟩, rfl, h⟩, fun ⟨v, _, h1, h2⟩ => h1 ▸ h2⟩
  rw [e1]
  exact MeasurableSet.biUnion hc fun v _ => (hr (measurableSet_singleton _)).inter (P104.measurable_rd 2 v hB)

/-- The canonical field of the remaining disk at the time is measurable where the exploration lives. -/
theorem aem_rd (hX : AEMeasurable X μ) (hN : ∀ᵐ p ∂μ, Nice (X p)) (mT : Measurable T) (hs : ∀ᵐ p ∂μ, Survives (X p) (tm T (X p).lengths)) :
    AEMeasurable (fun p => P104.rd 2 (X p) (tm T (X p).lengths)) μ := by
  refine aemeasurable_of_tendsto_metrizable_ae' (f := fun N p => P104.rd 2 (X p) (P114.up N (tm T (X p).lengths))) (fun N => ?_)
    (by filter_upwards [hN, hs] with p a b using a.right b)
  exact (rd_countable ((P114.measurable_up N).comp ((measurable_tm mT).comp P114.measurable_lengths))
    ((P114.countable_up N).mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩))).comp_aemeasurable hX

/-- The same for the remaining disks, everywhere. -/
theorem aem_post (hX : AEMeasurable X μ) (hN : ∀ᵐ p ∂μ, Nice (X p)) (mT : Measurable T) (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) :
    AEMeasurable (fun p => postValue (X p) (tm T (X p).lengths) (ctest 2 Φ)) μ := by
  refine aemeasurable_of_tendsto_metrizable_ae' (f := fun N p => postValue (X p) (P114.up N (tm T (X p).lengths)) (ctest 2 Φ)) (fun N => ?_)
    (hN.mono fun p a => a.post Φ _)
  exact (post_countable measurable_id ((P114.measurable_up N).comp ((measurable_tm mT).comp P114.measurable_lengths))
    ((P114.countable_up N).mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩)) (P104.measurable_ctest 2 Φ)).comp_aemeasurable hX

end Meas
end CriticalFK.P766.J.P858
