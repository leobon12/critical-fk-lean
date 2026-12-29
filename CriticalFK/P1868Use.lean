import CriticalFK.P1868Library

/-! P1868: for the proofs of the pieces: what holds for almost every sample of input and tidy exploration (`joint_ae`), and that callers of kind 1 ask nothing
(`localTarget_half`). Then the repaired text of `K13.Gap5` (`PatchPools`): with it the plan of P7.23 goes through (`P7_23_of`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1868
open CriticalFK.I01 CriticalFK.P1602
open K13 (Data IsExploration)

/-- The input law is the first marginal of the law of the full input. -/
theorem inputLaw_fst (hF : FieldInputMeasurable) {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface .free x) :
    (fieldInputLaw .marks x).map Prod.fst = I01.inputLaw x := by
  obtain ⟨p1,p2,p3,-⟩ := hF .free Ω x hx .marks marks_ok
  have hs := (P589.SurfaceInputMeasurable_of .free Ω x hx).2
  unfold fieldInputLaw I01.inputLaw
  rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable p3]
  conv_rhs => rw [← p2]
  rw [AEMeasurable.map_map_of_aemeasurable (by rw [p2]; exact hs) measurable_fst.aemeasurable]
  rfl

/-- **Almost every sample**: the input shows the exploration, and the exploration is tidy. -/
theorem joint_ae (hF : FieldInputMeasurable) {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface .free x)
    {q : Kernel SurfaceInput Data} (hq : IsExploration q (I01.inputLaw x)) (ht : IsTidy q (I01.inputLaw x)) :
    ∀ᵐ w ∂K13.jointInput x q, K13.Realizes w.1.1 w.2 ∧ TidyBase w.2.1.1 := by
  have iq := hq.markov
  have hin := hF .free Ω x hx .marks marks_ok
  have i0 := hin.1
  have ip : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff hin.2.2.1).2 i0
  have e := P599.map_compProd_pull (fieldInputLaw .marks x) (q.comap Prod.fst measurable_fst) q measurable_fst.aemeasurable
    (ae_of_all _ fun u => rfl)
  have h : ∀ᵐ r ∂(I01.inputLaw x ⊗ₘ q), K13.Realizes r.1 r.2 ∧ TidyBase r.2.1.1 := hq.shown.and ht
  rw [← inputLaw_fst hF hx, ← e] at h
  exact ae_of_ae_map (f := fun s : Full => (s.1.1,s.2)) (p := fun r => K13.Realizes r.1 r.2 ∧ TidyBase r.2.1.1) (by fun_prop) h

/-- A caller of kind 1 has no target in any window. -/
theorem localTarget_half {D : Data} (h : TidyBase D.1.1) {n : ℕ} (hn : Half n) (V : Window) (k : ℕ) : P598.localTarget D.1 n V k = none := by
  unfold P598.localTarget
  rw [dite_eq_right]
  rintro ⟨i,hi,-⟩
  rw [target_half h hn] at hi
  exact pole_outside V hi

/-- **Repaired text of `K13.Gap5`** (P1550): only tidy explorations. -/
def PatchPools : Prop := P598.ForSurfaces fun _ _ x _ _ => ∀ q, IsExploration q (I01.inputLaw x) → IsTidy q (I01.inputLaw x) →
  ∀ (n : ℕ) (K : Fin n → Set ℂ) (U : Fin n → Window), IsPatches K U →
    ∃ κ : Kernel Full (Fin n → Seeds),
      K13.IsJointPools x q (Measure.pi fun _ => seedsLaw) κ ∧ ∀ i, K13.Knows x q (U i) (κ.map fun p => p i)

/-- `K13.P7_23_actual_plan` with the repaired text. -/
theorem P7_23_of (hX : Installed) (h1 : I01.ChartsFromInput) (h2 : I01.FieldInputMeasurable) (g1 : P598.Gap1) (g2 : P598.Gap2)
    (g3 : P598.Gap3) (g5 : PatchPools) (g6 : K13.Gap6) (g7 : K13.Gap7) (g8 : K13.Gap8) : I01.P7_23_actual := by
  intro Ω _ x T F L hb _ n K U hP
  obtain ⟨p1,p2,p3,-⟩ := h2 .free Ω x hb.1 .marks marks_ok
  have i1 : IsProbabilityMeasure x.primary.law := by
    rw [← p2]; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 p1
  have i2 : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff p3).2 p1
  have i0 : IsFiniteMeasure (I01.inputLaw x) := by unfold I01.inputLaw; infer_instance
  obtain ⟨q,hq,ht⟩ := exists_tidy (hX .free Ω x hb.1)
  have i3 := hq.markov
  obtain ⟨κ,hκ,hK⟩ := g5 Ω _ x T F L hb q hq ht n K U hP
  refine ⟨K13.averaged q κ,K13.averaged_pools q κ hκ,fun i => ?_⟩
  obtain ⟨hKc,hKU,hroom⟩ := hP.1 i
  rw [K13.averaged_patch]
  exact choiceFromKnows_of h1 h2 g1 g2 g3 g6 g7 g8 Ω x T F L hb q hq (K i) (U i) hKc hKU hroom _ (K13.joint_patch q κ hκ i) (hK i)

end CriticalFK.P1868
#print axioms CriticalFK.P1868.joint_ae
#print axioms CriticalFK.P1868.P7_23_of
