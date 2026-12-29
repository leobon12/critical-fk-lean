import CriticalFK.P2005Law
import CriticalFK.P2005Tour
import CriticalFK.P1553Plan
import CriticalFK.P1993Defs

/-! P2005: **`P1553.Gap1`** (FINISH): what the branches of the callers do at their end, for almost every exploration.
`finish_ae` is the form for every law with `K13.IsExploration` on the class of the marked sphere; `finish_every` the form for surfaces of every kind
(the half `Finish` of `P1993.Gap1`); `Gap1_of` is the special case of random sizes. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2005
open CriticalFK.I01
open P1552 P1553
open K13 (IsExploration)

/-- What is needed of one explored input r. -/
def Ended (r : P1832.Tour) : Prop := ∀ w : Full, (w.1.1, w.2) = r → ∀ V, P1552.Tour w V → P1553.Finish w V

/-- **Finish, for every law** on the class of the marked sphere and every exploration of it. -/
theorem finish_ae (H : Inputs) {Λ : Measure K13.Input} [IsProbabilityMeasure Λ] (hΛ : K13.OnSphere Λ) {q : Kernel K13.Input K13.Data}
    (hq : IsExploration q Λ) : ∀ᵐ r ∂(Λ ⊗ₘ q), Ended r := by
  filter_upwards [fan_callers H hΛ hq, P1860.nice_ae H.cut hq, hq.shown] with r h1 h2 h3
  rintro w rfl V hV
  exact finish_of hV (fun n hn => (h3.charts n hn).2.1) h1 h2

/-- The first component of the joint input, for every kind (as in `P1993.tour_every`). -/
theorem joint_ae (hF : FieldInputMeasurable) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x)
    {q : Kernel K13.Input K13.Data} [IsMarkovKernel q] {Q : P1832.Tour → Prop} (h : ∀ᵐ r ∂(inputLaw x ⊗ₘ q), Q r) :
    ∀ᵐ w ∂K13.jointInput x q, Q (w.1.1, w.2) := by
  have hin := hF κ Ω x hx .marks (by decide)
  have i0 := hin.1
  have ip : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff hin.2.2.1).2 i0
  have e := P599.map_compProd_pull (fieldInputLaw .marks x) (q.comap Prod.fst measurable_fst) q measurable_fst.aemeasurable
    (ae_of_all _ fun u => rfl)
  have e1 : (fieldInputLaw .marks x).map Prod.fst = inputLaw x := by
    have hs := (P589.SurfaceInputMeasurable_of κ Ω x hx).2
    unfold fieldInputLaw inputLaw
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hin.2.2.1]
    conv_rhs => rw [← hin.2.1]
    rw [AEMeasurable.map_map_of_aemeasurable (by rw [hin.2.1]; exact hs) measurable_fst.aemeasurable]
    rfl
  rw [← e1, ← e] at h
  exact ae_of_ae_map (f := fun s : Full => (s.1.1, s.2)) (p := Q) (by fun_prop) h

/-- **Finish, for surfaces of every kind**, also of exact size: the second half of `P1993.Gap1`. -/
theorem finish_every (H : Inputs) (hF : FieldInputMeasurable) :
    P1993.EveryKind fun r => ∀ A, P1552.Tour r A → P1553.Finish r A := by
  intro κ Ω _ _ x T F L hx q hq
  have := hq.markov
  have := K13.surface_finite hx.1
  exact (joint_ae hF hx.1 (finish_ae H (K13.surface_onSphere hx.1) hq)).mono fun w hw => hw w rfl

/-- **`P1553.Gap1`.** -/
theorem Gap1_of (hF : I01.FieldInputMeasurable) (h1 : S07.P5_3) (h2 : S44.P5_3) (h3 : S07.P5_7_repaired) (h4 : S44.P5_3_mixed)
    (h5 : S44.Q13_dense) (h6 : S44.Q17_clock) (h7 : S44.Q13_fork) (h8 : S10.P5_7_line) (h9 : S07.P5_7a) (h10 : S44.CriticalReadout_measurable)
    (h11 : S44.Q17_law) (h12 : S02.CLE4SphereLaw) (h13 : S10.P6_1) : CriticalFK.P1553.Gap1 := by
  intro Ω _ x T F L hx q hq
  have := hq.markov
  have := K13.surface_finite hx.1
  exact (joint_ae hF hx.1 (finish_ae ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7, h8, h9, h10, h11, h12, h13⟩ (K13.surface_onSphere hx.1) hq)).mono fun w hw => hw w rfl

end CriticalFK.P2005
