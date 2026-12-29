import CriticalFK.P2038Law
import CriticalFK.P1552Plan
import CriticalFK.K13OneLaw
import CriticalFK.P545Products

/-! P2038: **`P1552.Gap3`** (the trunk is a simple curve, the level line of S11), and the same for surfaces of every kind (`level_every`, for `P1993.Gap1`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2038
open CriticalFK.I01
open K13 (Data IsExploration)

/-- What holds for almost every input with its exploration holds after the field J is added, for surfaces of every kind. -/
theorem joint_of (hF : FieldInputMeasurable) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x)
    {q : Kernel K13.Input Data} [IsMarkovKernel q] {p : K13.Input × Data → Prop} (h : ∀ᵐ r ∂(inputLaw x ⊗ₘ q), p r) :
    ∀ᵐ w ∂K13.jointInput x q, p (w.1.1, w.2) := by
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
  exact ae_of_ae_map (f := fun s : P1552.Full => (s.1.1, s.2)) (p := p) (by fun_prop) h

/-- **Level for surfaces of every kind.** -/
theorem level_every (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (h4 : S10.P5_7_line) (ht : S44.Q13_transport) (hc : S44.Q16_curve) (hk : S44.Q17_clock)
    (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (hx : IsSurface κ x) (q : Kernel K13.Input Data)
    (hq : IsExploration q (inputLaw x)) : ∀ᵐ w ∂K13.jointInput x q, ∀ V, P1552.Tour w V → P1552.Level w V := by
  have := hq.markov
  have := K13.surface_finite hx
  exact (joint_of (P545.fieldInputs hC h6.1) hx (levels_ae hC h6 h4 ht hc hk (K13.surface_onSphere hx) hq)).mono fun w hw V hV => level_of hw hV.1

/-- **`P1552.Gap3`.** -/
theorem Gap3_of (hC : CriticalFK.S02.CLE4SphereLaw) (h6 : CriticalFK.S10.P6_1) (h4 : CriticalFK.S10.P5_7_line) (ht : CriticalFK.S44.Q13_transport)
    (hc : CriticalFK.S44.Q16_curve) (hk : CriticalFK.S44.Q17_clock) : CriticalFK.P1552.Gap3 :=
  fun Ω _ x _ _ _ hb q hq => level_every hC h6 h4 ht hc hk .free Ω x hb.1 q hq

end CriticalFK.P2038
#print axioms CriticalFK.P2038.Gap3_of
