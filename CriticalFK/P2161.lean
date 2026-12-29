import CriticalFK.P2161Nest
import CriticalFK.P2160
import CriticalFK.P2005
import CriticalFK.P2040Plan

/-! P2161: **`P2058.Gap2`** (two callers which look the same are one). `single_ae`: any law; `single_every`: every kind of surface, any sample space; `Gap8_of`: with `P2160.once_every` the same fact for
surfaces of random size, `P2040.Gap8`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2161
open CriticalFK.I01
open K13 (Data Input IsExploration)
open P1552 (Full Tour)

/-- The named steps which are used: those of the coverings (`P2037`) and of the ends (`P2005`). -/
structure Steps : Prop where
  base : P2037.Inputs
  p53 : CriticalFK.S07.P5_3
  p57 : CriticalFK.S07.P5_7_repaired

theorem Steps.ends (H : Steps) : P2005.Inputs :=
  ⟨⟨H.p53, H.base.cuts, H.p57, H.base.mixed, H.base.dense, H.base.clock⟩, H.base.fork, H.base.line, H.base.branches, H.base.readout, H.base.law, H.base.loops, H.base.walls⟩

theorem Steps.once (H : Steps) : P2160.Steps :=
  ⟨H.base.loops, H.base.walls, H.base.line, H.base.branches, H.base.cuts, H.base.mixed, H.base.dense, H.base.clock, H.base.fork, H.base.readout, H.base.law⟩

/-- **Every exploration**, any law on spheres of the right class. -/
theorem single_ae (H : Steps) {Λ : Measure Input} [IsProbabilityMeasure Λ] (hΛ : K13.OnSphere Λ) {q : Kernel Input Data} (hq : IsExploration q Λ) :
    ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ (w : Full) V, w.2 = r.2 → K13.IsTour w.2 V → P2058.Single w V := by
  filter_upwards [H.base.good Λ q inferInstance hΛ hq, P2037.splits_draw H.base Λ q inferInstance hΛ hq, P2005.fan_callers H.ends hΛ hq] with r G ⟨τ, S⟩ F w V hw hV
  exact single G S F hw hV

/-- **Every kind of surface, any sample space.** -/
theorem single_every (H : Steps) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x) {q : Kernel Input Data}
    (hq : IsExploration q (inputLaw x)) : ∀ᵐ w ∂K13.jointInput x q, ∀ V, Tour w V → P2058.Single w V := by
  have := K13.surface_finite hx
  have hF : FieldInputMeasurable := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of H.base.loops H.base.walls.1)
  exact (P1992.lower hF hx hq (single_ae H (K13.surface_onSphere hx) hq)).mono fun w h V hV => h w V rfl hV.1

/-- The second half of `P2040.Gap8`. -/
theorem single_typical (H : Steps) : P1552.Typical P2058.Single := fun _ _ _ _ _ _ hb _ hq => single_every H hb.1 hq

/-- The steps from what is still open; the other fields of `P2037.Inputs` are proved theorems. -/
theorem steps_of (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h61 : CriticalFK.S10.P6_1) (hdisk : CriticalFK.S10.U6_1c_disk)
    (hrem : CriticalFK.S10.U6_1c_removal) (hsg : CriticalFK.S43.U6_1a_signs) (hl : CriticalFK.S10.P5_7_line) (ha : CriticalFK.S07.P5_7a)
    (p53 : CriticalFK.S07.P5_3) (p57 : CriticalFK.S07.P5_7_repaired) (h53 : CriticalFK.S44.P5_3) (hm : CriticalFK.S44.P5_3_mixed) (hd : CriticalFK.S44.Q13_dense)
    (hk : CriticalFK.S44.Q17_clock) (hf : CriticalFK.S44.Q13_fork) (q6 : CriticalFK.S44.CriticalReadout_measurable) (q7 : CriticalFK.S44.Q17_law) : Steps :=
  ⟨⟨hC, h9, h61, hdisk, hrem, hsg, P201.U6_1a_new, P201.U6_2a_full, P221.L6_5_closed, hl, ha, h53, hm, hd, hk, hf, P474.critMap_exists_of h53, P460.Q13_trunk_of,
    P460.Q13_loops_of P201.U6_1a_new, P460.Q13_meet_of P201.U6_1a_new, q6, q7⟩, p53, p57⟩

/-- **`P2058.Gap2`.** -/
theorem Gap2_of (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h61 : CriticalFK.S10.P6_1) (hdisk : CriticalFK.S10.U6_1c_disk)
    (hrem : CriticalFK.S10.U6_1c_removal) (hsg : CriticalFK.S43.U6_1a_signs) (hl : CriticalFK.S10.P5_7_line) (ha : CriticalFK.S07.P5_7a)
    (p53 : CriticalFK.S07.P5_3) (p57 : CriticalFK.S07.P5_7_repaired) (h53 : CriticalFK.S44.P5_3) (hm : CriticalFK.S44.P5_3_mixed) (hd : CriticalFK.S44.Q13_dense)
    (hk : CriticalFK.S44.Q17_clock) (hf : CriticalFK.S44.Q13_fork) (q6 : CriticalFK.S44.CriticalReadout_measurable) (q7 : CriticalFK.S44.Q17_law) : CriticalFK.P2058.Gap2 :=
  fun _ _ _ _ _ _ _ _ hx _ hq => (single_every (steps_of hC h9 h61 hdisk hrem hsg hl ha p53 p57 h53 hm hd hk hf q6 q7) hx.1 hq).mono fun _ h => h

/-- **`P2040.Gap8`**: both facts for surfaces of random size, any sample space. -/
theorem Gap8_of (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h61 : CriticalFK.S10.P6_1) (hdisk : CriticalFK.S10.U6_1c_disk)
    (hrem : CriticalFK.S10.U6_1c_removal) (hsg : CriticalFK.S43.U6_1a_signs) (hl : CriticalFK.S10.P5_7_line) (ha : CriticalFK.S07.P5_7a)
    (p53 : CriticalFK.S07.P5_3) (p57 : CriticalFK.S07.P5_7_repaired) (h53 : CriticalFK.S44.P5_3) (hm : CriticalFK.S44.P5_3_mixed) (hd : CriticalFK.S44.Q13_dense)
    (hk : CriticalFK.S44.Q17_clock) (hf : CriticalFK.S44.Q13_fork) (q6 : CriticalFK.S44.CriticalReadout_measurable) (q7 : CriticalFK.S44.Q17_law) : CriticalFK.P2040.Gap8 := by
  have H := steps_of hC h9 h61 hdisk hrem hsg hl ha p53 p57 h53 hm hd hk hf q6 q7
  intro Ω _ x T F L hb q hq
  filter_upwards [P2160.once_every H.once hb.1 hq, single_every H hb.1 hq] with w h1 h2 V hV using ⟨h1 V hV, h2 V hV⟩

end CriticalFK.P2161
#print axioms CriticalFK.P2161.Gap2_of
#print axioms CriticalFK.P2161.Gap8_of
