import CriticalFK.P2160Disk
import CriticalFK.P2037
import CriticalFK.P2038Law
import CriticalFK.P1905
import CriticalFK.P1992
import CriticalFK.P472Curve
import CriticalFK.P463Transport
import CriticalFK.P221FanInput
import CriticalFK.P2058Plan

/-! P2160: **`P2058.Gap1`** (two routes of one caller through one point). The facts on one disk (`P2160Disk`) hold for fresh disks (`lines_ae`), so for all callers of every exploration (`once_ae`,
`once_every`: every kind of surface, any sample space). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2160
open CriticalFK.I01
open K13 (Met Data Input IsExploration)
open P1552 (Full Visits Tour life track Agree)
open P1862 (OnFresh marks filling)
open S10 (MarkSample heightGap)

/-- The named steps which are used. -/
structure Steps : Prop where
  loops : CriticalFK.S02.CLE4SphereLaw
  walls : CriticalFK.S10.P6_1
  line : CriticalFK.S10.P5_7_line
  branches : CriticalFK.S07.P5_7a
  cuts : CriticalFK.S44.P5_3
  mixed : CriticalFK.S44.P5_3_mixed
  dense : CriticalFK.S44.Q13_dense
  clock : CriticalFK.S44.Q17_clock
  fork : CriticalFK.S44.Q13_fork
  readout : CriticalFK.S44.CriticalReadout_measurable
  law : CriticalFK.S44.Q17_law

/-- **Fresh disks.** -/
theorem lines_ae (H : Steps) : OnFresh Lines := by
  intro P hP c
  have hL : S04.L4_4_limit := P472.limit4
  have hC := P474.critMap_exists_of H.cuts
  have q2 := P460.Q13_loops_of P201.U6_1a_new
  have q3 := P460.Q13_meet_of P201.U6_1a_new
  have hO := P1862.ordinary hL hP
  have := hO.1
  have := P212.prob_gff (c * heightGap)
  have hp : IsProbabilityMeasure (P.map P212.marksList) := P212.prob_map P212.measurable_marksList
  have a1 := P1905.cuts_ae hL H.branches (R := fun p => ∃ h g, P114.Same p.2 g ∧ P472.Smp h p.1 g) (fun ρ hρ => by
    filter_upwards [P472.ae_smp hC P460.Q13_trunk_of q2 q3 H.dense H.clock hρ] with p ⟨h, g, S, e⟩ using ⟨h, g, e, S⟩) P hP c
  have a2 := P2038.fresh_straight H.line P463.Q13_transport_of
    (P472.Q16_curve_of hC P460.Q13_trunk_of q2 q3 H.dense H.clock H.readout H.law) H.clock P hP c
  have a3 := P212.ae_image P212.measurable_marksList (P221.L6_5_closed.1 dWin S10.round_isJordanWindow c _ hp (P212.marks_ordinary hO))
  filter_upwards [P2037.fan_ae H.cuts H.mixed H.dense H.clock H.fork P hP c, a1, a2, a3] with w b1 b2 b3 b4
  exact ⟨b1, b2, fun j => (b3 j).2, (b4 0).2.1⟩

/-- The clause of `P2058.Once` for one caller. -/
def OnceAt (D : Data) (n : ℕ) : Prop :=
  ∀ j k (s s' : ℝ≥0), (s : ℝ≥0∞) < life D n j → (s' : ℝ≥0∞) < life D n k → track D n j s = track D n k s' → s = s' ∧ ∀ q < s, Agree D n j k q

/-- One caller: the chart is injective. -/
theorem once_at {r : P1832.Tour} {n : ℕ} (L : Lines (marks r n) (P1862.height r n) (filling r n))
    (hi : InjOn (K13.quantum r.2.1 n).embed (closure IGBlueprint.D)) : OnceAt r.2 n := by
  intro j k s s' hs hs' e
  have mem : ∀ i (u : ℝ≥0), (u : ℝ≥0∞) < life r.2 n i → (K13.branchOf r.2.1 n i).exploration.geometry.trunk u ∈ closure IGBlueprint.D := fun i u hu => by
    have h := (L.line i).mem (time_le (L.line i) hu)
    have h1 : S07.completedTrunk (P1862.br (marks r n) (P1862.height r n) (filling r n) i) u = (K13.branchOf r.2.1 n i).exploration.geometry.trunk u :=
      S07.completedTrunk_before _ u hu
    rwa [h1] at h
  obtain ⟨h1, h2⟩ := once_disk L hs hs' (hi (mem j s hs) (mem k s' hs') e)
  refine ⟨h1, fun q hq => ?_⟩
  rcases h2 with rfl | h2
  · exact fun p _ => ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩⟩
  · intro p hp
    obtain ⟨g1, g2⟩ := h2 q hq p hp
    refine ⟨congrArg (K13.quantum r.2.1 n).embed g1, fun σ => ⟨(g2 σ).1, fun h0 => ⟨((g2 σ).2 h0).1, ?_⟩⟩⟩
    rw [P2037.piece_image, P2037.piece_image, ((g2 σ).2 h0).2]

/-- **Every caller of every exploration**, any law. -/
theorem once_ae (H : Steps) {Λ : Measure Input} [IsProbabilityMeasure Λ] (hΛ : K13.OnSphere Λ) {q : Kernel Input Data} (hq : IsExploration q Λ) :
    ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n, Met r.2.1 n → OnceAt r.2 n := by
  filter_upwards [P1902.Gap3_of H.loops H.walls Λ q inferInstance hΛ hq, P1862.transfer P472.limit4 (lines_ae H) Λ q inferInstance hΛ hq, hq.shown] with r h1 h2 h3 n hn
  obtain ⟨z, hz⟩ := h1.2 n hn
  exact once_at (h2 n hn z hz) (h3.charts n hn).2.1

/-- **Every kind of surface, any sample space.** -/
theorem once_every (H : Steps) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x) {q : Kernel Input Data}
    (hq : IsExploration q (inputLaw x)) : ∀ᵐ w ∂K13.jointInput x q, ∀ V, Tour w V → P2058.Once w V := by
  have := K13.surface_finite hx
  have hF : FieldInputMeasurable := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of H.loops H.walls.1)
  refine (P1992.lower hF hx hq (once_ae H (K13.surface_onSphere hx) hq)).mono fun w h V hV => ?_
  rintro n ⟨a, rfl⟩
  exact h _ (P2038.tour_met hV.1 a)

/-- The first half of `P2040.Gap8`: surfaces of random size. -/
theorem once_typical (H : Steps) : P1552.Typical P2058.Once := fun _ _ _ _ _ _ hb _ hq => once_every H hb.1 hq

/-- **`P2058.Gap1`.** -/
theorem Gap1_of (hC : CriticalFK.S02.CLE4SphereLaw) (h6 : CriticalFK.S10.P6_1) (hl : CriticalFK.S10.P5_7_line) (ha : CriticalFK.S07.P5_7a)
    (h53 : CriticalFK.S44.P5_3) (hm : CriticalFK.S44.P5_3_mixed) (hd : CriticalFK.S44.Q13_dense) (hk : CriticalFK.S44.Q17_clock)
    (hf : CriticalFK.S44.Q13_fork) (q6 : CriticalFK.S44.CriticalReadout_measurable) (q7 : CriticalFK.S44.Q17_law) : CriticalFK.P2058.Gap1 :=
  fun _ _ _ _ _ _ _ _ hx _ hq => (once_every ⟨hC, h6, hl, ha, h53, hm, hd, hk, hf, q6, q7⟩ hx.1 hq).mono fun _ h => h

end CriticalFK.P2160
#print axioms CriticalFK.P2160.Gap1_of
#print axioms CriticalFK.P2160.once_typical
