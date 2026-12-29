import CriticalFK.P2207Move
import CriticalFK.P2040Plan
import CriticalFK.P1904
import CriticalFK.P2038
import CriticalFK.S44Glue
import CriticalFK.P472Curve

/-! P2207: **`P2040.Gap2`** (cuts). Almost every critical cut is `Sound` (`sound_mix`), so almost every fresh disk is a `Board` (`board_ae`), so are the disks of all callers (`P1862.transfer`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2207
open I01 S07 P1862
open K13 (Data IsExploration)
open S10 (MarkSample heightGap)

/-- The named earlier statements which are used. -/
structure Inputs : Prop where
  cuts : CriticalFK.S44.P5_3
  mixed : CriticalFK.S44.P5_3_mixed
  dense : CriticalFK.S44.Q13_dense
  clock : CriticalFK.S44.Q17_clock
  fork : CriticalFK.S44.Q13_fork
  meas : CriticalFK.S44.CriticalReadout_measurable
  law : CriticalFK.S44.Q17_law
  loops : CriticalFK.S02.CLE4SphereLaw
  walls : CriticalFK.S10.P6_1

theorem Inputs.labels (H : Inputs) : CriticalFK.S09.LabelInput_critical := by
  have q1 := P474.critMap_exists_of H.cuts
  have q2 := P460.Q13_loops_of P201.U6_1a_new
  have q3 := P460.Q13_meet_of P201.U6_1a_new
  exact S44.labelInput_of H.clock (P472.Q16_curve_of q1 P460.Q13_trunk_of q2 q3 H.dense H.clock H.meas H.law)
    (P472.Q16_exact_of q1 P460.Q13_trunk_of q2 q3 H.dense H.clock H.meas H.law)

theorem sound_mix (H : Inputs) {σ : Measure (ℝ × ℝ)} (hσ : S44.SplitLaw σ) : ∀ᵐ p ∂S44.cutMix σ, Sound p := by
  have q2 := P460.Q13_loops_of P201.U6_1a_new
  have q1 := P474.critMap_exists_of H.cuts
  filter_upwards [P2192.good_mix H.cuts H.mixed H.labels hσ, P2193.fair_mix H.cuts H.mixed H.labels H.dense H.clock hσ, P2037.solid_mix H.cuts H.mixed H.dense H.clock hσ,
    P472.ae_full4 q1 P460.Q13_trunk_of q2 (P460.Q13_meet_of P201.U6_1a_new) H.dense H.clock H.meas H.law hσ, H.clock σ hσ,
    P2005.fills_mix P460.Q13_trunk_of q2 q1 hσ] with p a1 a2 a3 ⟨h, g, hs, E⟩ hc a5
  refine ⟨a1.1, a2, a3, ?_, a5⟩
  have e : cutReadout 2 p = cutReadout 2 (p.1, g) := P472.same_run hs
  have hP := hc.2.1
  rw [e] at hP ⊢
  exact (P2042.shape_of E hP).small

theorem board_ae (H : Inputs) : OnFresh Board := by
  intro P hP c
  have b := P1904.branches (q := Sound) (fun ρ hρ h0 => show ∀ᵐ p ∂P1863.cutsOf ρ, Sound p from P475.ae_mixed h0 fun σ hσ => sound_mix H hσ) P hP c
  filter_upwards [b, P2037.split_ae H.cuts H.mixed H.dense H.clock H.fork P hP c, P1904.Gap5_of H.cuts H.mixed H.dense H.clock H.fork P hP c] with w b1 b2 b3
  exact ⟨b1, b2, b3⟩

/-- **Every caller**, for any law on spheres of the right class. -/
theorem reads_ae (H : Inputs) {Λ : Measure K13.Input} [IsProbabilityMeasure Λ] (hΛ : K13.OnSphere Λ) {q : Kernel K13.Input Data} (hq : IsExploration q Λ) :
    ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n, K13.Met r.2.1 n → Read r.2 n (marks r n) (height r n) (filling r n) := by
  filter_upwards [P1862.transfer P472.limit4 (board_ae H) Λ q inferInstance hΛ hq, P1902.Gap3_of H.loops H.walls Λ q inferInstance hΛ hq, hq.shown] with r a b s n hn
  obtain ⟨k, hk⟩ := b.2 n hn
  have F := P1864.fits_of (s.charts n hn)
  have e : points dWin = Metric.ball (0 : ℂ) 1 := by ext z; exact P1977.mem_dWin
  have ho := P1977.region_open F (C := dWin) le_rfl
  rw [e] at ho
  exact ⟨fun _ => rfl, P229.fits_emb F, ho, a n hn k hk⟩

/-- **Cuts for surfaces of every kind.** -/
theorem cuts_every (H : Inputs) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x) {q : Kernel K13.Input Data}
    (hq : IsExploration q (inputLaw x)) : ∀ᵐ w ∂K13.jointInput x q, ∀ V, P1552.Tour w V → P2040.CutFacts w V := by
  have := hq.markov
  have := K13.surface_finite hx
  refine (P2038.joint_of (P545.fieldInputs H.loops H.walls.1) hx (reads_ae H (K13.surface_onSphere hx) hq)).mono fun w hw V hV => cutFacts_of ?_
  rintro _ ⟨a, rfl⟩
  exact ⟨_, _, _, hw _ (P2038.tour_met hV.1 a)⟩

/-- **The task.** -/
theorem Gap2_of (h53 : CriticalFK.S44.P5_3) (hm : CriticalFK.S44.P5_3_mixed) (hd : CriticalFK.S44.Q13_dense)
    (hk : CriticalFK.S44.Q17_clock) (hf : CriticalFK.S44.Q13_fork) (q6 : CriticalFK.S44.CriticalReadout_measurable) (q7 : CriticalFK.S44.Q17_law)
    (hC : CriticalFK.S02.CLE4SphereLaw) (h61 : CriticalFK.S10.P6_1) : CriticalFK.P2040.Gap2 :=
  fun _ _ _ _ _ _ hb _ hq => cuts_every ⟨h53, hm, hd, hk, hf, q6, q7, hC, h61⟩ hb.1 hq

end CriticalFK.P2207
#print axioms CriticalFK.P2207.Gap2_of
