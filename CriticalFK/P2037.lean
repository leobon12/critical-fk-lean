import CriticalFK.P2037Stay
import CriticalFK.P2037Tour
import CriticalFK.P1862Close
import CriticalFK.P1552Plan
import CriticalFK.K13OneLaw

/-! P2037: `P1552.Gap2` (coverings). General forms: `coverings_draw` (any probability law on spheres of the right class with an exploration), `coverings_every` (surfaces of every
kind, on any sample space); the goal is the case of random size. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2037
open I01
open K13 (Data IsExploration)
open P1552 (Full Coverings)

/-- The earlier statements which are used: those of `P1862.good_of`. -/
structure Inputs : Prop where
  loops : CriticalFK.S02.CLE4SphereLaw
  sides : CriticalFK.S08.P5_9
  walls : CriticalFK.S10.P6_1
  disk : CriticalFK.S10.U6_1c_disk
  removal : CriticalFK.S10.U6_1c_removal
  signs : CriticalFK.S43.U6_1a_signs
  layers : CriticalFK.S10.U6_1a
  chain : CriticalFK.S10.U6_2a
  fan : CriticalFK.S10.L6_5
  line : CriticalFK.S10.P5_7_line
  branches : CriticalFK.S07.P5_7a
  cuts : CriticalFK.S44.P5_3
  mixed : CriticalFK.S44.P5_3_mixed
  dense : CriticalFK.S44.Q13_dense
  clock : CriticalFK.S44.Q17_clock
  fork : CriticalFK.S44.Q13_fork
  crit : CriticalFK.S44.CritMap_exists
  trunk : CriticalFK.S44.Q13_trunk
  touching : CriticalFK.S44.Q13_loops
  meet : CriticalFK.S44.Q13_meet
  readout : CriticalFK.S44.CriticalReadout_measurable
  law : CriticalFK.S44.Q17_law

theorem Inputs.good (H : Inputs) : P1862.Typical P1862.Good :=
  P1862.good_of P472.limit4 (P1900.Gap1_of H.loops H.sides H.walls H.disk H.removal P201.U6_1a_new H.signs) (P1901.Gap2_of H.signs H.loops H.walls)
    (P1902.Gap3_of H.loops H.walls) (P1903.Gap4_of H.line H.branches H.mixed) (P1904.Gap5_of H.cuts H.mixed H.dense H.clock H.fork)
    (P1905.Gap6_of P472.limit4 H.layers H.chain H.fan H.line H.crit H.branches H.trunk H.touching H.meet H.dense H.clock H.readout H.law)

/-- **Times of separation for every caller**, any law. -/
theorem splits_draw (H : Inputs) : P1862.Typical fun r => ∃ τ, Splits r τ := by
  intro Λ q a b hq
  filter_upwards [P1902.Gap3_of H.loops H.walls Λ q a b hq,
    P1862.transfer P472.limit4 (split_ae H.cuts H.mixed H.dense H.clock H.fork) Λ q a b hq] with r h1 h2
  have h : ∀ n, ∃ f, K13.Met r.2.1 n → Split (P1862.marks r n) (P1862.height r n) (P1862.filling r n) f := fun n => by
    by_cases hn : K13.Met r.2.1 n
    · obtain ⟨k, hk⟩ := h1.2 n hn
      obtain ⟨f, hf⟩ := h2 n hn k hk
      exact ⟨f, fun _ => hf⟩
    · exact ⟨fun _ _ => 0, fun h => absurd h hn⟩
  choose τ hτ using h
  exact ⟨τ, hτ⟩

/-- **Any law** Λ with `IsExploration q Λ` on spheres of the right class. For almost every input with its exploration: every tour has the clauses of `Coverings`. -/
theorem coverings_draw (H : Inputs) :
    P1862.Typical fun r => ∀ (w : Full) V, w.2 = r.2 → K13.IsTour r.2 V → Coverings w V := by
  intro Λ q a b hq
  filter_upwards [H.good Λ q a b hq, splits_draw H Λ q a b hq] with r G ⟨τ, S⟩ w V hw hV
  exact coverings_of G S hV hw

/-- **Every kind of surface**: random size and exact size, on any sample space. -/
theorem coverings_every (H : Inputs) (hF : CriticalFK.I01.FieldInputMeasurable) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}
    (hx : IsSurface κ x) {q : Kernel K13.Input Data} (hq : IsExploration q (inputLaw x)) :
    ∀ᵐ w ∂K13.jointInput x q, ∀ V, P1552.Tour w V → Coverings w V := by
  have := hq.markov
  have hp : IsProbabilityMeasure (inputLaw x) :=
    (Measure.isProbabilityMeasure_map_iff (K13.surface_input hx).2).2 (K13.surface_input hx).1
  have hin := hF κ Ω x hx .marks (by decide)
  have i0 := hin.1
  have ip : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff hin.2.2.1).2 i0
  have e := P599.map_compProd_pull (fieldInputLaw .marks x) (q.comap Prod.fst measurable_fst) q measurable_fst.aemeasurable
    (ae_of_all _ fun u => rfl)
  have h := coverings_draw H (inputLaw x) q hp (K13.surface_onSphere hx) hq
  have e1 : (fieldInputLaw .marks x).map Prod.fst = inputLaw x := by
    have hs := (P589.SurfaceInputMeasurable_of κ Ω x hx).2
    unfold fieldInputLaw inputLaw
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hin.2.2.1]
    conv_rhs => rw [← hin.2.1]
    rw [AEMeasurable.map_map_of_aemeasurable (by rw [hin.2.1]; exact hs) measurable_fst.aemeasurable]
    rfl
  rw [← e1, ← e] at h
  have h' := ae_of_ae_map (f := fun s : Full => (s.1.1, s.2)) (by fun_prop) h
  exact h'.mono fun w k V hV => k w V rfl hV.1

/-- **The task.** -/
theorem Gap2_of (hF : CriticalFK.I01.FieldInputMeasurable) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9)
    (h61 : CriticalFK.S10.P6_1) (hdisk : CriticalFK.S10.U6_1c_disk) (hrem : CriticalFK.S10.U6_1c_removal)
    (hsg : CriticalFK.S43.U6_1a_signs) (hs' : CriticalFK.S10.U6_1a) (h62 : CriticalFK.S10.U6_2a) (h65 : CriticalFK.S10.L6_5)
    (hl : CriticalFK.S10.P5_7_line) (ha : CriticalFK.S07.P5_7a) (h53 : CriticalFK.S44.P5_3) (hm : CriticalFK.S44.P5_3_mixed)
    (hd : CriticalFK.S44.Q13_dense) (hk : CriticalFK.S44.Q17_clock) (hf : CriticalFK.S44.Q13_fork) (hcm : CriticalFK.S44.CritMap_exists)
    (q1 : CriticalFK.S44.Q13_trunk) (q2 : CriticalFK.S44.Q13_loops) (q3 : CriticalFK.S44.Q13_meet)
    (q6 : CriticalFK.S44.CriticalReadout_measurable) (q7 : CriticalFK.S44.Q17_law) : CriticalFK.P1552.Gap2 :=
  fun _ _ _ _ _ _ hx _ hq =>
    coverings_every ⟨hC, h9, h61, hdisk, hrem, hsg, hs', h62, h65, hl, ha, h53, hm, hd, hk, hf, hcm, q1, q2, q3, q6, q7⟩ hF hx.1 hq

end CriticalFK.P2037
#print axioms CriticalFK.P2037.Gap2_of
