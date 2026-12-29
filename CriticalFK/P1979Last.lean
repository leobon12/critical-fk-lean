import CriticalFK.P1979Birth
import CriticalFK.P1979Node
import CriticalFK.P1979Scene
import CriticalFK.P1947

/-! P1979: **the clause of the exploration for total area one** (`UnitRealizedSome_of`), from the pieces of P1854. The pair of area one is read from the SAME scene, with
another common length (`Scene.resize`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1979
open I01 S48 P1637 P1854

/-- **`P1854.ChartLaws` for the scene with the new length.** -/
theorem charts_unit {Λ Λ' : Measure Scene} {M : ℕ → Set Scene} {D : ℕ → Scene → Window} {m : ℕ → Scene → ℝ} (H : P1945.Setting Λ M D m) (hs : IsSeen Λ Λ')
    (hN : ∀ᵐ p ∂Λ.prod tapesLaw, NodesAt p.1 p.2) (hC : ChartLaws Λ) (hJ : S44.R_jumpNodes) : ChartLaws (Λ'.map unit) := by
  have p := hs.prob
  have hg : ∀ᵐ p ∂Λ'.prod tapesLaw, P1945.Good p.1 p.2 := hs.two.ae_le H.good
  have h1 : Measurable fun d : K13.Base => (K13.alone (K13.withBase d)).1 :=
    K13.alone_measurable.comp (f := fun d : K13.Base => ((K13.withBase d,pole) : K13.Data)) ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  have K : NodeIn (Λ'.map unit) := ⟨(Measure.isProbabilityMeasure_map_iff unit_meas.aemeasurable).2 p, picks_unit H.scene hs hN hC,
    h1.comp_aemeasurable (base_unit H.scene hs hN hC), birth_unit H hs hN hC, push (P := fun p => P1945.FieldOK p.1.field) (hg.mono fun _ h => h.field)⟩
  exact ⟨picks_unit H.scene hs hN hC, birth_unit H hs hN hC, root_unit H.scene hs hN hC, numbers_unit H.scene hs hN hC, touch_unit H.scene hs hN hC, nodes_law K hJ⟩

/-- **`P1854.Gap8` for a pair of area one** (the proof of `P1947.Gap8_of`). -/
theorem shows_unit {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {ζ : Z → P1854.Seed}
    {K : Kernel (Core Z) EmbeddedPart} {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {q : Y → Core Z} {E : Y → EmbeddedPart} {S : Y → Scene}
    (r : IsUnitReading Φ ζ K μ q E S) (hside : ∀ᵐ y ∂μ, ∀ b, P1947.SideOK Φ ((q y).2.2 b) (ζ ((q y).2.2 b))) :
    ∀ᵐ y ∂μ, ∀ D V, DataFits (S y) (tapesOf ζ (q y)) D → K13.IsTour D V → (∀ A : Adr, State (S y) (tapesOf ζ (q y)) D A (V (sideAddress A.1 A.2))) →
      let v : K13.Input := (coreTree Φ (q y),E y)
      ∀ a, (∃ p, K13.nodeAt v a = some p ∧ (V a).Shows D.1 a p) ∧
        K13.core v a = closure ((K13.quantum D.1 (V a).caller).embed '' (V a).part) ∧
        K13.frame v.2.1.1.1 '' K13.placed v a = closure ((K13.quantum D.1 (V a).caller).embed '' (V a).part) := by
  filter_upwards [hside, r.reads, ae_of_ae_map r.scene.aemeasurable r.frame.shape] with y hq R hS D V _ _ hV
  obtain ⟨e, -, hfit, he⟩ := R.glued
  intro v a
  have s := hV (P661.sideOf a)
  rw [P661.sideAddress_sideOf] at s
  have hpart : closure ((K13.quantum D.1 (V a).caller).embed '' (V a).part) = K13.frame (E y).1.1.1 '' gluedCell Φ (q y).2 e a := by
    rw [s.part]; exact P1947.part_closure hq R he a
  refine ⟨⟨_, rfl, P1947.shows_at hq R hS.len s⟩, ?_, ?_⟩
  · rw [hpart]; exact P1947.core_eq (fun b => (hq b).good) (fun b => (hq b).onto) (fun _ => rfl) hfit.cells a
  · rw [hpart]; exact congrArg _ (P1947.placed_eq (fun b => (hq b).good) hfit.cells a)

/-- **One sphere of area one with its exploration.** The hypotheses `g1` ... `g7` are pieces of the plan P1854, `s` is its piece `Gap3` with the kernel written out. -/
theorem UnitRealizedSome_of (h9 : CriticalFK.S08.P5_9) (hS : CriticalFK.S02.CLE4SphereLaw) (h6 : CriticalFK.S10.P6_1) (hJ : CriticalFK.S44.R_jumpNodes)
    (h1 : CriticalFK.S44.P5_3) (h3 : CriticalFK.S44.Q13_fresh) (h4 : CriticalFK.S44.Q17_return) (h5 : CriticalFK.S44.Q17_clock)
    (g1 : CriticalFK.P1854.Gap1) (g2 : CriticalFK.P1854.Gap2) (g4 : CriticalFK.P1854.Gap4) (g5 : CriticalFK.P1854.Gap5) (g7 : CriticalFK.P1854.Gap7)
    (s : CriticalFK.P1979.SidesRecord) : CriticalFK.P1979.UnitRealizedSome := by
  obtain ⟨Ω, Z, i1, i2, i3, i4, T, Φ, ζ, w⟩ := g2 g1
  obtain ⟨κ, J, hκ, Y, j1, j2, μ, q, E, S, r⟩ := s Ω Z T Φ ζ w
  have := hκ.markov
  have hL := P189.length_core h9.1 P192.intrinsic_version_closed
  have hΛ := r.isScene
  have hN := g4 g1 _ hΛ
  have hA := g5 _ hΛ hN
  have hC := P1945.Gap6_of h1 h3 h4 h5 hJ hS h6 g1 _ hΛ hN hA
  have ht := P460.Q13_trunk_of
  have hl := P460.Q13_loops_of P201.U6_1a_new
  have h2 : S44.TourUnique := P462.TourUnique_of ht hl (P461.Q13_slow_of ht hl (P460.Q13_meet_of P201.U6_1a_new))
  have K := P1940.known_of h1 h2 h3 h4 h5
  obtain ⟨M, D, m, R⟩ := P1945.callers_meas hS h6 hΛ
  have H : P1945.Setting (μ.map S) M D m := ⟨hΛ, K, R, P1945.good_ae hS h6 hΛ K hA⟩
  have hs := seen_law w r
  have ru := reading_law w r hL
  have e : (seenLaw Φ μ q).map (fun y => unit (S y)) = ((seenLaw Φ μ q).map S).map unit := (Measure.map_map unit_meas r.scene).symm
  have c1 := charts_unit H hs hN hC hJ
  have c2 := nodes_unit hΛ hs hN
  have c3 := callers_unit hΛ hs hN hA
  rw [← e] at c1 c2 c3
  have hside := side_ok w r
  have side : ∀ᵐ y ∂seenLaw Φ μ q, ∀ b, P1947.SideOK Φ ((unitPair Φ (q y,E y)).1.2.2 b) (ζ ((unitPair Φ (q y,E y)).1.2.2 b)) :=
    (seen_ac w r).ae_le hside
  exact ⟨Ω, Z, i1, i2, i3, i4, T, Φ, w.fan, w.start, κ, J, w.tree, hκ,
    exploration_of w.fan (P1908.unit_core w.fan w.start) w.seed ru c1 c2 c3 g7 (shows_unit ru side)⟩

end CriticalFK.P1979
#print axioms CriticalFK.P1979.UnitRealizedSome_of
