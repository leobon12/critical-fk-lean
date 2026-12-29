import CriticalFK.P2148Fits
import CriticalFK.P2082
import CriticalFK.P2080
import CriticalFK.P1548Plan
import CriticalFK.P2135Cuts
import CriticalFK.P2036
import CriticalFK.P229Comparison

/-! P2148: **`P1548.Gap14`** (matching of parts). `fine_joint`: almost every input with its exploration has all properties which are used (`Fine`). `link_of`: two such inputs which are twins are linked. The rest is deterministic
(`twins_fit`, `P2148Fits.lean`). One countable set of maps serves all families of parts. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2148
open I01
open K13 (Data Visit IsExploration jointInput)
open P1548 (Full Twins)
open P2082 (Good)

theorem fine_joint (H : P1860.CutInputs) (hT : S02.T1_1) (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (h6 : S10.P6_1) (hs : S43.U6_1a_signs) (h1 : S48.TreeExists) (h3 : S48.FanTheorem)
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {y : RawSurfaceData Ω} (hy : IsSurface .free y) {q : Kernel I01.SurfaceInput Data} (hq : IsExploration q (inputLaw y)) :
    ∀ᵐ r ∂jointInput y q, ∃ V, Fine (tt r) V := by
  have := hq.markov
  have := K13.surface_finite hy
  have hi : FieldInputMeasurable := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of hC h6.1)
  have hl := P460.Q13_loops_of P201.U6_1a_new
  have hm := P460.Q13_meet_of P201.U6_1a_new
  have hsrc : ∀ᵐ r ∂(inputLaw y ⊗ₘ q), ∀ n g, K13.Met r.2.1 n → (K13.branchOf r.2.1 n g).exploration.geometry.trunk 0 = K13.source r.2.1 n := ae_all_iff.2 fun n => ae_all_iff.2 fun g => by
    obtain ⟨Y, -, hY⟩ := P1863.exists_version hq n g (p := fun c => (S07.cutReadout 2 c).exploration.geometry.trunk 0 = c.1.1.2) fun ρ _ hρ =>
      P475.ae_mixed hρ fun σ hσ => P472.Q16_source_of (P474.critMap_exists_of H.h53') P460.Q13_trunk_of hl hm H.dense H.clock σ hσ
    exact hY.mono fun r h m => (h m).2
  have h := (P1992.sound_ae hT hC h9 h6 hs h1 h3 H.h53' hl hm H.dense H.clock hy hq).and (hsrc.and (hq.shown.and (P1860.nice_ae H hq)))
  have hA : ∀ᵐ ω ∂y.primary.law, ω ∈ {ω | P2036.TreeFacts (surfaceInput y ω) ∧ P1996.Unique (surfaceInput y ω) ∧ P2067.TreeFine (surfaceInput y ω)} := by
    filter_upwards [P2036.facts_sample h1 h3 hy, P2080.Gap3_of h1 h3 hT h9 .free Ω y hy, P1860.fit_ae h1 h3 hy] with ω a b c using ⟨a, b, P2135.tree_fine c.1⟩
  filter_upwards [P2036.joint_of hi hy h, P1548.sample_of hC h6.1 hy hq hA] with r ⟨⟨a1, a2⟩, a3, a4, a5⟩ ⟨ω, ⟨b1, b2, b3⟩, e⟩
  rw [e] at b1 b2 b3
  obtain ⟨V, hV⟩ := P2067.toured a4 a5
  exact ⟨V, ⟨b1, hV, a1, a3, a2⟩, b2, b3⟩

/-- Twins are linked. -/
theorem link_of {U W : Window} (hUW : P598.Inside W U) {r r' : Full} {V V' : S12.Address → Visit} (h : Fine (tt r) V) (h' : Fine (tt r') V') (hT : Twins U W r r') : Link W (tt r) (tt r') V V' := by
  obtain ⟨⟨e1, e2, e3, e4⟩, e5⟩ := hT
  have hle : W ≤ U := fun z hz => hUW.2 (subset_closure hz)
  have hF : restrictField U r.2.1.1.2.1 = restrictField U r'.2.1.1.2.1 := by
    rw [h.good.tour.shown.real, h'.good.tour.shown.real]; exact congrArg Prod.fst e1
  exact ⟨h, h', (e3 r.1.1).1 (P598.passages_refl _ _ _), (e3 r'.1.1).2 (P598.passages_refl _ _ _), (e4 r.1.1).1 (P598.ends_refl _ _ _), (e4 r'.1.1).2 (P598.ends_refl _ _ _),
    (e2 r.1.1).1 (P598.rings_refl _ _ _), (e2 r'.1.1).2 (P598.rings_refl _ _ _), P229.restrict_field hle hF, e5⟩

/-- **The task**: parts in W have partners in every twin. All hypotheses are named statements. -/
theorem Gap14_of (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (hs : CriticalFK.S43.U6_1a_signs)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h53 : CriticalFK.S07.P5_3) (h53' : CriticalFK.S44.P5_3) (h57 : CriticalFK.S07.P5_7_repaired)
    (mixed : CriticalFK.S44.P5_3_mixed) (dense : CriticalFK.S44.Q13_dense) (clock : CriticalFK.S44.Q17_clock) : CriticalFK.P1548.Gap14 := by
  intro Ω _ _ y hy q hq U W hUW
  refine ⟨{r | ∃ V, Fine (tt r) V}, fine_joint ⟨h53, h53', h57, mixed, dense, clock⟩ hT hC h9 h6 hs h1 h3 hy hq, ?_⟩
  rintro r ⟨V, hV⟩ r' ⟨V', hV'⟩ hTw
  exact ⟨maps W r r' V V', maps_countable, maps_ne, fun π hF hin => twins_fit (link_of hUW hV hV' hTw) hF hin⟩

end CriticalFK.P2148
#print axioms CriticalFK.P2148.Gap14_of
#check (CriticalFK.P2148.Gap14_of : CriticalFK.S02.T1_1 → CriticalFK.S02.CLE4SphereLaw → CriticalFK.S08.P5_9 → CriticalFK.S10.P6_1 → CriticalFK.S43.U6_1a_signs → CriticalFK.S48.TreeExists →
  CriticalFK.S48.FanTheorem → CriticalFK.S07.P5_3 → CriticalFK.S44.P5_3 → CriticalFK.S07.P5_7_repaired → CriticalFK.S44.P5_3_mixed → CriticalFK.S44.Q13_dense → CriticalFK.S44.Q17_clock → CriticalFK.P1548.Gap14)
