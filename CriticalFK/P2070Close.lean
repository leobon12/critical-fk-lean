import CriticalFK.P2070Fine
import CriticalFK.P2070Wire
import CriticalFK.P2070Rows
import CriticalFK.P1821
import CriticalFK.P1291Limit
import CriticalFK.P2067Plan

/-! P2070: assembly. From the finite pieces on two codes (`Pieces`) to `P1995.Gap5` (`gap5_of_pieces`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P2070
open I01 P866
open P1995 (SameForm TwinWalk Settled mixed)

/-- The position 0 of a source passes over. -/
def ZeroStep : Prop := ∀ c c', Kin c c' → Zero2 c c'
/-- One ledger for both codes. -/
def LedgerStep : Prop := ∀ c c', Kin c c' → Ledger2 c c'
def SourceStep : Prop := ∀ c c', Kin c c' → Lifts c → Lifts c' → Lifts2 c c' → Ledger2 c c' → SourceTwin c c'
def RimStep : Prop := ∀ c c', Kin c c' → Lifts c → Lifts c' → Lifts2 c c' → Ledger2 c c' → StepTwin c c'
def ConsumerStep : Prop := ∀ c c', Kin c c' → Lifts c → Lifts c' → Lifts2 c c' → Ledger2 c c' → ConsumerTwin c c'

/-- The finite pieces. -/
structure Pieces : Prop where
  root : RootStep
  child : ChildStep
  zero : ZeroStep
  ledger : LedgerStep
  source : SourceStep
  rim : RimStep
  consumer : ConsumerStep

variable {c c' : FiniteChartCode}

/-- What the assembly uses of the code of y; it is a property of the code. -/
structure Usable (c : FiniteChartCode) : Prop where
  fine : P1629.Normal c → Fine c
  free : P867.Rows c → c.Independent

theorem real_of {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {bound : ℕ} {z : Ω × MosaicMarks} (h : z ∈ stableChartEvent p c bound) : ∀ᶠ j in atTop, c.Realized (p.finite j z.1) (p.scale j) z.2 :=
  h.mono fun _ h => h.2

/-- **The codes at almost every point are usable.** -/
theorem usable_ae (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (hE : CriticalFK.I01.PrimaryExtractionExists) (hM : CriticalFK.I01.MosaicLimitsExist)
    {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} (hy : IsSurface κ y) :
    ∀ᵐ z ∂y.primary.law.prod mosaicMarkLaw, ∀ c bound, z ∈ stableChartEvent y.primary c bound → Usable c := by
  obtain ⟨hp, hm⟩ := P1821.parts hy
  have X : P964.Ext y.primary := by
    rcases hp with hp | ⟨n, hp⟩
    · exact P964.ext_raw hT hF ⟨hp, hm⟩
    · exact P964.ext_exact hT hF hp
  have pr := X.prob
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have h1 : ∀ᵐ z ∂y.primary.law.prod mosaicMarkLaw, ∀ c bound, z ∈ stableChartEvent y.primary c bound → P1629.Normal c → Fine c := by
    refine ae_all_iff.2 fun c => ae_all_iff.2 fun bound => ?_
    by_cases hc : P1629.Normal c ∧ ¬ Fine c
    swap
    · exact .of_forall fun z _ h => by_contra fun h' => hc ⟨h, h'⟩
    have n0 : (y.primary.law.prod mosaicMarkLaw) (stableChartEvent y.primary c bound) = 0 := by
      rw [Measure.measure_prod_null (P1291.stable_measurable _ X.finite c bound)]
      filter_upwards [fine_ae hT hF hp hm] with ω a
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [a] with m b hz
      exact hc.2 (b c (real_of hz) hc.1).1.1
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 n0] with z hz h
    exact absurd h hz
  filter_upwards [h1, independent_ae hT hF hE hM hp hm] with z a b c bound hz
  exact ⟨a c bound hz, b c bound hz⟩

/-- **The two codes of a twin have the same local type.** -/
theorem type_of (H : Pieces) (F : Fine c) (h0 : P865.Occurs (reqs c) []) (U : Usable c') (hs : c.Separable) (hf : SameForm (reqs c) (reqs c')) (hc : CutOnce (reqs c')) (hg : c'.groups = c.groups)
    (hp : c'.ports = c.ports) (hR : c'.rows = c.rows) (hb : c'.transports.map List.length = c.transports.map List.length) {x P m x' P' m'} (G : FineAt c x P m) (hx' : c'.Realized x' P' m')
    (hw : TwinWalk c x P m c' x' P' m') : P1629.Normal c' ∧ c'.Separable ∧ ∀ (b : Fin c.blocks) (b' : Fin c'.blocks), b'.val = b.val → P1856.SameLocal ⟨c, b⟩ ⟨c', b'⟩ := by
  have F' : Fine c' := U.fine (normal_of hf G.real hx' hw F.normal h0 hc hp hb)
  have K : Kin c c' := ⟨F.normal, F'.normal, hf, hg, hp, hR, hb, F.steady, F'.steady, F.once, F'.once, ⟨_, _, _, G.real⟩, ⟨_, _, _, hx'⟩,
    fun _ _ _ _ _ _ h h' => walk_all hf F.steady F'.steady G.real hx' hw h h'⟩
  have hi := U.free F'.rows
  have W := walk2_of H.root H.child K F.cover F'.cover
  have W' := walk2_of H.root H.child K.symm F'.cover F.cover
  have L2 := lifts2_fine K F F' W W' (H.zero _ _ K) (H.zero _ _ K.symm) G hx'
  have led := H.ledger _ _ K
  have R := rows_twin K F.lifts F.directed F'.directed led (H.source _ _ K F.lifts F'.lifts L2 led) (H.rim _ _ K F.lifts F'.lifts L2 led) (H.consumer _ _ K F.lifts F'.lifts L2 led)
  exact ⟨F'.normal, separable_of hf hR hg hs hi R, fun b b' e => local_of hf hR hg hs.1 hi R b b' e (wire K F.large F'.large b b' e)⟩

/-- **`P1995.Gap5` from the finite pieces.** -/
theorem gap5_of_pieces (hi : CriticalFK.I01.FieldInputMeasurable) (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (hE : CriticalFK.I01.PrimaryExtractionExists)
    (hM : CriticalFK.I01.MosaicLimitsExist) (H : Pieces) : CriticalFK.P1995.Gap5 := by
  refine gap5_of_types ?_
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr z a S ha U W hW K hK hKW e G hG hg ρ hρ hS m Γ hΓ hl hn
  obtain ⟨N', s2, m2, n2⟩ := exists_measurable_superset_of_null (ae_iff.1 (usable_ae hT hF hE hM hy.1))
  refine ⟨N', m2, n2, ?_⟩
  obtain ⟨hp, hm⟩ := P1821.parts hx.1
  have fx := hΓ.fst_ae (P2067.sample_ae hi hx.1 (fine_ae hT hF hp hm))
  unfold P1995.AtExact
  filter_upwards [fx] with r h1
  filter_upwards [h1] with u h2 hu _ h' l' w₀ hE hcut w hw c' hS
  have g := (hg _ hu).1
  obtain ⟨bound, hb⟩ := g.2.1
  obtain ⟨bound', hb'⟩ := hS.stable
  obtain ⟨⟨F1, h0⟩, h3⟩ := h2 e.1 (real_of hb) hn
  have U1 : Usable c' := by
    by_contra h
    exact hw (s2 fun h4 => h (h4 c' bound' hb'))
  obtain ⟨j, j1, j2, j3⟩ := (h3.and ((real_of hb').and hS.walk)).exists
  have hq := hS.requests
  subst hq
  obtain ⟨t0, t1, t2⟩ := type_of H F1 h0 U1 g.1 hE.form hcut hS.groups hS.ports hS.rows hS.branches j1 j2 j3
  exact ⟨t0, t1, fun b' e' => t2 e.2 b' e'⟩

end CriticalFK.P2070
