import CriticalFK.P1821Meas
import CriticalFK.P1159Main
import CriticalFK.P1621Plan

/-! P1821: **`P1621.Gap3`**. Whether a chart is stable is read from tree and marks by one Borel function for two given surfaces. For almost
every sample a chart `c` is stable if and only if some maps with the scales of one of the two surfaces and with the limit tree of the sample
have the stable chart `c`. This set of trees and marks is a projection of a Borel set. No coupling is used, and the kinds of the
surfaces may differ. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1821
open I01 P965 P1645 P1644

variable {Ω : Type} [MeasurableSpace Ω]

theorem ext_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {p : PrimaryData Ω} (hp : Extraction p) (hm : HasMosaicLimits p) :
    P964.Ext p := by
  rcases hp with hp | ⟨n, hp⟩
  exacts [P964.ext_raw h1 h3 ⟨hp, hm⟩, P964.ext_exact h1 h3 hp]

/-- Almost every sample and choice of marks has the properties `Core`. -/
theorem core_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {p : PrimaryData Ω} (hp : Extraction p) (hm : HasMosaicLimits p) (h : ℕ) :
    ∀ᵐ z ∂p.law.prod mosaicMarkLaw, Core p z.1 h z.2 := by
  have X := ext_of h1 h3 hp hm
  have pp := X.prob
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have cS : Countable F14.Side := Function.Injective.countable (f := fun s : F14.Side => decide (s = .left)) fun a b => by cases a <;> cases b <;> simp
  have F : ∀ {R : Ω → Prop}, (∀ᵐ ω ∂p.law, R ω) → ∀ᵐ z ∂p.law.prod mosaicMarkLaw, R z.1 := fun h => Measure.quasiMeasurePreserving_fst.ae h
  have g2 := P1675.Gap2_of
  have he : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, ∀ (s : Bool) (b : List ℕ) (c : P1680.Lv) (C : List (ℕ × P1680.Lv)), (∀ q ∈ C, q.1 < b.length) →
      P1680.Elim h z.2 (pathAt (p.limit z.1) (S48.sideAddress s b)) ((p.limit z.1).sources (Encodable.encode (S48.sideAddress s b)))
        ((p.limit z.1).perimeter (S48.sideAddress s b)) (P1680.val h z.2 (P1680.pathOf (p.limit z.1) s b) (P1680.srcOf (p.limit z.1) s b) C) c :=
    ae_all_iff.2 fun s => ae_all_iff.2 fun b => ae_all_iff.2 fun c => ae_all_iff.2 fun C => by
      by_cases hc : ∀ q ∈ C, q.1 < b.length
      · exact (P1680.elim_ae (P1677.Gap4_of P1676.Gap3_of g2) (P1679.Gap6_of h1 h3 P1678.Gap5_of) g2 hp hm h s b c C hc).mono fun z hz _ => hz
      · exact .of_forall fun z hz => absurd hz hc
  filter_upwards [set3_ae h1 h3 hp hm, F (X.mesh.mono fun ω h => h.2.2.2.2), F (P964.keyed_ae h1 h3 X), F (P1649.far_ae h1 h3 X), he,
    P1681.generic_ae p X.finite h] with z a1 a2 a3 a4 a5 a6 using ⟨a1, a2, a3, a4, a5, a6⟩

/-- The maps of a good sample fulfil the conditions `Weak` with its tree. -/
theorem weak_own {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {h : ℕ} (C : Core p ω h m) : Weak p.scale (fun j => p.finite j ω) (p.limit ω).tree where
  node := C.set.ready.conv.node
  weight := C.set.ready.conv.weight
  seeds := C.set.ready.seeds
  ring := C.set.ready.base.ring
  cen ε hε := (C.slice ε hε).1
  sli a ε hε := (C.slice ε hε).2 a
  stale a h0 := by
    have h0' : (P964.limT (p.limit ω) a).1 = 0 := h0
    filter_upwards [P964.fresh_fin C.set.ready.conv (C.keyed a), C.set.ready.conv.caller a] with j h2 ⟨c, hc, _⟩
    rw [hc] at h2
    simp only [Option.map_some, h0', ne_eq, not_true_eq_false, decide_false, Option.some.injEq] at h2
    simp [srcC, finitePrimary, hc, P661.nodePart, callerNode, h2]
  place j := ⟨p.placement ω j⟩

/-- **The set `Reach` decides the chart**, with the scales of any other surface. -/
theorem event_of_reach {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {c : FiniteChartCode} (C : Core p ω c.key.requests m)
    (ht : P1159.TreeGood (p.limit ω).tree) {Q : ℕ → ℝ} (hQ : Tendsto Q atTop atTop) (h : ((p.limit ω).tree, m) ∈ Reach Q c) :
    (ω, m) ∈ ⋃ bound, stableChartEvent p c bound := by
  obtain ⟨y, W, b, hb, hy⟩ := h
  exact mem_iUnion.2 ⟨b, (weak_event C ht hQ W hy).mono fun j hj => ⟨hb, hj⟩⟩

theorem reach_of_event {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {c : FiniteChartCode} (C : Core p ω c.key.requests m)
    (h : (ω, m) ∈ ⋃ bound, stableChartEvent p c bound) : ((p.limit ω).tree, m) ∈ Reach p.scale c := by
  obtain ⟨b, hb⟩ := mem_iUnion.1 h
  obtain ⟨j, hj⟩ := Eventually.exists hb
  exact ⟨_, weak_own C, b, hj.1, Eventually.mono hb fun j hj => hj.2⟩

theorem parts {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) : Extraction x.primary ∧ HasMosaicLimits x.primary := by
  cases κ with
  | free => exact ⟨.inl hx.1.1.1, hx.1.1.2⟩
  | unit n => exact ⟨.inr ⟨n, hx.1⟩, hx.2.1⟩

/-- **One Borel function decides the chart for two surfaces of any kinds.** -/
theorem events_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (c : FiniteChartCode) :
    P1621.ReadBy (fun _ _ => True) (P1621.eventReading c) := by
  intro κ κ' Ω Ω' _ _ x y T T' F F' L N hx hy _
  obtain ⟨ex, mx⟩ := parts hx.1
  obtain ⟨ey, my⟩ := parts hy.1
  have X := ext_of h1 h3 ex mx
  have Y := ext_of h1 h3 ey my
  have px := X.prob
  have py := Y.prob
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  let V : Ω × MosaicMarks → S12.PrimaryInput × MosaicMarks := fun s => ((x.primary.limit s.1).tree, s.2)
  let W : Ω' × MosaicMarks → S12.PrimaryInput × MosaicMarks := fun s => ((y.primary.limit s.1).tree, s.2)
  have mV : Measurable V := (X.tree.comp measurable_fst).prodMk measurable_snd
  have mW : Measurable W := (Y.tree.comp measurable_fst).prodMk measurable_snd
  let μ := (x.primary.law.prod mosaicMarkLaw).map V + (y.primary.law.prod mosaicMarkLaw).map W
  have hS : NullMeasurableSet (Reach x.primary.scale c ∪ Reach y.primary.scale c) μ := (reach_null X.pos c μ).union (reach_null Y.pos c μ)
  obtain ⟨S, -, mS, eS⟩ := hS.exists_measurable_superset_ae_eq
  have hμ : ∀ᵐ v ∂μ, v ∈ S ↔ v ∈ Reach x.primary.scale c ∪ Reach y.primary.scale c := eS.mono fun v hv => iff_of_eq hv
  obtain ⟨hv, hw⟩ := ae_add_measure_iff.1 hμ
  have tree := fun {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x) =>
    P1159.good_ae (P1159.FreeTree_of h1 h3) (P1159.UnitTree_of h1 h3) hx
  refine ⟨fun v => (v.1.2, v.2) ∈ S, measurableSet_setOfPred.1 ((measurable_fst.snd.prodMk measurable_snd) mS), ?_, ?_⟩
  · change ∀ᵐ s ∂x.primary.law.prod mosaicMarkLaw, (s ∈ (⋃ bound, stableChartEvent x.primary c bound) ↔ V s ∈ S)
    filter_upwards [ae_of_ae_map mV.aemeasurable hv, core_ae h1 h3 ex mx c.key.requests, Measure.quasiMeasurePreserving_fst.ae (tree hx.1)] with s a1 a2 a3
    rw [a1]
    exact ⟨fun h => .inl (reach_of_event a2 h), fun h => h.elim (event_of_reach a2 a3 X.scale) (event_of_reach a2 a3 Y.scale)⟩
  · change ∀ᵐ s ∂y.primary.law.prod mosaicMarkLaw, (s ∈ (⋃ bound, stableChartEvent y.primary c bound) ↔ W s ∈ S)
    filter_upwards [ae_of_ae_map mW.aemeasurable hw, core_ae h1 h3 ey my c.key.requests, Measure.quasiMeasurePreserving_fst.ae (tree hy.1)] with s a1 a2 a3
    rw [a1]
    exact ⟨fun h => .inr (reach_of_event a2 h), fun h => h.elim (event_of_reach a2 a3 X.scale) (event_of_reach a2 a3 Y.scale)⟩

/-- **`P1621.Gap3`.** -/
theorem Gap3_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P1621.Gap3 :=
  fun c _ κ κ' Ω Ω' _ _ x y T T' F F' L N hx hy _ => events_of h1 h3 c κ κ' Ω Ω' x y T T' F F' L N hx hy trivial

end CriticalFK.P1821
#print axioms CriticalFK.P1821.Gap3_of
