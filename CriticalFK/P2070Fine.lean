import CriticalFK.P2070Induct
import CriticalFK.P2070Root
import CriticalFK.P2070Normal
import CriticalFK.P1540
import CriticalFK.P1539
import CriticalFK.P1801Final
import CriticalFK.P1802
import CriticalFK.P1804
import CriticalFK.P1805
import CriticalFK.P1793
import CriticalFK.P1803
import CriticalFK.P1800

/-! P2070: what holds for one code at almost every sample (`Fine`, `FineAt`, `fine_ae`), and **the lifts of two codes** (`lifts2_fine`) from the walk of the two codes and the position 0. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P2070
open I01 P866
open P1801 (Ports Comm Cover Plain mem_comm port_lt ports_mem)

/-- What is known of one normal code which holds at a typical point. -/
structure Fine (c : FiniteChartCode) : Prop where
  normal : P1629.Normal c
  steady : Steady c
  plain : Plain c
  once : ∀ x P m, c.Realized x P m → P1801.OnceAll c x P m
  lifts : Lifts c
  directed : Directed c
  large : P1800.Large c

/-- What is known of one good realization. -/
structure FineAt (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : Prop where
  real : c.Realized x P m
  rare : P1885.Rare c x P m
  loose : Loose c x P m
  honest : P1801.Honest c x P m
  direct : P1801.Direct c x P m

variable {c c' : FiniteChartCode}

theorem Fine.cover (F : Fine c) : Cover c := P1883.cover_of F.normal

theorem Fine.shadow (F : Fine c) : P1801.Shadow c :=
  P1801.shadow_of F.steady F.once (P1884.walk_of F.normal F.steady F.once F.cover) (P1883.zero_of F.normal F.steady)

theorem Fine.rows (F : Fine c) : P867.Rows c :=
  P1629.rows_at P1803.Gap7_of P1804.Gap8_of P1805.Gap9_of P1793.Gap10_of F.normal F.steady F.lifts F.directed

/-- **One code at a typical point.** -/
theorem fine_ae (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} (hp : IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p) (hm : HasMosaicLimits p) :
    ∀ᵐ ω ∂p.law, ∀ᵐ m ∂mosaicMarkLaw, ∀ c : FiniteChartCode, (∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) → P1629.Normal c →
      (Fine c ∧ P865.Occurs (reqs c) []) ∧ ∀ᶠ j in atTop, FineAt c (p.finite j ω) (p.scale j) m := by
  filter_upwards [P1800.Gap4_of hT hF Ω p hp hm, P1801.plain_ae hT hF Ω p hp hm, P1801.Gap5_of hT hF Ω p hp hm, P1802.Gap6_of hT hF Ω p hp hm, rare_ae hT hF Ω p hp hm, loose_ae hT hF Ω p hp hm,
    P1886.Gap4_of hT hF Ω p hp hm, P1801.direct_ae hT hF Ω p hp hm, P1800.typ_ae hT hF hp hm] with ω a1 a2 a3 a4 a5 a6 a7 a8 a9
  filter_upwards [a1, a2, a3, a4, a5, a6, a7, a8, a9] with m b1 b2 b3 b4 b5 b6 b7 b8 b9 c hc hN
  have T := b9 c.key.requests (hc.mono fun j h => h.1)
  have hS := b1 c hc hN
  obtain ⟨hP, -, hO⟩ := b2 c hc hN hS
  have hl := b3 c hc hN hS
  have F : Fine c := ⟨hN, hS, hP, hO, hl, b4 c hc hN hS hl, P1800.large_of T hc⟩
  refine ⟨⟨F, blue_occurs T hc⟩, ?_⟩
  filter_upwards [hc, b5 c hc hN hS, b6 c hc hN hS, b7 c hc hN hS, b8 c hc hN hS] with j h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3 hP, h4 F.shadow hP, h5⟩

theorem ringSpread (h1 : CriticalFK.S48.TreeExists) (h2 : CriticalFK.S48.FanTheorem) (hE : CriticalFK.I01.PrimaryExtractionExists) (hM : CriticalFK.I01.MosaicLimitsExist) : P1629.RingSpread :=
  P1629.ringSpread_of (P1540.spreadFree hE hM) (P1796.Gap13_of h1 h2 P1612.Gap1_of P1613.Gap2_of P1614.Gap3_of P1615.Gap4_of P1616.Gap5_of P1617.Gap6_of P1618.Gap7_of P1795.Gap12_of (P1540.spreadFree hE hM))

/-- **Independence of the coordinates at a typical point.** -/
theorem independent_ae (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (hE : CriticalFK.I01.PrimaryExtractionExists) (hM : CriticalFK.I01.MosaicLimitsExist)
    {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} (hp : IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p) (hm : HasMosaicLimits p) :
    ∀ᵐ z ∂p.law.prod mosaicMarkLaw, ∀ c bound, z ∈ stableChartEvent p c bound → P867.Rows c → c.Independent := by
  refine ae_all_iff.2 fun c => ae_all_iff.2 fun bound => ?_
  by_cases hc : P867.Rows c ∧ ¬ c.Independent
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (P1629.null_rows hT hF (P1539.macro_closed hT hF) (ringSpread hT hF hE hM) hp hm c hc.1 hc.2 bound)] with z hz h
    exact absurd h hz
  · exact .of_forall fun z _ h => by_contra fun h' => hc ⟨h, h'⟩

/-- **The lifts of two codes.** -/
theorem lifts2_fine (K : Kin c c') (F : Fine c) (F' : Fine c') (hW : Walk2 c c') (hW' : Walk2 c' c) (hZ : Zero2 c c') (hZ' : Zero2 c' c) {x P m x' P' m'} (G : FineAt c x P m) (hx' : c'.Realized x' P' m') :
    Lifts2 c c' := by
  have hSh := shadow2_of K hW hW' hZ hZ'
  have hx := G.real
  have fill := filled2_of K hx hx' (forced_all F'.normal F'.steady F'.once) G.rare
  have hon := honest2_of K hx hx' hSh F'.shadow F.plain F'.plain (hW.rims _ _ _ _ _ _ hx hx') (hW'.rims _ _ _ _ _ _ hx' hx) G.loose
  have full : ∀ s t, Ports s t → ∀ y' ∈ Comm c' s t x' P' m', ∃ y ∈ Comm c s t x P m, Near2 c x P m c' x' P' m' s y.1.2 y'.1.2 := by
    intro s t hp y' hy'
    obtain ⟨g1, g2, -⟩ := mem_comm.1 hy'
    obtain ⟨u, hu, hN⟩ := fill s (K_mem K.symm (ports_mem hp (port_lt g1) (port_lt g2)).1) hp.source _ g1
    obtain ⟨b, hb⟩ := eaten2_of K.symm hW' F'.cover s t hp _ _ _ _ _ _ hx' hx y' hy' u hu hN.symm
    exact ⟨(u, (u.1, b)), mem_comm.2 ⟨hu, hb, rfl⟩, hN⟩
  refine lifts2_of K F.lifts F'.lifts hx hx' fun q hq => ?_
  obtain ⟨h1, h2, h3⟩ := pair_of K hx hx' hSh F.plain F'.plain full G.honest hon G.direct hq
  exact ⟨h1, h2, h3⟩

end CriticalFK.P2070
