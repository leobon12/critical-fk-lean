import CriticalFK.P2008Roots
import CriticalFK.P2006Final
import CriticalFK.P1553Plan

/-! P2008, part 5: **typical explorations and classes of copies.** `typical_ae`: almost every exploration of a surface of every kind has all that `P2008Rims` and `P2008Roots` ask of one exploration.
`Gap4_named`: `P1553.Gap4`, the first goal of this task. `Gap3_named`: `P1553.Gap3` (P2007), from the pair lemma for the rims. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2008
open CriticalFK.I01
open P1552 P1553
open K13 (Data IsExploration)
open P2043 (Plain)

/-- The named earlier statements which are used. -/
structure Named : Prop where
  base : P2043.Named
  line : S10.P5_7_line

/-- One exploration without its visits. -/
structure Typical (w : Full) : Prop where
  plain : Plain w
  raw : ∀ n, K13.Met w.2.1 n → Raw (w.1.1,w.2) n

/-- **Almost every exploration.** -/
theorem typical_ae (H : Named) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x) {q : Kernel K13.Input Data}
    (hq : IsExploration q (inputLaw x)) : ∀ᵐ r ∂K13.jointInput x q, Typical r := by
  have := K13.surface_finite hx
  have ox := K13.surface_onSphere hx
  have hc := H.base.base.cuts.cut
  have hC := H.base.base.sphere
  have hW := H.base.base.walls
  have h1 := P2005.fan_callers ⟨hc,H.base.fork,H.line,H.base.branches,H.base.base.cuts.meas,H.base.base.cuts.law,hC,hW⟩ ox hq
  have h2 : ∀ᵐ r ∂(inputLaw x ⊗ₘ q), ∀ n, K13.Met r.2.1 n → P2037.Fan (P1862.marks r n) (P1862.height r n) (P1862.filling r n) := by
    filter_upwards [P1902.Gap3_of hC hW _ q inferInstance ox hq,
      P1862.transfer P472.limit4 (P2037.fan_ae hc.h53' hc.mixed hc.dense hc.clock H.base.fork) _ q inferInstance ox hq] with r a b n hn
    obtain ⟨k,hk⟩ := a.2 n hn
    exact b n hn k hk
  filter_upwards [P2043.plain_ae H.base hx hq, P1992.lower H.base.base.input hx hq (h1.and h2)] with r a b
  exact ⟨a,fun n hn => ⟨a.good1 n hn,b.1 n hn,b.2 n hn⟩⟩

theorem Typical.typ {w : Full} {V : Visits} (h : Typical w) (hT : Tour w V) : Typ w V := by
  have met : ∀ n, Visited V n → K13.Met w.2.1 n := by rintro n ⟨a,rfl⟩; exact P1991.tour_met hT.1 a
  exact ⟨h.plain.rimmed.sound.nest V hT.1 fun a => (hT.2 a).2.1,fun n hn => (h.raw n (met n hn)).spots,fun n hn _ _ _ _ huv hv ha => (h.raw n (met n hn)).agree huv hv ha⟩

/-- **Roots, classes of copies.** -/
theorem Gap4_named (H : Named) : P1553.Gap4 := by
  intro Ω _ x T F L hb q hq U _ κ hκ hK W P O hW hPW hPO hOU hOc
  obtain ⟨p1,p2,p3,-⟩ := H.base.base.input .free Ω x hb.1 .marks (by decide)
  have i2 : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff p3).2 p1
  have i3 := hq.markov
  have i4 := hκ.1
  have k1 := onCopies_typical (κ := κ) (U := U) (P2043.plain_ae H.base hb.1 hq)
  have k2 := P2042.onCopies_local (x := x) (q := q) (U := U) (κ := κ)
  intro i5 a
  filter_upwards [k1,k2,hK] with l l1 l2 l3
  filter_upwards [l1,l2,l3] with ω h1 h2 h3
  obtain ⟨m,c,hc⟩ := h3 P O hPO hOU hOc
  exact ⟨m,c,fun s t hst V V' hV hV' g g' f f' _ => roots_copies g g' f f' (h1 s) (h1 t) (hc s t hst) (P2042.real_of (h1 s).whole (h1 t).whole (h2 s t))
    (image_mono (subset_closure.trans hPO.2)) (image_mono (hPW.trans (subset_closure.trans hW.2)))⟩

/-- **Rims, classes of copies.** -/
theorem Gap3_named (H : Named) (g7 : P1552.Gap7) (e2 : P1553.Gap2) : P1553.Gap3 := by
  intro Ω _ x T F L hb q hq U hU κ hκ hK W P O hW hPW hPO hOU hOc
  obtain ⟨p1,p2,p3,-⟩ := H.base.base.input .free Ω x hb.1 .marks (by decide)
  have i2 : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff p3).2 p1
  have i3 := hq.markov
  have i4 := hκ.1
  have k1 := onCopies_typical (κ := κ) (U := U) (typical_ae H hb.1 hq)
  have k7 := g7 Ω _ x T F L hb q hq U hU κ hκ hK W P O hW hPW hPO hOU hOc
  have k2 := e2 Ω _ x T F L hb q hq U hU κ hκ hK W P O hW hPW hPO hOU hOc
  intro i5 a
  filter_upwards [k1,k7,k2] with l l1 l2 l3
  filter_upwards [l1,l2,l3] with ω h1 h2 h3
  obtain ⟨m,c,hc⟩ := h2.and h3
  exact ⟨m,c,fun s t hst V V' hV hV' g g' f f' J => rims_pair g g' f f' ((hc s t hst).2 V V' hV hV' g g' f f' trivial) J ((hc s t hst).1 V V' hV hV' g g' J)
    (image_mono (subset_closure.trans hPO.2)) (image_mono hPW) ((h1 s).typ hV).spots ((h1 t).typ hV')⟩

end CriticalFK.P2008
#print axioms CriticalFK.P2008.Gap4_named
#print axioms CriticalFK.P2008.Gap3_named
