import CriticalFK.P1889Blue
import CriticalFK.P1889Root
import CriticalFK.P1889Same
import CriticalFK.P1889Side
import CriticalFK.P1853Disk
import CriticalFK.P1853Main
import CriticalFK.P465Soft

/-! P1889, part 5: for one exploration the length measure on the central loop is a Borel function of state, loops, central loop with the
name of its blue side, and height (`spread_reading`). Lusin separation: `K13.borel_reading`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1889
open I01 P705 K13 P1832 P1869

theorem spread_eq (D : Data) : rootSpread D = pointLaw D.1.1 (rootCaller (withBase D.1.1) true) := rfl

theorem spread_prob (D : Data) : IsProbabilityMeasure (rootSpread D) := by rw [spread_eq]; exact point_prob _ _

/-- Laws on the sphere, with the sigma-algebra of the values on Borel sets (`ST1.AreaMeasure` carries the Borel sets of the weak topology). -/
def Law : Type := {μ : Measure ST1.Sphere // IsProbabilityMeasure μ}
instance : MeasurableSpace Law := Subtype.instMeasurableSpace
theorem law_standard : StandardBorelSpace Law :=
  InteractingSLE.Exist.Param12.ProbabilityMeasure.standardBorelSpace (X := ST1.Sphere)

/-- The length measure as a point of the space of laws on the sphere. -/
def spread (D : Data) : Law := ⟨rootSpread D, spread_prob D⟩

theorem spread_ae {Λ : Measure Input} [IsFiniteMeasure Λ] {q : Kernel Input Data} (hq : IsExploration q Λ) :
    AEMeasurable (fun r : Tour => spread r.2) (Λ ⊗ₘ q) := by
  have := hq.markov
  have h1 : Measurable fun x : Base × ℕ => pointLaw x.1 x.2 := measurable_from_prod_countable_left fun n => point_measurable n
  have h2 : Measurable fun x : Base × ℕ => (⟨pointLaw x.1 x.2, point_prob x.1 x.2⟩ : Law) := h1.subtype_mk
  have h3 := hq.root
  rw [← Measure.snd_compProd, Measure.snd, Measure.map_map measurable_fst.fst measurable_snd] at h3
  have h4 : AEMeasurable (fun r : Tour => rootCaller (withBase r.2.1.1) true) (Λ ⊗ₘ q) :=
    h3.comp_measurable (f := fun r : Tour => r.2.1.1) (by fun_prop)
  have h5 : Measurable fun r : Tour => r.2.1.1 := by fun_prop
  exact h2.comp_aemeasurable (h5.aemeasurable.prodMk h4)

/-- What is used of one draw. -/
structure GoodDraw (r : Tour) : Prop where
  charts : P1863.GoodCharts r
  shown : Realizes r.1 r.2
  painted : ∃ w : S10.WallSample, w.1 = r.2.1.1.1 ∧ P1827.Painted .marks r.1.2.1.1 w
  marked : GoodMarked r.1.2.1.1

/-- **Two draws with the same shadow.** -/
theorem same_spread {r r' : Tour} (h : GoodDraw r) (h' : GoodDraw r') (e : shadow r.1 = shadow r'.1) : rootSpread r.2 = rootSpread r'.2 := by
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  obtain ⟨e2, e4⟩ := Prod.mk.inj e2
  obtain ⟨e2, e3⟩ := Prod.mk.inj e2
  have dom {r : Tour} (h : GoodDraw r) : Met r.2.1 (rootCaller r.2.1 true) ∧ (caller r.2.1 (rootCaller r.2.1 true)).node.domain =
      win (pt ⁻¹' S08.sideDomain (loopOf r.1.2.1.1) (bit r.1.2.1.1)) := by
    obtain ⟨V, hV, -⟩ := h.shown.tour
    obtain ⟨w, hw, hP⟩ := h.painted
    refine ⟨(hV.roots true).1, ?_⟩
    rw [root_window hw hP h.marked h.shown.central (hV.roots true), blue_side (goodLoop_of h.marked)]
  obtain ⟨m, d⟩ := dom h
  obtain ⟨m', d'⟩ := dom h'
  refine spread_same h.charts h'.charts ?_ m m' ?_
  · unfold realField; rw [e1, e4]
  · rw [d, d', e2, e3]

theorem good_draw (H : P1761.WallInputs) (h9 : S08.P5_9) {Λ : Measure Input} [IsProbabilityMeasure Λ] (hs : OnSphere Λ)
    {q : Kernel Input Data} (hq : IsExploration q Λ) : ∀ᵐ r ∂(Λ ⊗ₘ q), GoodDraw r := by
  have := hq.markov
  have hΛ : SFinite Λ := inferInstance
  have ms : Measurable fun v : Input => v.2.1.1 := by fun_prop
  have h1 : ∀ᵐ v ∂Λ, GoodMarked v.2.1.1 := ae_of_ae_map ms.aemeasurable (hs.ae_le (P705.good_marked H.cle h9))
  have h2 : ∀ᵐ r ∂(Λ ⊗ₘ q), GoodMarked r.1.2.1.1 := by
    refine ae_of_ae_map (f := Prod.fst) (p := fun v : Input => GoodMarked v.2.1.1) measurable_fst.aemeasurable ?_
    rw [← Measure.fst, Measure.fst_compProd]; exact h1
  filter_upwards [P1853.charts_good hq, hq.shown, exploration_walls H h9 hΛ hs hq, h2] with r a b c d using ⟨a, b, c, d⟩

/-- **The length measure is read from the shadow.** -/
theorem spread_reading (H : P1761.WallInputs) (h9 : S08.P5_9) {Λ : Measure Input} [IsProbabilityMeasure Λ] (hs : OnSphere Λ)
    {q : Kernel Input Data} (hq : IsExploration q Λ) :
    ∃ F : MarkedTarget → Law, Measurable F ∧ ∀ᵐ r ∂(Λ ⊗ₘ q), spread r.2 = F (shadow r.1) := by
  have : StandardBorelSpace MarkedTarget := P1853.target_standard
  have : StandardBorelSpace Law := law_standard
  have : Nonempty Law := ⟨⟨Measure.dirac (Classical.arbitrary _), inferInstance⟩⟩
  obtain ⟨f, hf, hfe⟩ := spread_ae hq
  obtain ⟨S, a1, a2, a3⟩ := P465.exists_core ((good_draw H h9 hs hq).and hfe)
  have hg : MeasurableSet {c : Tour × MarkedTarget | c.1 ∈ S ∧ c.2 = shadow c.1.1} :=
    (measurable_fst a1).inter (measurableSet_eq_fun measurable_snd (shadow_measurable.comp measurable_fst.fst))
  obtain ⟨F, hF, hF'⟩ := borel_reading hg hf (by
    rintro r r' b ⟨h1, h2⟩ ⟨h3, h4⟩
    obtain ⟨g, k⟩ := a3 _ h1
    obtain ⟨g', k'⟩ := a3 _ h3
    exact k.symm.trans ((Subtype.ext (same_spread g g' (h2.symm.trans h4))).trans k'))
  refine ⟨F, hF, a2.mono fun r hr => ?_⟩
  exact (a3 _ hr).2.trans (hF' r (shadow r.1) ⟨hr, rfl⟩)

end CriticalFK.P1889
