import CriticalFK.P335Code
import CriticalFK.P335CompactBorel
import LQGMetric.Prob.PolishContinuousMap
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! P335: the chart code is a Borel function of the ring (Lusin and Souslin). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P335
open CriticalFK.S15 CriticalFK.P30

instance rcodeMeasurable : MeasurableSpace RCode := borel RCode
instance rcodeBorel : BorelSpace RCode := ⟨rfl⟩

instance : CompactSpace ClosedRing := by
  refine isCompact_iff_compactSpace.1 (Metric.isCompact_of_isClosed_isBounded ?_ ?_)
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · exact (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset
      fun z hz => mem_closedBall_zero_iff.2 hz.2

instance : PolishSpace RCode := LQGMetric.polishSpace_continuousMap _ _
instance : PolishSpace ClosedCode := LQGMetric.polishSpace_continuousMap _ _

abbrev Trip := ℝ × ClosedCode × RCode

theorem isOpen_cylOpen : IsOpen cylOpen :=
  (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)).inter
    (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const)

theorem continuous_nm : Continuous fun y : ClosedRing => ‖y.val‖ := continuous_subtype_val.norm

theorem continuous_kap {K : Type*} [TopologicalSpace K] {f : K → Cyl} (hf : Continuous f) :
    Continuous fun q : Trip × K => q.1.2.1 (f q.2) :=
  continuous_eval.comp (continuous_fst.snd.fst.prodMk (hf.comp continuous_snd))

theorem continuous_rin {K : Type*} [TopologicalSpace K] {f : K → ClosedRing} (hf : Continuous f) :
    Continuous fun q : Trip × K => q.1.2.2 (f q.2) :=
  continuous_eval.comp (continuous_fst.snd.snd.prodMk (hf.comp continuous_snd))

theorem measurableSet_good : MeasurableSet {p : Trip | Good p.1 p.2.1 p.2.2} := by
  have m1 : MeasurableSet {p : Trip | 0 < p.1 ∧
      DifferentiableOn ℂ (cfun p.2.1 p.1) (ann (Real.exp (-p.1)))} :=
    (measurable_fst.prodMk measurable_snd.fst) measurableSet_cfun_holo
  have m2 : MeasurableSet {p : Trip |
      ∃ q ∈ {q : Cyl × Cyl | (q.1 ∈ cylOpen ∧ q.2 ∈ cylOpen) ∧ q.1 ≠ q.2},
        p.2.1 q.1 = p.2.1 q.2} := by
    refine measurableSet_exists_sigma (f := fun x : Trip × (Cyl × Cyl) => x.1.2.1 x.2.1)
      (g := fun x => x.1.2.1 x.2.2) ?_ (continuous_kap continuous_fst) (continuous_kap continuous_snd)
    have ho : IsOpen {q : Cyl × Cyl | (q.1 ∈ cylOpen ∧ q.2 ∈ cylOpen) ∧ q.1 ≠ q.2} :=
      ((isOpen_cylOpen.preimage continuous_fst).inter
        (isOpen_cylOpen.preimage continuous_snd)).inter (isOpen_ne_fun continuous_fst continuous_snd)
    simpa only [inter_univ] using isSigmaCompact_open_inter_closed ho isClosed_univ
  have m3 : IsClosed {p : Trip | ∀ x, ∃ y ∈ (univ : Set ClosedRing), p.2.1 x = p.2.2 y} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_exists_compact isCompact_univ
      (f := fun q : Trip × ClosedRing => q.1.2.1 x) (g := fun q => q.1.2.2 q.2)
      (continuous_kap continuous_const) (continuous_rin continuous_id)
  have m4 : IsClosed {p : Trip | ∀ y : ClosedRing, 1 < ‖y.val‖ ∧ ‖y.val‖ < 2 →
      ∃ x ∈ (univ : Set Cyl), p.2.2 y = p.2.1 x} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_exists_compact isCompact_univ
      (f := fun q : Trip × Cyl => q.1.2.2 y) (g := fun q => q.1.2.1 q.2)
      (continuous_rin continuous_const) (continuous_kap continuous_id)
  have mb : ∀ i r : ℝ, IsClosed {p : Trip | ∀ x : Cyl, (x.1 : ℝ) = i →
      ∃ y ∈ {y : ClosedRing | ‖y.val‖ = r}, p.2.1 x = p.2.2 y} := fun i r => by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_exists_compact
      (isClosed_eq continuous_nm continuous_const).isCompact
      (f := fun q : Trip × ClosedRing => q.1.2.1 x) (g := fun q => q.1.2.2 q.2)
      (continuous_kap continuous_const) (continuous_rin continuous_id)
  have m7 : MeasurableSet {p : Trip |
      ∃ q ∈ {q : Cyl × ClosedRing | q.1 ∈ cylOpen ∧ (‖q.2.val‖ = 1 ∨ ‖q.2.val‖ = 2)},
        p.2.1 q.1 = p.2.2 q.2} := by
    refine measurableSet_exists_sigma (f := fun x : Trip × (Cyl × ClosedRing) => x.1.2.1 x.2.1)
      (g := fun x => x.1.2.2 x.2.2) ?_ (continuous_kap continuous_fst) (continuous_rin continuous_snd)
    exact isSigmaCompact_open_inter_closed (isOpen_cylOpen.preimage continuous_fst)
      ((isClosed_eq (continuous_nm.comp continuous_snd) continuous_const).union
        (isClosed_eq (continuous_nm.comp continuous_snd) continuous_const))
  have m8 : IsClosed {p : Trip | ∃ t ∈ (univ : Set Time), p.2.1 (t, 1) = p.2.2 ringMid} :=
    isClosed_exists_compact isCompact_univ
      (f := fun q : Trip × Time => q.1.2.1 (q.2, 1)) (g := fun q => q.1.2.2 ringMid)
      (continuous_kap (continuous_id.prodMk continuous_const)) (continuous_rin continuous_const)
  have hm := m1.inter (m2.compl.inter (m3.measurableSet.inter (m4.measurableSet.inter
    ((mb 1 1).measurableSet.inter ((mb 0 2).measurableSet.inter
      (m7.compl.inter m8.measurableSet))))))
  convert hm using 1
  ext p
  constructor
  · intro G
    exact ⟨⟨G.pos, G.diff⟩, G.inj, G.into, G.onto, G.inner, G.outer, G.miss, G.norm⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

theorem measurableSet_injective : MeasurableSet {a : RCode | Function.Injective a} := by
  have m : MeasurableSet {a : RCode |
      ∃ q ∈ {q : ClosedRing × ClosedRing | q.1 ≠ q.2}, a q.1 = a q.2} := by
    refine measurableSet_exists_sigma (f := fun x : RCode × (ClosedRing × ClosedRing) => x.1 x.2.1)
      (g := fun x => x.1 x.2.2) ?_ (continuous_eval.comp (continuous_fst.prodMk continuous_snd.fst))
      (continuous_eval.comp (continuous_fst.prodMk continuous_snd.snd))
    simpa only [inter_univ] using isSigmaCompact_open_inter_closed
      (isOpen_ne_fun continuous_fst continuous_snd) isClosed_univ
  convert m.compl using 1
  ext a
  constructor
  · rintro ha ⟨q, hq, e⟩; exact hq (ha e)
  · intro h x y e
    by_contra hn
    exact h ⟨(x, y), hn, e⟩

theorem exists_measurable_code {Ω : Type*} [MeasurableSpace Ω] (a : Ω → JordanRing ℂ)
    (ha : Measurable a) (hJ : ∀ ω, (a ω).Jordan) :
    ∃ (L : Ω → ℝ) (κ : Ω → ClosedCode), Measurable κ ∧ ∀ ω, Good (L ω) (κ ω) (a ω).map := by
  let S : Set Trip := {p | Good p.1 p.2.1 p.2.2} ∩ {p | Function.Injective p.2.2}
  have hS : MeasurableSet S :=
    measurableSet_good.inter (measurable_snd.snd measurableSet_injective)
  have : StandardBorelSpace S := hS.standardBorel
  let f : S → RCode := fun p => p.1.2.2
  have hf : Measurable f := measurable_subtype_coe.snd.snd
  have hfi : Function.Injective f := by
    rintro ⟨⟨L, κ, b⟩, hG, hb⟩ ⟨⟨M, ι, b'⟩, hG', hb'⟩ e
    have e : b = b' := e
    subst e
    obtain ⟨e1, e2⟩ := Good.unique (a := ⟨b⟩) hG hG' hb
    dsimp only at e1 e2
    subst e1 e2
    rfl
  have hE : MeasurableEmbedding f := hf.measurableEmbedding hfi
  choose L κ hG using fun ω => exists_good (hJ ω)
  let g : Ω → S := fun ω => ⟨(L ω, κ ω, (a ω).map), hG ω, hJ ω⟩
  have ham : Measurable fun ω => (a ω).map := (comap_measurable JordanRing.map).comp ha
  have hg : Measurable g := hE.measurable_comp_iff.1 ham
  exact ⟨L, κ, (measurable_subtype_coe.comp hg).snd.fst, hG⟩

end CriticalFK.P335
