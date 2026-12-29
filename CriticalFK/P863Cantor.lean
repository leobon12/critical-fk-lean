import LQGMetric.Prob.PolishContinuousMap
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.MetricSpace.Perfect

/-! P863: uncountability of the closed sections of a Borel set is an analytic condition.
An uncountable closed set contains an injective continuous image of the Cantor space. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Set Filter Topology MeasureTheory TopologicalSpace

namespace CriticalFK.P863

abbrev Cantor := ℕ → Bool

local instance : MeasurableSpace C(Cantor, ℝ) := borel _
local instance : BorelSpace C(Cantor, ℝ) := ⟨rfl⟩

theorem measurableSet_injective : MeasurableSet {f : C(Cantor, ℝ) | Function.Injective f} := by
  let E (n : ℕ) : Set (C(Cantor, ℝ) × (Cantor × Cantor)) :=
    {p | p.2.1 n ≠ p.2.2 n ∧ p.1 p.2.1 = p.1 p.2.2}
  have hE (n : ℕ) : IsClosed (E n) := by
    refine IsClosed.inter ?_ (isClosed_eq
      (continuous_eval.comp (continuous_fst.prodMk continuous_snd.fst))
      (continuous_eval.comp (continuous_fst.prodMk continuous_snd.snd)))
    have hc : Continuous fun p : C(Cantor, ℝ) × (Cantor × Cantor) => (p.2.1 n, p.2.2 n) :=
      ((continuous_apply n).comp continuous_snd.fst).prodMk
        ((continuous_apply n).comp continuous_snd.snd)
    exact (isClosed_discrete {q : Bool × Bool | q.1 ≠ q.2}).preimage hc
  have he : {f : C(Cantor, ℝ) | ¬ Function.Injective f} = ⋃ n : ℕ, Prod.fst '' E n := by
    ext f
    constructor
    · intro hf
      obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.1 hf
      obtain ⟨n, hn⟩ := Function.ne_iff.1 hne
      exact mem_iUnion.2 ⟨n, (f, x, y), ⟨hn, hxy⟩, rfl⟩
    · intro hf hi
      obtain ⟨n, p, hp, rfl⟩ := mem_iUnion.1 hf
      exact hp.1 (by rw [hi hp.2])
  have hm : MeasurableSet {f : C(Cantor, ℝ) | ¬ Function.Injective f} := by
    rw [he]
    exact MeasurableSet.iUnion fun n =>
      (isClosedMap_fst_of_compactSpace _ (hE n)).measurableSet
  simpa only [compl_ofPred, not_not] using hm.compl

/-- **Uncountable closed sections are an analytic condition**, also after a Borel map. -/
theorem analytic_uncountable {X Y : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {T : Set (X × ℝ)} (hT : MeasurableSet T) (hc : ∀ x, IsClosed {t | (x, t) ∈ T})
    {I : Set X} (hI : MeasurableSet I) {f : X → Y} (hf : Measurable f) :
    AnalyticSet (f '' (I ∩ {x | ¬ {t | (x, t) ∈ T}.Countable})) := by
  have : PolishSpace C(Cantor, ℝ) := LQGMetric.polishSpace_continuousMap _ _
  let B : Set (X × C(Cantor, ℝ)) := {p | p.1 ∈ I ∧ Function.Injective p.2 ∧
    ∀ n, (p.1, p.2 (denseSeq Cantor n)) ∈ T}
  have hB : MeasurableSet B := by
    refine (measurable_fst hI).inter ((measurable_snd measurableSet_injective).inter ?_)
    have ha : {p : X × C(Cantor, ℝ) | ∀ n, (p.1, p.2 (denseSeq Cantor n)) ∈ T} =
        ⋂ n, {p : X × C(Cantor, ℝ) | (p.1, p.2 (denseSeq Cantor n)) ∈ T} := by
      ext p
      simp only [mem_ofPred_eq, mem_iInter]
    refine (congrArg MeasurableSet ha).mpr (MeasurableSet.iInter fun n => ?_)
    have he : Measurable fun g : C(Cantor, ℝ) => g (denseSeq Cantor n) :=
      (continuous_eval_const _).measurable
    exact (measurable_fst.prodMk (he.comp measurable_snd)) hT
  convert hB.analyticSet_image (hf.comp measurable_fst) using 1
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hu⟩, rfl⟩
    obtain ⟨g, hr, hg, hi⟩ := (hc x).exists_nat_bool_injection_of_not_countable hu
    exact ⟨(x, ⟨g, hg⟩), ⟨hx, hi, fun n => hr (mem_range_self _)⟩, rfl⟩
  · rintro ⟨⟨x, g⟩, ⟨hx, hi, hr⟩, rfl⟩
    refine ⟨x, ⟨hx, fun hu => ?_⟩, rfl⟩
    have hsub : ∀ z, (x, g z) ∈ T := by
      have hcl : IsClosed (g ⁻¹' {t | (x, t) ∈ T}) := (hc x).preimage g.continuous
      intro z
      exact hcl.closure_subset_iff.2 (range_subset_iff.2 hr) ((denseRange_denseSeq Cantor) z)
    have h1 : (univ : Set Cantor).Countable :=
      MapsTo.countable_of_injOn (f := fun z => g z) (t := {t | (x, t) ∈ T})
        (fun z _ => hsub z) hi.injOn hu
    have h2 : Countable Cantor := countable_univ_iff.1 h1
    obtain ⟨φ, hφ⟩ := h2
    exact Function.cantor_injective (fun s : Set ℕ => φ fun n => decide (n ∈ s)) fun s t hst => by
      ext n
      have := congrFun (hφ hst) n
      simpa only [decide_eq_decide] using this

end CriticalFK.P863
