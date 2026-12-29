import CriticalFK.P192Perturb

/-! P192: under a marked comparison, the qualification of the central loop and the numbers of
qualifying loops of both colours are eventually those of the limit. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal Classical
namespace CriticalFK.P192
open ST3 S09

/-- Qualification in the limit, for the intrinsic length. -/
def LimitOk (s : ST2.State) (a b δ : ℝ) (η : Loop) : Prop :=
  a ≤ intrinsicLength s η ∧ intrinsicLength s η ≤ b ∧
    ENNReal.ofReal δ < (s.2 : Measure ST3.Sphere) (S08.sideDomain η false) ∧
    ENNReal.ofReal δ < (s.2 : Measure ST3.Sphere) (S08.sideDomain η true)

def limitLoops (y : SphereSample) (a b δ : ℝ) : Set (Occurrence y.1.2) :=
  {i | LimitOk y.1.1 a b δ (occurrenceLoop i)}

/-- What is used about the limiting sphere; almost sure. -/
structure GoodSphere (y : SphereSample) : Prop where
  no_atoms : ∀ z, (y.1.1.2 : Measure ST3.Sphere) {z} = 0
  support : ∀ U : Set ST3.Sphere, IsOpen U → U.Nonempty → 0 < (y.1.1.2 : Measure ST3.Sphere) U
  loops : ∀ i : Occurrence y.1.2, Jordan (occurrenceLoop i) ∧
    (y.1.1.2 : Measure ST3.Sphere) (occurrenceLoop i).trace = 0

/-- The cutoffs avoid every loop. -/
def Avoids (s : ST2.State) (a b δ : ℝ) (η : Loop) : Prop :=
  intrinsicLength s η ≠ a ∧ intrinsicLength s η ≠ b ∧
    (s.2 : Measure ST3.Sphere) (S08.sideDomain η false) ≠ ENNReal.ofReal δ ∧
    (s.2 : Measure ST3.Sphere) (S08.sideDomain η true) ≠ ENNReal.ofReal δ

theorem step {x : ℕ → FiniteMarked} {y : SphereMarked} (h : MarkedComparison x y)
    (hy : GoodSphere y.1) {i₀ : Occurrence y.1.1.2} (hi₀ : occurrenceLoop i₀ = y.2.1)
    {a b δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 2)
    (hav : ∀ i : Occurrence y.1.1.2, Avoids y.1.1.1 a b δ (occurrenceLoop i)) :
    (limitLoops y.1 a b δ).Finite ∧
    (∀ c, ∀ᶠ n in atTop, (finLoops (x n).1 a b δ c).ncard = (limitLoops y.1 a b δ).ncard) ∧
    ∀ᶠ n in atTop, ((a ≤ (markedDegree (x n) : ℝ) / S03.B (x n).1.1 ∧
        (markedDegree (x n) : ℝ) / S03.B (x n).1.1 ≤ b ∧ BothSides (x n).1 (x n).2.1 δ) ↔
      LimitOk y.1.1.1 a b δ y.2.1) := by
  obtain ⟨H, ζ, -, -, hw, ⟨η, hη, hmatch⟩, hζ, hζlim, -, -, -, hdeg⟩ := h
  have hν : IsProbabilityMeasure (y.1.1.1.2 : Measure ST3.Sphere) := inferInstance
  obtain ⟨A, hA, hinf⟩ := exists_avoiding H hw hy.support
  let μ : ℕ → Measure ST3.Sphere := fun n => (placedArea (x n).1 (H n)).map (A n)
  have hp (n) : IsProbabilityMeasure (placedArea (x n).1 (H n)) := placedArea_prob _ _
  have hμ (n) : IsProbabilityMeasure (μ n) :=
    (Measure.isProbabilityMeasure_map_iff (A n).continuous.measurable.aemeasurable).2 (hp n)
  have hwA : FiniteWeakly μ (y.1.1.1.2 : Measure ST3.Sphere) := weak_perturb hp hw A hA
  let g : ∀ n, SourceLoop (x n).1 → Loop := fun n i => loopOf (moveTour (A n) (η n i))
  have htr (n i) : (g n i).trace = (H n).trans (A n) '' srcTrace (x n).1 i := by
    change (loopOf (moveTour _ _)).trace = _
    rw [move_trace, (hη n i).2, image_image]
    rfl
  have hjg : ∀ᶠ n in atTop, ∀ i, Jordan (g n i) := by
    filter_upwards [hinf] with n hn i
    refine ⟨move_simple _ (hη n i).1, ?_⟩
    rw [htr]
    intro hc
    apply hn i
    rw [image_image]
    exact hc
  have hside (n : ℕ) (i : SourceLoop (x n).1) (hj : Jordan (g n i)) (δ : ℝ) :
      BothSides (x n).1 i δ ↔ ENNReal.ofReal δ < μ n (S08.sideDomain (g n i) false) ∧
        ENNReal.ofReal δ < μ n (S08.sideDomain (g n i) true) := by
    have := bothSides_iff (x n).1 i δ ((H n).trans (A n)) hj (htr n i)
    rwa [placed_trans] at this
  have hcount (c : Bool) := count_core (a := a) (b := b) hμ hν hwA hy.no_atoms g
    (occurrenceLoop (Γ := y.1.1.2))
    (fun n i => (colourDegree (x n).1 c i : ℝ) / S03.B (x n).1.1)
    (fun j => intrinsicLength y.1.1.1 (occurrenceLoop j)) (finite_large_occurrences _) hjg hy.loops
    (by
      intro ε hε
      filter_upwards [hmatch (ε / 4) (by positivity), hA (ε / 4) (by positivity)] with n hn hAn
      obtain ⟨S, T, e, h1, h2, h3⟩ := hn
      have hmv (i) := move_dist (by positivity) hAn (η n i)
      refine ⟨S, T, e, fun i => ⟨?_, ?_⟩, fun i hi => ?_, fun j hj => (h3 j hj).trans (by linarith)⟩
      · have ht : dLoop (g n i.val) (occurrenceLoop (e i).val) ≤
            dLoop (g n i.val) (loopOf (η n i.val)) +
              dLoop (loopOf (η n i.val)) (occurrenceLoop (e i).val) :=
          dist_triangle (α := Loop) _ _ _
        have := hmv i.val
        have := (h1 i).1
        linarith
      · cases c
        · exact (h1 i).2.1.trans (by linarith)
        · exact (h1 i).2.2.trans (by linarith)
      · have := (abs_le.1 (diameter_lipschitz (g n i) (loopOf (η n i)))).2
        have := hmv i
        have := h2 i hi
        linarith) hδ hδ1 hav
  refine ⟨(hcount false).1, fun c => ?_, ?_⟩
  · filter_upwards [(hcount c).2, hjg] with n hn hj
    refine Eq.trans (congrArg Set.ncard ?_) hn
    ext i
    exact and_congr_right fun _ => and_congr_right fun _ => hside n i (hj i) δ
  · obtain ⟨ε, hε, he⟩ := one_stable (a := a) (b := b) (k := intrinsicLength y.1.1.1 y.2.1) hμ hν hwA
      (hi₀ ▸ (hy.loops i₀).1) (hi₀ ▸ (hy.loops i₀).2) hδ1 (hi₀ ▸ (hav i₀).1) (hi₀ ▸ (hav i₀).2.1)
      (Bool.rec (hi₀ ▸ (hav i₀).2.2.1) (hi₀ ▸ (hav i₀).2.2.2))
    have hl := (Metric.tendsto_nhds.1 hdeg) ε hε
    filter_upwards [he, hinf, hA (ε / 2) (by positivity),
      hζlim.eventually_lt_const (show (0 : ℝ) < ε / 2 by positivity), hl] with n hn hin hAn hd hl
    let ξ := loopOf (moveTour (A n) (ζ n))
    have htr' : ξ.trace = (H n).trans (A n) '' srcTrace (x n).1 (x n).2.1 := by
      change (loopOf (moveTour _ _)).trace = _
      rw [move_trace, (hζ n).2, image_image]
      rfl
    have hj : Jordan ξ := by
      refine ⟨move_simple _ (hζ n).1, ?_⟩
      rw [htr']
      intro hc
      apply hin (x n).2.1
      rw [image_image]
      exact hc
    have hdist : dLoop ξ y.2.1 < ε := by
      have ht : dLoop ξ y.2.1 ≤ dLoop ξ (loopOf (ζ n)) + dLoop (loopOf (ζ n)) y.2.1 :=
        dist_triangle (α := Loop) _ _ _
      have : dLoop ξ (loopOf (ζ n)) ≤ ε / 2 := move_dist (by positivity) hAn (ζ n)
      linarith
    have hb := bothSides_iff (x n).1 (x n).2.1 δ ((H n).trans (A n)) hj htr'
    rw [placed_trans] at hb
    rw [hb]
    exact hn ξ hj hdist _ hl

#print axioms step
end CriticalFK.P192
