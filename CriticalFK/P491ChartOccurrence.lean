import CriticalFK.P491ChartLoops
import CriticalFK.P491Matching

/-! Matching a child occurrence in its parent's chart and perimeter units. -/
noncomputable section
open Set Metric
open scoped Classical
namespace CriticalFK.P491
open S48 ST3

lemma simple_trace_unique {a b : Loop} (ha : a.IsSimple) (hb : b.IsSimple)
    (h : a.trace = b.trace) : a = b := by
  obtain ⟨η,rfl,hη⟩ := ha
  obtain ⟨ζ,rfl,hζ⟩ := hb
  exact P192.loopOf_eq_of_range hη hζ (by simpa only [trace_loopOf] using h)

lemma open_disc_closed : OnePoint.some '' ball (0 : ℂ) 1 ⊆ closedDisc :=
  image_mono ball_subset_closedBall

lemma chartTour_injective (φ : S07.ClosureMap)
    (hφ : InjOn (ext φ) (ball 0 1)) (η : ParametrizedLoop)
    (hη : range η ⊆ closedDisc) (hopen : range η ⊆ OnePoint.some '' ball (0 : ℂ) 1)
    (hi : Function.Injective η) : Function.Injective (chartTour φ η hη) := by
  intro s t h
  apply hi
  have he : ext φ (plane (η s)) = ext φ (plane (η t)) := OnePoint.coe_injective h
  have hm : ∀ u, plane (η u) ∈ ball (0 : ℂ) 1 := by
    intro u
    obtain ⟨z,hz,he⟩ := hopen ⟨u,rfl⟩
    rw [← he]; exact hz
  have hp := hφ (hm s) (hm t) he
  simpa only [coe_plane (hη ⟨s,rfl⟩), coe_plane (hη ⟨t,rfl⟩)] using
    congrArg (OnePoint.some : ℂ → Sphere) hp

lemma chartTour_eq (φ : S07.ClosureMap) (hφ : InjOn (ext φ) (ball 0 1))
    (η : ParametrizedLoop) (hη : range η ⊆ closedDisc)
    (hopen : range η ⊆ OnePoint.some '' ball (0 : ℂ) 1) (hi : Function.Injective η)
    {b : Loop} (hb : b.IsSimple)
    (htrace : b.trace = (fun z => OnePoint.some (ext φ z)) ''
      {z : ℂ | OnePoint.some z ∈ range η}) : loopOf (chartTour φ η hη) = b := by
  apply simple_trace_unique ⟨_,rfl,chartTour_injective φ hφ η hη hopen hi⟩ hb
  exact (chartTour_trace φ η hη).trans htrace.symm

lemma chart_occurrence_uniform (φ : S07.ClosureMap) (hφ : InjOn (ext φ) (ball 0 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (η : ParametrizedLoop) (hη : range η ⊆ closedDisc) (a b : Loop),
      a.IsSimple → b.IsSimple → a.trace ⊆ OnePoint.some '' ball (0 : ℂ) 1 →
      b.trace = (fun z => OnePoint.some (ext φ z)) '' {z : ℂ | OnePoint.some z ∈ a.trace} →
      dLoop (loopOf η) a < δ → dLoop (loopOf (chartTour φ η hη)) b < ε := by
  obtain ⟨δ,hδ,hd⟩ := chart_dLoop_uniform φ hε
  refine ⟨δ,hδ,?_⟩
  intro η hη a b ha hb hopen ht hn
  obtain ⟨ζ,rfl,hζ⟩ := ha
  have hζopen : range ζ ⊆ OnePoint.some '' ball (0 : ℂ) 1 := by
    simpa only [trace_loopOf] using hopen
  have hζdisc := hζopen.trans open_disc_closed
  have he := chartTour_eq φ hφ ζ hζdisc hζopen hζ hb (by simpa only [trace_loopOf] using ht)
  exact he ▸ hd η ζ hη hζdisc hn

lemma perimeter_product_error {c C ε : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ δ > 0, ∀ r b l : ℝ, 0 ≤ r → |r-c| < δ → |b-l| < δ → |l| ≤ C →
      |r*b-c*l| < ε := by
  let δ := min 1 (ε / (2 * (c + C + 1)))
  have hden : 0 < c + C + 1 := by linarith
  have hδ : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
  refine ⟨δ,hδ,?_⟩
  intro r b l hr hrc hbl hl
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδε : δ * (c+C+1) ≤ ε / 2 := by
    have hb : δ ≤ ε / (2 * (c+C+1)) := min_le_right 1 _
    have := (le_div_iff₀ (show 0 < 2 * (c+C+1) by positivity)).mp hb
    nlinarith
  have hrb : r < c+1 := by linarith [(abs_lt.mp hrc).2]
  calc
    |r*b-c*l| = |r*(b-l)+(r-c)*l| := by congr 1; ring
    _ ≤ |r*(b-l)| + |(r-c)*l| := abs_add_le _ _
    _ = r * |b-l| + |r-c| * |l| := by rw [abs_mul,abs_mul,abs_of_nonneg hr]
    _ ≤ r*δ + δ*C := by gcongr <;> linarith
    _ < (c+1)*δ + δ*C := by nlinarith
    _ < ε := by nlinarith

lemma perimeter_rescale {p k b : ℕ} (hp : 0 < p) :
    (b : ℝ) / k = ((p : ℝ) / k) * ((b : ℝ) / p) := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hp
  field_simp

end CriticalFK.P491
