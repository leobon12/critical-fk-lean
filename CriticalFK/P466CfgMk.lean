import CriticalFK.P466Mark
import CriticalFK.P466Setup

/-!
# The configuration for fixed marks

`ae_trunk`: for almost every past, under the conditional law given the past, the field in the chart of the rest is a free field, and the rest of the
trunk is its graph path.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P466
open S44 S10 P25
open S07 (SignedRecord signedStopPast geometricMarks)
open S05 (parentTrace)
open P110 (Mo Mi)
open InteractingSLE.WholeField InteractingSLE.Coupling InteractingSLE.Sec7
open IGBlueprint.Lib.N29_8Fin (Run runPath hcurve)
local notation "QH" => QuantumZipper.H
local notation "WT" => Word.adjacent (-1) (-1)

variable {c : ℝ} {x y : ℂ} {τ : SignedRecord → ℝ≥0}

/-- The rest of the path in one sample. -/
def RestOf (x y : ℂ) (k : HField) (s : ℝ≥0) (W : ℝ≥0 → ℝ) (η : ℝ≥0 → ℂ) (q : ℝ≥0 × (ℝ≥0 → ℝ≥0) × S05.Geometry × ℝ) : Prop :=
  Par k W η q.2.1 ∧ q.2.1 q.1 = (crit k).clock s ∧ Lft x y (crit k) s q.2.2.1 q.2.2.2

theorem exists_rest (hd : GoodMarks x y) {k : HField} (H : Hs k (crit k)) (s : ℝ≥0) {W : ℝ≥0 → ℝ} {η : ℝ≥0 → ℂ}
    (h : Continuous W ∧ W 0 = 0 ∧ Continuous η ∧ InteractingSLE.IsGeneratingTrace W ⊤ η ∧ Tendsto (pt ∘ η) atTop (𝓝 pole))
    (e : rayC η = line k) : ∃ q, RestOf x y k s W η q := by
  obtain ⟨κ, hκ⟩ := exists_par h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 H.simple H.chord H.cont H.inj H.zero H.far e
  obtain ⟨T, hT⟩ := hκ.onto ((crit k).clock s)
  obtain ⟨g₁, ρ, hL⟩ := exists_lft hd H.tour.fine.gen s
  exact ⟨(T, κ, g₁, ρ), hκ, hT, hL⟩

/-- The rest of the trunk, on the clock of the path. -/
def ztr (k : HField) (s : ℝ≥0) (q : ℝ≥0 × (ℝ≥0 → ℝ≥0) × S05.Geometry × ℝ) (r : ℝ) : ℂ :=
  zt (crit k) s q.2.2.1 q.2.2.2 (q.2.1 r.toNNReal - q.2.1 q.1)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HField} {X : Ω → Stage}
  {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}

theorem Hs.sam_crit (hd : GoodMarks x y) {k : HField} (H : Hs k (crit k)) : Sam' c x y (back c x y k) (crit k) := by
  have := Hs.sam (c := c) (J := back c x y k) hd (by rw [chord_back c hd]; exact H)
  rwa [geo_back hd] at this

/-- **The rest of the trunk is a graph path.** -/
theorem ae_trunk (hT : Q13_transport) (hd : GoodMarks x y) (hτ : Measurable τ) (hL : LocalAt c x y τ)
    (hs : ∀ᵐ k ∂zeroLaw, Hs k (crit k)) (C : Coupled P X h 𝓕 B)
    (hf : ∀ᵐ k ∂zeroLaw, ¬ InTour (crit k) (tim c x y τ k) ∧ ¬ StartsTour (crit k) (tim c x y τ k)) :
    ∃ q : Ω → ℝ≥0 × (ℝ≥0 → ℝ≥0) × S05.Geometry × ℝ, (∀ᵐ ω ∂P, RestOf x y (h ω) (tim c x y τ (h ω)) (X ω).W (X ω).η (q ω)) ∧
    ∀ᵐ ω₀ ∂P, GFF (condExpKernel P (past c x y τ h) ω₀) (fun ω => fl (rmap x y (crit (h ω₀)) (tim c x y τ (h ω₀))) (h ω)) (fun _ => 0) ∧
      ∀ᵐ ω ∂condExpKernel P (past c x y τ h) ω₀,
        hcurve (runPath (Ioi ((q ω).1 : ℝ)) (ztr (h ω) (tim c x y τ (h ω)) (q ω))) =
          line (fl (rmap x y (crit (h ω₀)) (tim c x y τ (h ω₀))) (h ω)) := by
  have hle := C.law
  have hs' : ∀ᵐ ω ∂P, Hs (h ω) (crit (h ω)) := by
    rw [← C.law] at hs; exact ae_of_ae_map C.mh.aemeasurable hs
  have hf' : ∀ᵐ ω ∂P, ¬ InTour (crit (h ω)) (tim c x y τ (h ω)) ∧ ¬ StartsTour (crit (h ω)) (tim c x y τ (h ω)) := by
    rw [← C.law] at hf; exact ae_of_ae_map C.mh.aemeasurable hf
  have hl' : ∀ᵐ ω ∂P, Lay c x y τ (h ω) := by
    have := ae_lay hT hd hL hs
    rw [← C.law] at this; exact ae_of_ae_map C.mh.aemeasurable this
  have h1 : ∀ᵐ ω ∂P, ∃ q, RestOf x y (h ω) (tim c x y τ (h ω)) (X ω).W (X ω).η q := by
    filter_upwards [hs', C.good, C.path] with ω a b d
    exact exists_rest hd a _ b d
  have h0 : Nonempty (ℝ≥0 × (ℝ≥0 → ℝ≥0) × S05.Geometry × ℝ) := ⟨(0, id, crit 0, 0)⟩
  let q : Ω → ℝ≥0 × (ℝ≥0 → ℝ≥0) × S05.Geometry × ℝ := fun ω => Classical.epsilon (RestOf x y (h ω) (tim c x y τ (h ω)) (X ω).W (X ω).η)
  have h2 : ∀ᵐ ω ∂P, RestOf x y (h ω) (tim c x y τ (h ω)) (X ω).W (X ω).η (q ω) := h1.mono fun ω h => Classical.epsilon_spec h
  obtain ⟨m1, m2⟩ := marked_of (c := c) (τ := τ) hT hd hτ hL C.mh C.law hs
  have cf : Cfg (past c x y τ h) P WT 𝓕 X B h (fun _ => 0) (fun ω => lam c x y τ (h ω)) (fun ω => mval c x y τ (h ω))
      (fun ω => rmap x y (crit (h ω)) (tim c x y τ (h ω))) (fun ω => (q ω).1) (fun ω => ztr (h ω) (tim c x y τ (h ω)) (q ω)) := by
    refine { coup := C.coup, drv := C.drv, legal := wt_legal, flat := wt_flat, mean := wt_ext, life := C.life, det := C.det, marked := ?_, given := ?_,
             cst := ?_, good := ?_ }
    · rw [centred_zero]; exact m1
    · rw [centred_zero]; exact m2
    · filter_upwards [chart_const (c := c) (τ := τ) hT hd hτ C.mh hs'] with ω₀ k
      exact k.mono fun ω k => k.2.2.1
    · filter_upwards [hs', hf', hl', h2] with ω a b d e
      have S := (Hs.sam_crit (c := c) hd a).toSam
      have hp : Par (chordField c x y (back c x y (h ω))) (X ω).W (X ω).η (q ω).2.1 := by rw [chord_back c hd]; exact e.1
      rw [d.lam_eq hd]
      exact gd_of S e.2.2 b.1 b.2 hp e.2.1 (d.mean hd)
  refine ⟨q, h2, ?_⟩
  filter_upwards [cf.graph wt_mean] with ω₀ k
  refine ⟨?_, k.2.mono fun ω k => k.2⟩
  obtain ⟨k1, k2, k3⟩ := k.1
  refine ⟨k1, k2, ?_⟩
  have hz : ∀ φ : HTest, ∫ z, (WT).mean 4 z * φ z = ∫ z, (0 : ℝ) * φ z := fun φ => integral_congr_ae (ae_of_all _ fun z => by
    by_cases hz : z ∈ QH
    · simp only [wt_mean z hz]
    · show _ * φ z = _ * φ z; rw [show φ z = 0 from φ.zero_on_compl hz, mul_zero, mul_zero])
  simp only [hz] at k3
  exact k3

end CriticalFK.P466
