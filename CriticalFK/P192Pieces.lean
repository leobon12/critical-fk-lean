import CriticalFK.P192LimitSet
import CriticalFK.P192Tail
import CriticalFK.P192Marks
import CriticalFK.P192Standard

/-! P192: one window. The qualifying marks of the m-th window, each with the inverse of
their number, give the spheres which have no qualifying loop in the earlier windows. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P192
open ST3 S09

variable {L : ST2.State × Loop → ℝ} {a b δ : ℕ → ℝ}

def finEarly (a b δ : ℕ → ℝ) (m : ℕ) : Set FiniteSample :=
  {s | ∀ k < m, finMark s (finSet (a k) (b k) (δ k)) = 0}

def limEarly (L : ST2.State × Loop → ℝ) (a b δ : ℕ → ℝ) (m : ℕ) : Set SphereSample :=
  {y | ∀ k < m, limMark y (limSet L (a k) (b k) (δ k)) = 0}

/-- The spheres of the m-th piece. -/
def finPiece (a b δ : ℕ → ℝ) (m : ℕ) : Set FiniteSample :=
  finEarly a b δ m ∩ {s | finMark s (finSet (a m) (b m) (δ m)) ≠ 0 ∧
    finMark s (finSet (a m) (b m) (δ m)) ≠ ⊤}

def limPiece (L : ST2.State × Loop → ℝ) (a b δ : ℕ → ℝ) (m : ℕ) : Set SphereSample :=
  limEarly L a b δ m ∩ {y | limMark y (limSet L (a m) (b m) (δ m)) ≠ 0 ∧
    limMark y (limSet L (a m) (b m) (δ m)) ≠ ⊤}

theorem early_measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {κ : X → Measure Y}
    (hκ : Measurable κ) {S : ℕ → Set Y} (hS : ∀ k, MeasurableSet (S k)) (m : ℕ) :
    MeasurableSet {x | ∀ k < m, κ x (S k) = 0} := by
  have e : {x | ∀ k < m, κ x (S k) = 0} = ⋂ k ∈ Finset.range m, (fun x => κ x (S k)) ⁻¹' {0} := by
    ext x; simp
  rw [e]
  exact Finset.measurableSet_biInter _ fun k _ =>
    ((Measure.measurable_coe (hS k)).comp hκ) (measurableSet_singleton 0)

theorem weight_tendsto (hc : Cutoffs a b δ) (hL : Measurable L) {z : SphereMarked}
    (h : Facts L a b δ z.1) {i₀ : Occurrence z.1.1.2} (hi₀ : occurrenceLoop i₀ = z.2.1)
    {x : ℕ → FiniteMarked} (hx : MarkedComparison x z) (m : ℕ) :
    Tendsto (fun j => weight finMark Sigma.fst (finSet (a m) (b m) (δ m)) (finEarly a b δ m) (x j))
      atTop (𝓝 (weight limMark Prod.fst (limSet L (a m) (b m) (δ m)) (limEarly L a b δ m) z)) := by
  have hs (k : ℕ) := step hx h.good hi₀ (hc.δ_pos k) (hc.δ_lt k) (h.avoids k)
  have hcount (k : ℕ) : ∀ᶠ j in atTop, finMark (x j).1 (finSet (a k) (b k) (δ k)) =
      limMark z.1 (limSet L (a k) (b k) (δ k)) := by
    filter_upwards [(hs k).2.1 false, (hs k).2.1 true] with j h1 h2
    rw [finMark_finSet, h1, h2, h.count hc hL k, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  have hall : ∀ᶠ j in atTop, ∀ k ∈ Finset.range (m + 1),
      finMark (x j).1 (finSet (a k) (b k) (δ k)) = limMark z.1 (limSet L (a k) (b k) (δ k)) :=
    (Filter.eventually_all_finset _).2 fun k _ => hcount k
  have hlen : intrinsicLength z.1.1.1 z.2.1 = L (z.1.1.1, z.2.1) := by rw [← hi₀]; exact h.length i₀
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hall, (hs m).2.2] with j h1 h2
  have e1 : x j ∈ finSet (a m) (b m) (δ m) ↔ z ∈ limSet L (a m) (b m) (δ m) :=
    (show x j ∈ finSet (a m) (b m) (δ m) ↔ _ from h2).trans (mem_limEvent (hc.δ_pos m) hlen).symm
  have e2 : (x j).1 ∈ finEarly a b δ m ↔ z.1 ∈ limEarly L a b δ m := by
    refine forall₂_congr fun k hk => ?_
    rw [h1 k (Finset.mem_range.2 (by omega))]
  have e3 := h1 m (Finset.mem_range.2 (by omega))
  unfold weight
  rw [e3]
  simp only [e1, e2]

/-- The coupling of the m-th piece. -/
theorem piece (hc : Cutoffs a b δ) (hL : Measurable L)
    (hLm : ∀ᵐ z ∂sphereMarkedLaw, intrinsicLength z.1.1.1 z.2.1 = L (z.1.1.1, z.2.1))
    (hF : ∀ᵐ y ∂sphereSamplingLaw, Facts L a b δ y) (m : ℕ)
    (hG : GoodSubsequences (finiteWindowLaw (a m) (b m)) (sphereWindowLaw (a m) (b m))
      (fun _ x y => MarkedComparison x y)) :
    PieceCoupling (fun n => (finiteSphereLaw n).restrict (finPiece a b δ m))
      (sphereSamplingLaw.restrict (limPiece L a b δ m)) TailComparison := by
  have : IsProbabilityMeasure sphereSamplingLaw :=
    P191.sampling_probability (ST2.Pcrit : Measure ST2.State) (cle4Law : Measure LoopCollection)
  have hS := measurableSet_finSet (a m) (b m) (δ m)
  have hS' := measurableSet_limSet hL (a m) (b m) (δ m)
  have hD : MeasurableSet (finEarly a b δ m) :=
    early_measurable measurable_finMark (fun k => measurableSet_finSet (a k) (b k) (δ k)) m
  have hD' : MeasurableSet (limEarly L a b δ m) :=
    early_measurable measurable_limMark (fun k => measurableSet_limSet hL (a k) (b k) (δ k)) m
  have e1 (n : ℕ) := inverse_count (μ := finiteSphereLaw n) measurable_finMark measurable_base
    finMark_fibre hS (measurableSet_finWindow (a m) (b m)) (finSet_subset _ _ _) hD
  have e2 := inverse_count (μ := sphereSamplingLaw) measurable_limMark measurable_fst
    limMark_fibre hS' (measurableSet_limWindow hL (a m) (b m)) (limSet_subset L _ _ _) hD'
  have ew : sphereWindowLaw (a m) (b m) =
      (sphereSamplingLaw.bind limMark).restrict (limWindow L (a m) (b m)) := by
    refine Measure.restrict_congr_set (eventuallyEq_set.2 ?_)
    filter_upwards [hLm] with z hz
    change (_ ≤ intrinsicLength z.1.1.1 z.2.1 ∧ intrinsicLength z.1.1.1 z.2.1 ≤ _) ↔ _
    rw [hz]
    rfl
  rw [← ew] at e2
  have hg := measurable_weight measurable_finMark measurable_base hS hD
  have hg' := measurable_weight measurable_limMark (measurable_fst (β := Loop × Bool)) hS' hD'
  have hfin : IsFiniteMeasure ((sphereWindowLaw (a m) (b m)).withDensity
      (weight limMark Prod.fst (limSet L (a m) (b m) (δ m)) (limEarly L a b δ m))) := by
    refine ⟨?_⟩
    have h := congrArg (fun μ : Measure SphereSample => μ univ) e2
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at h
    rw [h]
    exact measure_lt_top _ _
  have hp := piece_of_good (good := TailComparison) hG measurable_base measurable_fst hg hg'
    (fun z => weight_ne_top _ _ _ _ z) hfin (by
      refine ae_restrict_of_ae ?_
      filter_upwards [marked_of_sample hF, marked_is_loop] with z h1 ⟨i₀, h2⟩ _ x hx
      exact ⟨weight_tendsto hc hL h1 h2 hx m, ordinary_of_marked hx⟩)
  rw [e2] at hp
  rw [show (fun n => (finiteSphereLaw n).restrict (finPiece a b δ m)) = _ from
    funext fun n => (e1 n).symm]
  exact hp

/-- Pieces are disjoint. -/
theorem piece_disjoint {X Y : Type*} [MeasurableSpace Y] (κ : X → Measure Y) (S : ℕ → Set Y) :
    Pairwise (Function.onFun Disjoint fun m => {x | ∀ k < m, κ x (S k) = 0} ∩
      {x | κ x (S m) ≠ 0 ∧ κ x (S m) ≠ ⊤}) := by
  have key {m m' : ℕ} (h : m < m') : Disjoint ({x | ∀ k < m, κ x (S k) = 0} ∩
      {x | κ x (S m) ≠ 0 ∧ κ x (S m) ≠ ⊤}) ({x | ∀ k < m', κ x (S k) = 0} ∩
      {x | κ x (S m') ≠ 0 ∧ κ x (S m') ≠ ⊤}) :=
    disjoint_left.2 fun x h1 h2 => h1.2.1 (h2.1 m h)
  intro m m' h
  rcases lt_or_gt_of_ne h with h | h
  · exact key h
  · exact (key h).symm

#print axioms piece
end CriticalFK.P192
