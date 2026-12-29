import CriticalFK.P801Plan

/-! First outline for P1022. The spatial estimate and retained field
coupling are separate obligations. The final plan refines the spatial
estimate into marginal stopping estimates and a comparison argument. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1022
open S10 P801

abbrev DiskPair (R T : ℕ) := Fld (P203.fieldBall R) × Fld (P203.fieldBall T)

def AdmissibleDiskPair (p e f : Bool) (n R T : ℕ)
    (P : Measure (DiskPair R T)) (flags : MeasurableSpace (DiskPair R T))
    (G : Set (DiskPair R T)) : Prop :=
  @AdmissiblePair _ (MeasurableSpace.comap Prod.fst inferInstance)
    (MeasurableSpace.comap Prod.snd inferInstance) flags (by exact Prod.instMeasurableSpace)
    P (P203.fieldBall R) (P203.fieldBall T) (P203.fieldBall n)
    (P203.diskBoundary p e) (P203.diskBoundary p f) Prod.fst Prod.snd
    (fun x => diskHierarchy (P203.fieldBall R) (P203.diskBoundary p e) x.1)
    (fun x => diskHierarchy (P203.fieldBall T) (P203.diskBoundary p f) x.2) G

def MissingCell (p e f : Bool) (r : ℝ) (n R T : ℕ) : Set (DiskPair R T) :=
  {x | ¬ P203.CommonSignedCell r (P203.fieldBall n)
    (P203.fieldBall R) (P203.fieldBall T)
    (P203.diskBoundary p e) (P203.diskBoundary p f) x.1 x.2}

def RetainedFieldCouplings : Prop :=
  ∀ (p : Bool) (n : ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ, n < N ∧
    ∀ R T : ℕ, N ≤ R → N ≤ T → ∀ e f : Bool,
    ∃ P : Measure (DiskPair R T), ∃ flags : MeasurableSpace (DiskPair R T),
    ∃ G : Set (DiskPair R T),
      AdmissibleDiskPair p e f n R T P flags G ∧ P Gᶜ ≤ ENNReal.ofReal ε

def UniformCommonCells : Prop :=
  ∀ (p : Bool) (r ε : ℝ), 0 < r → 0 < ε → ∃ n N : ℕ,
    r < (n : ℝ) + 1 ∧ n < N ∧
    ∀ R T : ℕ, N ≤ R → N ≤ T → ∀ e f : Bool,
    ∀ (P : Measure (DiskPair R T)) (flags : MeasurableSpace (DiskPair R T))
      (G : Set (DiskPair R T)), AdmissibleDiskPair p e f n R T P flags G →
      P (MissingCell p e f r n R T) ≤ P Gᶜ + ENNReal.ofReal ε

theorem stable_of_retained_common (hf : RetainedFieldCouplings)
    (hc : UniformCommonCells) : StableDiskCouplings := by
  intro p r ε hr hε
  obtain ⟨n, N, hrn, hnN, hN⟩ := hc p r (ε / 2) hr (by positivity)
  obtain ⟨K, hnK, hK⟩ := hf p n (ε / 2) (by positivity)
  refine ⟨n, max N K, hrn, hnN.trans_le (le_max_left _ _), ?_⟩
  intro R T hR hT e f
  obtain ⟨P, flags, G, ha, hb⟩ := hK R T
    ((le_max_right _ _).trans hR) ((le_max_right _ _).trans hT) e f
  refine ⟨P, flags, G, ha, hb.trans (ENNReal.ofReal_le_ofReal (by linarith)), ?_⟩
  have hh := hN R T ((le_max_left _ _).trans hR)
    ((le_max_left _ _).trans hT) e f P flags G ha
  change P (MissingCell p e f r n R T) ≤ _
  calc
    _ ≤ P Gᶜ + ENNReal.ofReal (ε / 2) := hh
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hb le_rfl
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

theorem Gap7_outline
    (hf : S43.U6_1a → RetainedFieldCouplings)
    (hc : S43.U6_1a → JointLocality → BoundaryComparison → X6.Coalesce → UniformCommonCells)
    (ht : S43.U6_1a → StableDiskCouplings → P203.JointDiskCauchy) : P801.Gap7 := by
  intro hF hj hb hx
  have hs := stable_of_retained_common (hf hF) (hc hF hj hb hx)
  exact ⟨hs, ht hF hs⟩

end CriticalFK.P1022
