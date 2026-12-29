import CriticalFK.P1315Sphere
import CriticalFK.P502ObservationTopology
import CriticalFK.I01DefsVariational

/-! P1315: a decreasing capacity of the curves accepted by an open buffered test is an upper semicontinuous
function of the drawing; here the drawing is only given on a finite family of flags. -/
noncomputable section
open Set Topology Filter MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P1315

variable {D : Type} [TopologicalSpace D] [CompactSpace D]

/-- Curves of `R` accepted by the test when the point `pl d` is drawn at `Φ d`. -/
def Fam (t : S12.BufferedTest ST1.Sphere) (pl : D → ST1.Sphere) (R : Set ST1.Sphere)
    (Φ : C(D, ST1.Sphere)) : Set (S15.Curve ST1.Sphere) :=
  {γ | range γ ⊆ R ∧ ∃ visit : Fin t.ports → ℝ, StrictMono visit ∧
    (∀ i, visit i ∈ Icc 0 1 ∧ MapsTo Φ (pl ⁻¹' {S12.curveRead γ (visit i)}) (t.port i)) ∧
    MapsTo Φ (pl ⁻¹' (S12.curveRead γ '' Icc 0 1)) t.confinement ∧
    ∀ q ∈ t.subpaths, q.1 ≤ q.2.1 ∧
      MapsTo Φ (pl ⁻¹' (S12.curveRead γ '' Icc (visit q.1) (visit q.2.1))) q.2.2}

theorem curveRead_of_mem {X : Type*} [TopologicalSpace X] (γ : S15.Curve X) {s : ℝ} (h : s ∈ Icc (0 : ℝ) 1) :
    S12.curveRead γ s = γ ⟨s, h⟩ := by unfold S12.curveRead; rw [dite_eq_left h]

theorem curveRead_continuousOn {X : Type*} [TopologicalSpace X] (γ : S15.Curve X) :
    ContinuousOn (S12.curveRead γ) (Icc 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : (Icc (0 : ℝ) 1).domRestrict (S12.curveRead γ) = γ := by
    funext s; exact curveRead_of_mem γ s.2
  rw [this]; exact γ.continuous

theorem fam_open (t : S12.BufferedTest ST1.Sphere) (hp : ∀ i, IsOpen (t.port i))
    (hc : IsOpen t.confinement) (hs : ∀ q ∈ t.subpaths, IsOpen q.2.2) {pl : D → ST1.Sphere}
    (hpl : Continuous pl) (R : Set ST1.Sphere) (γ : S15.Curve ST1.Sphere) :
    IsOpen {Φ : C(D, ST1.Sphere) | γ ∈ Fam t pl R Φ} := by
  have hK : ∀ K : Set ST1.Sphere, IsCompact K → ∀ U : Set ST1.Sphere, IsOpen U →
      IsOpen {Φ : C(D, ST1.Sphere) | MapsTo Φ (pl ⁻¹' K) U} := fun K hK U hU =>
    ContinuousMap.isOpen_setOfPred_mapsTo (hK.isClosed.preimage hpl).isCompact hU
  have e : {Φ : C(D, ST1.Sphere) | γ ∈ Fam t pl R Φ} = {_Φ : C(D, ST1.Sphere) | range γ ⊆ R} ∩
      ⋃ visit : Fin t.ports → ℝ, {_Φ : C(D, ST1.Sphere) | StrictMono visit} ∩
        ({Φ : C(D, ST1.Sphere) | ∀ i, visit i ∈ Icc (0 : ℝ) 1 ∧
          MapsTo Φ (pl ⁻¹' {S12.curveRead γ (visit i)}) (t.port i)} ∩
        ({Φ : C(D, ST1.Sphere) | MapsTo Φ (pl ⁻¹' (S12.curveRead γ '' Icc 0 1)) t.confinement} ∩
        {Φ : C(D, ST1.Sphere) | ∀ q ∈ t.subpaths, q.1 ≤ q.2.1 ∧
          MapsTo Φ (pl ⁻¹' (S12.curveRead γ '' Icc (visit q.1) (visit q.2.1))) q.2.2})) := by
    ext Φ; simp only [Fam, mem_ofPred_eq, mem_inter_iff, mem_iUnion]
  rw [e]
  refine (P502.isOpen_const_set _).inter (isOpen_iUnion fun visit => ?_)
  by_cases hv : ∀ i, visit i ∈ Icc (0 : ℝ) 1
  · refine (P502.isOpen_const_set _).inter (IsOpen.inter ?_ (IsOpen.inter ?_ ?_))
    · simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun i => (P502.isOpen_const_set _).inter
        (hK _ isCompact_singleton _ (hp i))
    · exact hK _ (isCompact_Icc.image_of_continuousOn (curveRead_continuousOn γ)) _ hc
    · have hfin : {q | q ∈ t.subpaths}.Finite := t.subpaths.finite_toSet
      have : {Φ : C(D, ST1.Sphere) | ∀ q ∈ t.subpaths, q.1 ≤ q.2.1 ∧
          MapsTo Φ (pl ⁻¹' (S12.curveRead γ '' Icc (visit q.1) (visit q.2.1))) q.2.2} =
          ⋂ q ∈ {q | q ∈ t.subpaths}, {Φ : C(D, ST1.Sphere) | q.1 ≤ q.2.1 ∧
            MapsTo Φ (pl ⁻¹' (S12.curveRead γ '' Icc (visit q.1) (visit q.2.1))) q.2.2} := by
        ext Φ; simp
      rw [this]
      refine hfin.isOpen_biInter fun q hq => (P502.isOpen_const_set _).inter (hK _ ?_ _ (hs q hq))
      exact isCompact_Icc.image_of_continuousOn ((curveRead_continuousOn γ).mono
        (Icc_subset_Icc (hv _).1 (hv _).2))
  · convert! isOpen_empty using 1
    ext Φ
    simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact fun h => hv fun i => (h.2.1 i).1

/-- **Upper semicontinuity.** -/
theorem capacity_open {E : Type} [TopologicalSpace E] [FirstCountableTopology E]
    {F : Set (S15.Curve ST1.Sphere) → ℝ≥0∞} (hF : Antitone F)
    (hU : ∀ Γ : ℕ → Set (S15.Curve ST1.Sphere), Monotone Γ → F (⋃ n, Γ n) = ⨅ n, F (Γ n))
    {G : E → Set (S15.Curve ST1.Sphere)} (hG : ∀ γ, IsOpen {x | γ ∈ G x}) (a : ℝ≥0∞) :
    IsOpen {x | F (G x) < a} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨B, hB⟩ := (𝓝 x).exists_antitone_basis
  let Γ : ℕ → Set (S15.Curve ST1.Sphere) := fun n => {γ | ∀ y ∈ B n, γ ∈ G y}
  have hm : Monotone Γ := fun i j hij γ h y hy => h y (hB.antitone hij hy)
  have he : ⋃ n, Γ n = G x := by
    ext γ; constructor
    · intro h; obtain ⟨n, hn⟩ := mem_iUnion.1 h
      exact hn x (mem_of_mem_nhds (hB.mem n))
    · intro h
      obtain ⟨n, hn⟩ := hB.mem_iff.1 ((hG γ).mem_nhds h)
      exact mem_iUnion.2 ⟨n, fun y hy => hn hy⟩
  have h1 : ⨅ n, F (Γ n) < a := by rw [← hU Γ hm, he]; exact hx
  obtain ⟨n, hn⟩ := iInf_lt_iff.1 h1
  filter_upwards [hB.mem n] with y hy
  exact (hF (show Γ n ⊆ G y from fun γ hγ => hγ y hy)).trans_lt hn

theorem capacity_measurable {E : Type} [TopologicalSpace E] [FirstCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {F : Set (S15.Curve ST1.Sphere) → ℝ≥0∞} (hF : Antitone F)
    (hU : ∀ Γ : ℕ → Set (S15.Curve ST1.Sphere), Monotone Γ → F (⋃ n, Γ n) = ⨅ n, F (Γ n))
    {G : E → Set (S15.Curve ST1.Sphere)} (hG : ∀ γ, IsOpen {x | γ ∈ G x}) :
    Measurable fun x => F (G x) :=
  measurable_of_Iio fun a => (capacity_open hF hU hG a).measurableSet

end CriticalFK.P1315
