import CriticalFK.P206GridExhaustion

/-! Measurable selection of interior noises from a countable grid family.
No measurability of a noncanonical choice over all open domains is used. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
namespace CriticalFK.P206
open S10 Lib LQGMetric InteractingSLE.GFF N25_1Fin

theorem measurable_countable_selection
    {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Countable I]
    {i : X → I} (hi : ∀ j, MeasurableSet {x | i x = j})
    {f : I → X → Y} (hf : ∀ j, Measurable (f j)) :
    Measurable (fun x => f (i x) x) := by
  intro E hE
  have he : (fun x => f (i x) x) ⁻¹' E =
      ⋃ j, {x | i x = j} ∩ (f j ⁻¹' E) := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_setOf_eq]
    exact ⟨fun hx => ⟨i x, rfl, hx⟩, fun ⟨j, hj, hx⟩ => hj ▸ hx⟩
  rw [he]
  exact MeasurableSet.iUnion fun j => (hi j).inter (hf j hE)

def gridMap (n : ℕ) (D : Fam) : PlaneField → PlaneField := by
  classical
  exact if h : ZBAdmissible (offc ⊤ n D.1) then
    (Classical.choice (exists_auxiliaryProjection (offc ⊤ n D.1) h)).map
  else fun _ => 0

theorem gridMap_projection (n : ℕ) (D : Fam)
    (hD : ZBAdmissible (offc ⊤ n D.1)) :
    ∃ P : AuxiliaryProjection (offc ⊤ n D.1), gridMap n D = P.map := by
  refine ⟨Classical.choice (exists_auxiliaryProjection (offc ⊤ n D.1) hD), ?_⟩
  simp only [gridMap, dif_pos hD]

theorem measurable_gridMap (n : ℕ) (D : Fam) : Measurable (gridMap n D) := by
  by_cases hD : ZBAdmissible (offc ⊤ n D.1)
  · obtain ⟨P, he⟩ := gridMap_projection n D hD
    rw [he]
    exact P.measurable
  · simp only [gridMap, dif_neg hD]
    exact measurable_const

def pairGridIndex (s : Side) (n : ℕ) (r : PairRecord) : Fam :=
  pk (points (pairDomain (r.1, r.2.1) s))ᶜ n

theorem pairGridIndex_domain (s : Side) (n : ℕ) (r : PairRecord) :
    offc ⊤ n (pairGridIndex s n r).1 =
      gridInterior (pairDomain (r.1, r.2.1) s) n := by
  simp [pairGridIndex, gridInterior, out, pk, points, compl_eq_univ_sdiff]

def pairGridNoise (s : Side) (n : ℕ) (r : PairRecord) (T : PlaneField) : PlaneField :=
  gridMap n (pairGridIndex s n r) T

theorem measurable_pairGridNoise (s : Side) (n : ℕ) :
    Measurable (fun y : PairRecord × PlaneField => pairGridNoise s n y.1 y.2) := by
  exact measurable_countable_selection
    (fun D => measurable_fst (pair_grid_selection_measurable s n D))
    (fun D => (measurable_gridMap n D).comp measurable_snd)

theorem pairGridNoise_projection {r : PairRecord} {s : Side}
    (hr : ValidPair r s) (n : ℕ) :
    ∃ P : AuxiliaryProjection (gridInterior (pairDomain (r.1, r.2.1) s) n),
      pairGridNoise s n r = P.map := by
  rw [← pairGridIndex_domain s n r]
  have hD : ZBAdmissible (offc ⊤ n (pairGridIndex s n r).1) := by
    rw [pairGridIndex_domain]
    exact pair_gridInterior_admissible hr n
  exact gridMap_projection n (pairGridIndex s n r) hD

theorem pairGridNoise_aemeasurable (hB : S10.U6_1b) (hL : S10.L6_2_initial)
    (p q : Bool) (B : Window) (hball : CoordinateBall B) (s : Side) (n : ℕ) :
    AEMeasurable (fun x : DoubleSample =>
      pairGridNoise s n (initialRecord x) x.1.rep) (doubleLaw p q B) := by
  have hR : AEMeasurable initialRecord (doubleLaw p q B) :=
    P205.measurable_outer.aemeasurable.prodMk
      (P205.measurable_observed.aemeasurable.prodMk (P205.double_level hB hL p q hball))
  have hrep : Measurable (fun x : DoubleSample => x.1.rep) :=
    (N21_2Fin.measurable_rep commonPeriod_pos).comp measurable_fst
  have harg : AEMeasurable (fun x : DoubleSample => (initialRecord x, x.1.rep))
      (doubleLaw p q B) := hR.prodMk hrep.aemeasurable
  exact Measurable.comp_aemeasurable
    (g := fun y : PairRecord × PlaneField => pairGridNoise s n y.1 y.2)
    (f := fun x : DoubleSample => (initialRecord x, x.1.rep))
    (measurable_pairGridNoise s n) harg

theorem pairGrid_remainder_harmonic (hB : S10.U6_1b) (hL : S10.L6_2_initial)
    (p q : Bool) (B : Window) (hball : CoordinateBall B) (s : Side) (n : ℕ) :
    ∀ᵐ x ∂doubleLaw p q B, ValidPair (initialRecord x) s →
      HarmonicDist (x.lift - pairGridNoise s n (initialRecord x) x.1.rep)
        (points (gridInterior (pairDomain (x.outer, x.observed) s) n)) := by
  have hD : ∀ D : Fam, ∀ᵐ x ∂doubleLaw p q B,
      ZBAdmissible (offc ⊤ n D.1) →
        HarmonicDist (x.lift - gridMap n D x.1.rep) (points (offc ⊤ n D.1)) := by
    intro D
    by_cases ha : ZBAdmissible (offc ⊤ n D.1)
    · obtain ⟨P, he⟩ := gridMap_projection n D ha
      rw [he]
      exact (outer_remainder_harmonic hB hL p q B hball P.map _ P.harmonic).mono
        fun _ hx _ => hx
    · exact ae_of_all _ fun _ h => (ha h).elim
  filter_upwards [ae_all_iff.mpr hD] with x hx hr
  have ha : ZBAdmissible (offc ⊤ n (pairGridIndex s n (initialRecord x)).1) := by
    rw [pairGridIndex_domain]
    exact pair_gridInterior_admissible hr n
  have ht := hx (pairGridIndex s n (initialRecord x)) ha
  rw [pairGridIndex_domain] at ht
  exact ht

end CriticalFK.P206
