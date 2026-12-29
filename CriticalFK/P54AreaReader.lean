import CriticalFK.P54CylinderGood
import IGBlueprint.Lib.N76_1FinDiffuse

/-! A Borel area reader assembled from its successful diffuse local readings. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P54
open S01 MoT.S03S2

theorem exists_area_basis : ∃ B : ℕ → Set ℂ,
    TopologicalSpace.countableBasis ℂ = range B := by
  apply (TopologicalSpace.countable_countableBasis ℂ).exists_eq_range
  obtain ⟨B, hB, -, -⟩ := (TopologicalSpace.isBasis_countableBasis ℂ).exists_subset_of_mem_open
    (mem_univ (0 : ℂ)) isOpen_univ
  exact ⟨B, hB⟩

def areaBasis : ℕ → Set ℂ := exists_area_basis.choose
def areaWindow (n : ℕ) : Window := win (areaBasis n)

theorem areaBasis_mem (n : ℕ) : areaBasis n ∈ TopologicalSpace.countableBasis ℂ := by
  rw [exists_area_basis.choose_spec]
  exact mem_range_self n

theorem areaBasis_open (n : ℕ) : IsOpen (areaBasis n) :=
  TopologicalSpace.isOpen_of_mem_countableBasis (areaBasis_mem n)

theorem areaWindow_points (n : ℕ) : points (areaWindow n) = areaBasis n :=
  (areaBasis_open n).interior_eq

theorem areaWindow_basis {O : Set ℂ} (hO : IsOpen O) {z : ℂ} (hz : z ∈ O) :
    ∃ n, z ∈ points (areaWindow n) ∧ points (areaWindow n) ⊆ O := by
  obtain ⟨B, hB, hzB, hBO⟩ := (TopologicalSpace.isBasis_countableBasis ℂ).exists_subset_of_mem_open hz hO
  rw [exists_area_basis.choose_spec] at hB
  obtain ⟨n, rfl⟩ := hB
  exact ⟨n, by simpa [areaWindow_points, areaBasis] using hzB,
    by simpa [areaWindow_points, areaBasis] using hBO⟩

def localArea (h : PlaneField) (n : ℕ) : Measure ℂ :=
  criticalChaos (restrictField (areaWindow n) h)

def areaActive (h : PlaneField) (n : ℕ) : Prop :=
  GoodChaos (areaWindow n) (localArea h n)

theorem measurable_localArea (n : ℕ) : Measurable (fun h => localArea h n) :=
  (P53.measurable_criticalChaos _).comp (Lib.N2_3R.measurable_restrictField le_top)

theorem measurableSet_areaActive (n : ℕ) : MeasurableSet {h | areaActive h n} := by
  obtain ⟨E, hE, he⟩ := Lib.N76_1Fin.measurableSet_diffuse (areaWindow n).isOpen
  have hh : {h | areaActive h n} = (fun h => localArea h n) ⁻¹' E := by
    ext h
    have hl := P53.criticalChaos_localMeasure (restrictField (areaWindow n) h)
    change GoodChaos (areaWindow n) (localArea h n) ↔ localArea h n ∈ E
    rw [he (localArea h n) hl.1 (fun K hK hc => hl.2 K hc hK)]
    constructor
    · intro hg
      exact ⟨hg.2.1, fun O hOU hO hn => hg.2.2 O hO hOU hn⟩
    · intro hg
      exact ⟨hl, hg.1, fun O hO hOU hn => hg.2 O hOU hO hn⟩
  rw [hh]
  exact (measurable_localArea n) hE

def activeRegion (h : PlaneField) (n : ℕ) : Set ℂ :=
  if areaActive h n then points (areaWindow n) else ∅

theorem activeRegion_measurable (h : PlaneField) (n : ℕ) : MeasurableSet (activeRegion h n) := by
  unfold activeRegion
  split_ifs
  · exact (areaWindow n).isOpen.measurableSet
  · exact MeasurableSet.empty

def trimArea (h : PlaneField) (μ : Measure ℂ) : ℕ → Measure ℂ
  | 0 => μ
  | n + 1 => if areaActive h n then (trimArea h μ n).restrict (points (areaWindow n))ᶜ
      else trimArea h μ n

theorem measurable_measure_restrict {E : Set ℂ} (hE : MeasurableSet E) :
    Measurable (fun μ : Measure ℂ => μ.restrict E) := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  simpa only [Measure.restrict_apply hB] using Measure.measurable_coe (hB.inter hE)

theorem measurable_trimArea {M : PlaneField → Measure ℂ} (hM : Measurable M) (n : ℕ) :
    Measurable (fun h => trimArea h (M h) n) := by
  induction n with
  | zero => exact hM
  | succ n ih =>
    exact (((measurable_measure_restrict (areaWindow n).isOpen.measurableSet.compl).comp ih).ite
      (measurableSet_areaActive n) ih)

theorem trimArea_eq (h : PlaneField) (μ : Measure ℂ) (n : ℕ) :
    trimArea h μ n = μ.restrict (⋂ j < n, (activeRegion h j)ᶜ) := by
  induction n with
  | zero => simp [trimArea]
  | succ n ih =>
    have he : (⋂ j < n + 1, (activeRegion h j)ᶜ) =
        (activeRegion h n)ᶜ ∩ ⋂ j < n, (activeRegion h j)ᶜ := by
      ext z
      simp only [mem_iInter, mem_inter_iff]
      constructor
      · intro hz
        exact ⟨hz n (by omega), fun j hj => hz j (by omega)⟩
      · rintro ⟨hn, hz⟩ j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact hz j hj
        · exact hn
    rw [he]
    by_cases ha : areaActive h n
    · rw [trimArea, if_pos ha, ih, Measure.restrict_restrict
        (show MeasurableSet (points (areaWindow n))ᶜ from (areaWindow n).isOpen.measurableSet.compl)]
      simp only [activeRegion, if_pos ha]
    · rw [trimArea, if_neg ha]
      simpa only [activeRegion, if_neg ha, compl_empty, univ_inter] using ih

def areaPiece (h : PlaneField) (n : ℕ) : Measure ℂ :=
  if areaActive h n then trimArea h (localArea h n) n else 0

theorem measurable_areaPiece (n : ℕ) : Measurable (fun h => areaPiece h n) :=
  (measurable_trimArea (measurable_localArea n) n).ite (measurableSet_areaActive n) measurable_const

def gluedArea (h : PlaneField) : Measure ℂ := Measure.sum (areaPiece h)

theorem measurable_gluedArea : Measurable gluedArea := by
  apply Measure.measurable_of_measurable_coe
  intro E hE
  simp only [gluedArea, Measure.sum_apply _ hE]
  exact Measurable.ennreal_tsum fun n => (Measure.measurable_coe hE).comp (measurable_areaPiece n)

theorem gluedArea_eq {h : PlaneField} {ν : Measure ℂ}
    (he : ∀ n, areaActive h n → localArea h n = ν.restrict (points (areaWindow n)))
    (hcover : ∀ᵐ z ∂ν, z ∈ ⋃ n, activeRegion h n) : gluedArea h = ν := by
  have hp (n : ℕ) : areaPiece h n = ν.restrict (disjointed (activeRegion h) n) := by
    rw [disjointed_eq_inter_compl]
    by_cases ha : areaActive h n
    · rw [areaPiece, if_pos ha, he n ha, trimArea_eq,
        Measure.restrict_restrict (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
          (activeRegion_measurable h j).compl)]
      simp only [activeRegion, if_pos ha]
      rw [inter_comm]
    · simp only [areaPiece, if_neg ha, activeRegion, empty_inter, Measure.restrict_empty]
  rw [gluedArea, funext hp, ← Measure.restrict_iUnion (disjoint_disjointed _)
    (fun n => MeasurableSet.disjointed (fun j => activeRegion_measurable h j) n), iUnion_disjointed]
  exact Measure.restrict_eq_self_of_ae_mem hcover

end CriticalFK.P54
