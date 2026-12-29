import CriticalFK.P1699Pair

/-! P1816: the density which makes the two rooted disks of a cut record independent unit disks is a constant times s^4. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical ProbabilityTheory
namespace CriticalFK.P1816
open ST3 S08 S48 P495 P1699

def factor : ℝ := 2 / P494.cp
theorem factor_pos : 0 < factor := div_pos two_pos P494.cp_pos

/-- The density in the length of the loop in the sphere of area 1. -/
def dens (x : CutRecord × ℝ) : ℝ≥0∞ := ENNReal.ofReal (factor * x.1.2.1.1.1 ^ 4)

theorem dens_measurable' : Measurable dens := by unfold dens; fun_prop

/-- The record with its disks in one window of lengths. -/
theorem window_int {J : Measure CutRecord} [SFinite J] (j₂ : J.map recordPair = pairsLaw) {G : P494.Seen → ℝ≥0∞}
    (hG : Measurable G) (n : ℕ) : ∫⁻ x in {x | x.1.2.1.1.1 ∈ win n}, G (P494.view (recordPair x.1, x.2)) ∂(J.prod P494.unif) =
      ∫⁻ y, P494.weight (win n) (y.1.totalArea + y.2.totalArea) * G (P494.place y) ∂twoDisks := by
  have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have m1 : Measurable fun x : CutRecord × ℝ => (recordPair x.1, x.2) := (measurable_recordPair.comp measurable_fst).prodMk measurable_snd
  have a1 : ((recordWindow J (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)).prod P494.unif).map (fun x : CutRecord × ℝ => (recordPair x.1, x.2)) =
      (S48.pairWindow (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)).prod P494.unif := by
    have sw : SFinite (recordWindow J (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) := by unfold recordWindow; infer_instance
    rw [← recordWindow_pair j₂]
    have := (Measure.map_prod_map (recordWindow J (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) P494.unif measurable_recordPair measurable_id).symm
    rw [Measure.map_id] at this
    exact this
  have a2 := P494.view_law (b := (n : ℝ) + 1) hn
  have a3 : (recordWindow J (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)).prod P494.unif = (J.prod P494.unif).restrict ({r | r.2.1.1.1 ∈ win n} ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]; rfl
  have a4 : ({r : CutRecord | r.2.1.1.1 ∈ win n} ×ˢ (univ : Set ℝ)) = {x : CutRecord × ℝ | x.1.2.1.1.1 ∈ win n} := by ext x; simp
  rw [a4] at a3
  rw [← a3]
  rw [← a1, Measure.map_map P494.measurable_view m1] at a2
  have a5 := P494.limit_integral (J := win n) measurableSet_Icc hG
  refine Eq.trans ?_ a5
  rw [show P494.limitLaw (win n) = _ from a2.symm, lintegral_map hG (P494.measurable_view.comp m1)]
  rfl

theorem win_mono : Monotone win := fun a b h => Icc_subset_Icc
  (one_div_le_one_div_of_le (by positivity) (by have : (a : ℝ) ≤ b := by exact_mod_cast h
                                                linarith)) (by have : (a : ℝ) ≤ b := by exact_mod_cast h
                                                               linarith)

/-- **The law of the disks under the density.** -/
theorem disks_int {J : Measure CutRecord} [SFinite J] (j₂ : J.map recordPair = pairsLaw) (hv : ∀ᵐ r ∂J, 0 < r.2.1.1.1)
    {f : LoopDisk × LoopDisk → ℝ≥0∞} (hf : Measurable f) : ∫⁻ x, dens x * f (diskPair x) ∂(J.prod P494.unif) = ∫⁻ y, f y ∂twoDisks := by
  have hv' : ∀ᵐ x ∂J.prod P494.unif, x ∈ ⋃ n, {x : CutRecord × ℝ | x.1.2.1.1.1 ∈ win n} :=
    (Measure.quasiMeasurePreserving_fst.ae hv).mono fun x hx => by
      obtain ⟨n, hn⟩ := win_cover hx; exact mem_iUnion.2 ⟨n, hn⟩
  have hw : ∀ᵐ y ∂twoDisks, y ∈ ⋃ n, {y : LoopDisk × LoopDisk | 1 / Real.sqrt (y.1.totalArea + y.2.totalArea) ∈ win n} :=
    positive_area.mono fun y hy => by
      obtain ⟨n, hn⟩ := win_cover (t := 1 / Real.sqrt (y.1.totalArea + y.2.totalArea)) (by positivity)
      exact mem_iUnion.2 ⟨n, hn⟩
  have mA : Measurable fun y : LoopDisk × LoopDisk => 1 / Real.sqrt (y.1.totalArea + y.2.totalArea) :=
    P494.measurable_scaleOf
  have d1 : Directed (· ⊆ ·) fun n => {x : CutRecord × ℝ | x.1.2.1.1.1 ∈ win n} :=
    Monotone.directed_le fun a b h x hx => win_mono h hx
  have d2 : Directed (· ⊆ ·) fun n => {y : LoopDisk × LoopDisk | 1 / Real.sqrt (y.1.totalArea + y.2.totalArea) ∈ win n} :=
    Monotone.directed_le fun a b h x hx => win_mono h hx
  rw [← Measure.restrict_eq_self_of_ae_mem hv', ← Measure.restrict_eq_self_of_ae_mem hw,
    setLIntegral_iUnion_of_directed _ d1, setLIntegral_iUnion_of_directed _ d2]
  refine iSup_congr fun n => ?_
  let G : P494.Seen → ℝ≥0∞ := fun q => ENNReal.ofReal (factor * q.1.1 ^ 4) * f q.2
  have hG : Measurable G := (by fun_prop : Measurable fun q : P494.Seen => ENNReal.ofReal (factor * q.1.1 ^ 4)).mul (hf.comp measurable_snd)
  have e := window_int j₂ hG n
  have e1 : ∀ x : CutRecord × ℝ, G (P494.view (recordPair x.1, x.2)) = dens x * f (diskPair x) := fun x => by
    rw [diskPair_view]; rfl
  simp only [e1] at e
  have hS : MeasurableSet {y : LoopDisk × LoopDisk | 1 / Real.sqrt (y.1.totalArea + y.2.totalArea) ∈ win n} := mA measurableSet_Icc
  rw [e, ← lintegral_indicator hS]
  refine lintegral_congr_ae (positive_area.mono fun y hy => ?_)
  let S := y.1.totalArea + y.2.totalArea
  change P494.weight (win n) S * (ENNReal.ofReal (factor * (1 / Real.sqrt S) ^ 4) * f y) = _
  have hS : 0 < S := hy
  by_cases hm : 1 / Real.sqrt S ∈ win n
  · rw [indicator_of_mem (show y ∈ {y : LoopDisk × LoopDisk | 1 / Real.sqrt (y.1.totalArea + y.2.totalArea) ∈ win n} from hm),
      P494.weight, indicator_of_mem hm, Pi.one_apply, mul_one, ← mul_assoc, ← ENNReal.ofReal_mul (by have := P494.cp_pos; positivity)]
    have h4 : Real.sqrt S ^ 4 = S ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hS.le]
    have : P494.cp / 2 * S ^ 2 * (factor * (1 / Real.sqrt S) ^ 4) = 1 := by
      have := P494.cp_pos.ne'
      rw [div_pow, one_pow, h4, factor]; field_simp
    rw [this, ENNReal.ofReal_one, one_mul]
  · rw [indicator_of_notMem (show y ∉ {y : LoopDisk × LoopDisk | 1 / Real.sqrt (y.1.totalArea + y.2.totalArea) ∈ win n} from hm),
      P494.weight, indicator_of_notMem hm, mul_zero, zero_mul]

/-- **The records with this density** (`P1699.reweighted` with the density named). -/
theorem reweighted {J : Measure CutRecord} [SFinite J] (j₂ : J.map recordPair = pairsLaw) (hv : ∀ᵐ r ∂J, 0 < r.2.1.1.1) :
    IsProbabilityMeasure ((J.prod P494.unif).withDensity dens) ∧ ((J.prod P494.unif).withDensity dens).map diskPair = twoDisks ∧
      (J.prod P494.unif).withDensity dens ≪ J.prod P494.unif ∧ J.prod P494.unif ≪ (J.prod P494.unif).withDensity dens := by
  have m := diskPair_measurable
  have e : ((J.prod P494.unif).withDensity dens).map diskPair = twoDisks := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf m]
    exact (lintegral_withDensity_eq_lintegral_mul _ dens_measurable' (hf.comp m)).trans (disks_int j₂ hv hf)
  refine ⟨(Measure.isProbabilityMeasure_map_iff m.aemeasurable).1 (by rw [e]; infer_instance), e, withDensity_absolutelyContinuous _ _,
    withDensity_absolutelyContinuous' dens_measurable'.aemeasurable ?_⟩
  exact (Measure.quasiMeasurePreserving_fst.ae hv).mono fun x hx =>
    (ENNReal.ofReal_pos.2 (mul_pos factor_pos (pow_pos hx 4))).ne'

end CriticalFK.P1816
#print axioms CriticalFK.P1816.reweighted
