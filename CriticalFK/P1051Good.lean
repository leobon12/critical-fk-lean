import CriticalFK.P615Bound
import CriticalFK.P938Loops

/-! P1051, 3: the loop of depth `n` is a Borel function of the collection, and a Borel set of good cores for all perimeters. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1051
open S49 ST3 P615

local instance : PolishSpace LoopCollection := collection_polish
local instance : PolishSpace Loop := loop_polish

theorem dirac_inj {L M : Loop} (h : (Measure.dirac L : Measure Loop) = Measure.dirac M) : L = M := by
  by_contra hne
  have h1 := congrArg (fun μ : Measure Loop => μ {L}) h
  simp only [Measure.dirac_apply' _ (measurableSet_singleton L)] at h1
  simp [Ne.symm hne] at h1

/-- **The loop.** -/
theorem exists_loop (hc : E2_count) (n : ℕ) :
    ∃ f : LoopCollection → Loop, Measurable f ∧ ∀ Γ L, counting (aroundAt n) Γ = Measure.dirac L → f Γ = L := by
  let G : Set (LoopCollection × Loop) := {x | counting (aroundAt n) x.1 = Measure.dirac x.2}
  have mG : MeasurableSet G := P938.Lp.measurableSet_eq_measure ((hc.2.1 n).comp measurable_fst) (Measure.measurable_dirac.comp measurable_snd)
    fun x k => prob_le_one.trans_lt ENNReal.one_lt_top
  have : Nonempty Loop := ⟨Quot.mk _ (ContinuousMap.const _ pole)⟩
  exact (graph_measurable mG (fun Γ L M h h' => dirac_inj (h.symm.trans h')) Prod.snd measurable_snd).2

theorem measurable_per : Measurable per :=
  ((Measure.measurable_coe MeasurableSet.univ).comp (P601.measurable_circleLen.comp measurable_fst)).ennreal_toReal

theorem ae_per : ∀ᵐ y ∂coreLaw 1, per y = 1 := by
  have hs : SFinite (discLaw 2 1) := (P601.E1_marks_of 1 one_pos).1
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (P601.E1_marks_of 1 one_pos).2.1] with y hy
  show (circleLen 2 y.1 univ).toReal = 1
  rw [hy.1.2.1]; simp

/-- **One Borel set for all perimeters**, for a property which does not see constants. -/
theorem exists_full {P : Core → Prop} (hP : ∀ c y, P y → P (shiftCore c y)) (h1 : ∀ᵐ y ∂coreLaw 1, P y) : ∃ E, Full E ∧ ∀ y ∈ E, P y := by
  obtain ⟨N, hN, mN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
  let F : Core → Core := fun y => shiftCore (-Real.log (per y)) y
  have mF : Measurable F := measurable_shiftCore_pair.comp ((Real.measurable_log.comp measurable_per).neg.prodMk measurable_id)
  have mE : MeasurableSet (F ⁻¹' Nᶜ) := mF mN.compl
  refine ⟨F ⁻¹' Nᶜ, ⟨mE, fun l hl => ?_⟩, fun y hy => ?_⟩
  · have e := coreLaw_scale one_pos hl
    rw [mul_one] at e
    rw [e]
    refine Measure.ae_smul_measure ((ae_map_iff (measurable_shiftCore _).aemeasurable mE).2 ?_) _
    have h2 : ∀ᵐ y ∂coreLaw 1, y ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
    filter_upwards [h2, ae_per] with y hy hp
    show shiftCore (-Real.log (per (shiftCore (Real.log l) y))) (shiftCore (Real.log l) y) ∈ Nᶜ
    rw [per_shift, hp, mul_one, Real.log_exp, shiftCore_back]; exact hy
  · have h3 : P (F y) := not_not.1 fun hh => hy (hN hh)
    have h4 := hP (-(-Real.log (per y))) _ h3
    rwa [show shiftCore (-(-Real.log (per y))) (F y) = y from shiftCore_back _ _] at h4

/-- What is needed of a core. -/
def Nice (n : ℕ) (y : Core) : Prop := y.2.IsSimpleDisjoint ∧ ∃ L, counting (aroundAt n) y.2 = Measure.dirac L ∧
  (flat L.trace).Nonempty ∧ ∀ p ∈ flat L.trace, ∃ O I, Hole n y L p O I

theorem nice_shift {n : ℕ} (c : ℝ) (y : Core) (h : Nice n y) : Nice n (shiftCore c y) := by
  obtain ⟨h1, L, h2, h3, h4⟩ := h
  exact ⟨h1, L, h2, h3, fun p hp => by obtain ⟨O, I, H⟩ := h4 p hp; exact ⟨_, _, hole_shift H c⟩⟩

theorem occ_of_count {n : ℕ} {Γ : LoopCollection} {L : Loop} (h : counting (aroundAt n) Γ = Measure.dirac L) :
    (∃ i : Occurrence Γ, occurrenceLoop i = L) ∧ (Γ, L) ∈ aroundAt n := by
  have mS : MeasurableSet ({L} : Set Loop) := measurableSet_singleton L
  have h1 : counting (aroundAt n) Γ {L} = 1 := by rw [h, Measure.dirac_apply' _ mS]; simp
  rw [counting, Measure.restrict_apply mS] at h1
  constructor
  · by_contra hn
    have h0 : S08.loopCounting Γ {L} = 0 := by
      rw [S08.loopCounting, Measure.sum_apply _ mS, ENNReal.tsum_eq_zero]
      intro i
      rw [Measure.dirac_apply' _ mS, indicator_of_notMem]
      exact fun hi => hn ⟨i, hi⟩
    rw [measure_mono_null inter_subset_left h0] at h1
    exact zero_ne_one h1
  · by_contra hn
    have : ({L} : Set Loop) ∩ {K | (Γ, K) ∈ aroundAt n} = ∅ := by
      ext K; simp only [mem_inter_iff, mem_singleton_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨rfl, hK⟩; exact hn hK
    rw [this, measure_empty] at h1
    exact zero_ne_one h1

theorem occ_finite_point {Γ : LoopCollection} (i : Occurrence Γ) : (flat (occurrenceLoop i).trace).Nonempty := by
  by_contra hn
  have hT : (occurrenceLoop i).trace ⊆ {pole} := fun y hy => by
    induction y using OnePoint.rec with
    | infty => rfl
    | coe z => exact absurd ⟨z, hy⟩ hn
  have h1 : 0 < Metric.diam (occurrenceLoop i).trace := i.val.1.property
  rw [Metric.diam_subsingleton (subsingleton_singleton.anti hT)] at h1
  exact lt_irrefl _ h1

theorem ae_nice (hh : HoleAll) (hc : E2_count) (n : ℕ) : ∀ᵐ y ∂coreLaw 1, Nice n y := by
  have hs : SFinite (discLaw 2 1) := (P601.E1_marks_of 1 one_pos).1
  have h0 : ∀ᵐ Γ ∂nest, Γ.IsSimpleDisjoint ∧ ∃ L, counting (aroundAt n) Γ = Measure.dirac L := by
    filter_upwards [hc.2.2.1, hc.2.2.2] with Γ h1 h2
    exact ⟨h1.1, (h2 n).exists⟩
  have h2 : ∀ᵐ y ∂coreLaw 1, y.2.IsSimpleDisjoint ∧ ∃ L, counting (aroundAt n) y.2 = Measure.dirac L :=
    (Measure.quasiMeasurePreserving_snd (μ := discLaw 2 1) (ν := nest)).ae h0
  filter_upwards [hh 1 one_pos, h2] with y h1 h2
  obtain ⟨h3, L, h4⟩ := h2
  obtain ⟨⟨i, rfl⟩, h6⟩ := occ_of_count h4
  refine ⟨h3, _, h4, occ_finite_point i, fun p hp => ?_⟩
  obtain ⟨O, I, H⟩ := h1 i h6.1 p hp
  exact ⟨O, I, ⟨i, rfl⟩, h6, H⟩

/-- **The good cores.** -/
theorem exists_good (hh : HoleAll) (hc : E2_count) (n : ℕ) : ∃ E, Full E ∧ ∀ y ∈ E, Nice n y :=
  exists_full nice_shift (ae_nice hh hc n)

end CriticalFK.P1051
