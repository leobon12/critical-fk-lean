import CriticalFK.P203Campbell
import CriticalFK.P203MixedDisk

/-! Exact first-moment and finite-window reductions for the wall marginal.
The spanning windows below live on Wall, never on the retained sample. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1024
open S10 P203

theorem wallCampbell_ae {Q : Measure WallSample} {P : PalmSample → Prop}
    (hP : MeasurableSet {x | P x})
    (h : ∀ᵐ x ∂Q, ∀ W, Occurs x.2 W → P (x, W)) :
    ∀ᵐ x ∂wallCampbell Q, P x := by
  apply Measure.ae_sum_iff.2
  intro n
  have hm : Measurable (fun x : WallSample => (x, selectedWall x.2 n)) :=
    measurable_id.prodMk ((measurable_selectedWall n).comp measurable_snd)
  apply (ae_map_iff hm.aemeasurable hP).2
  filter_upwards [ae_restrict_of_ae h,
    ae_restrict_mem ((measurableSet_wallSlot n).preimage measurable_snd)] with x hx hn
  exact hx _ ⟨n, occupied_selectedWall hn⟩

theorem wallCampbell_marginal_apply (Q : Measure WallSample)
    {B : Set S10.Wall} (hB : MeasurableSet B) :
    ((wallCampbell Q).map Prod.snd) B = ∫⁻ x, wallCounting x.2 B ∂Q := by
  rw [Measure.map_apply measurable_snd hB, wallCampbell,
    Measure.sum_apply _ (hB.preimage measurable_snd)]
  have hs (n : ℕ) : MeasurableSet {x : WallSample | (x.2 n).isSome} :=
    (measurableSet_wallSlot n).preimage measurable_snd
  have he (S : WallSystem) : wallCounting S B =
      ∑' n : ℕ, {x : WallSample | (x.2 n).isSome}.indicator
        (fun x => B.indicator (fun _ => (1 : ℝ≥0∞)) (selectedWall x.2 n))
          (default, S) := by
    simp only [wallCounting, Measure.sum_apply _ hB]
    apply tsum_congr
    intro n
    by_cases hn : (S n).isSome <;> simp [hn, Measure.dirac_apply' _ hB]
    rfl
  have he' (x : WallSample) : wallCounting x.2 B =
      ∑' n : ℕ, {x : WallSample | (x.2 n).isSome}.indicator
        (fun x => B.indicator (fun _ => (1 : ℝ≥0∞)) (selectedWall x.2 n)) x := he x.2
  simp_rw [he']
  rw [lintegral_tsum]
  · apply tsum_congr
    intro n
    have hm : Measurable (fun x : WallSample => (x, selectedWall x.2 n)) :=
      measurable_id.prodMk ((measurable_selectedWall n).comp measurable_snd)
    rw [Measure.map_apply hm (hB.preimage measurable_snd),
      lintegral_indicator (hs n)]
    have hsel : Measurable (fun x : WallSample => selectedWall x.2 n) :=
      (measurable_selectedWall n).comp measurable_snd
    convert (lintegral_indicator_const_comp
      (μ := Q.restrict {x : WallSample | (x.2 n).isSome}) hsel hB (1 : ℝ≥0∞)).symm
      using 1 <;> simp only [one_mul] <;> rfl
  · intro n
    exact (((measurable_const.indicator hB).comp
      ((measurable_selectedWall n).comp measurable_snd)).indicator (hs n)).aemeasurable

theorem ennreal_le_one_add_sq (a : ℝ≥0∞) : a ≤ 1 + a ^ 2 := by
  by_cases ha : a ≤ 1
  · exact ha.trans le_self_add
  · have ha' : 1 ≤ a := le_of_not_ge ha
    calc
      a = a * 1 := (mul_one a).symm
      _ ≤ a * a := mul_le_mul le_rfl ha' (by positivity) (by positivity)
      _ ≤ 1 + a ^ 2 := by rw [pow_two]; exact le_add_self

theorem finite_first_moment_of_second {X : Type} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ≥0∞}
    (h : (∫⁻ x, f x ^ 2 ∂μ) < ∞) :
    (∫⁻ x, f x ∂μ) < ∞ := by
  apply lt_of_le_of_lt (lintegral_mono fun x => ennreal_le_one_add_sq (f x))
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  exact ENNReal.add_lt_top.mpr ⟨by simp, h⟩

theorem sigmaFinite_wall_marginal {Q : Measure WallSample}
    (B : ℕ → Set S10.Wall) (hm : ∀ n, MeasurableSet (B n))
    (hfinite : ∀ n, (∫⁻ x, wallCounting x.2 (B n) ∂Q) < ∞)
    (hcover : ∀ᵐ x ∂Q, ∀ W, Occurs x.2 W → ∃ n, W ∈ B n) :
    SigmaFinite ((wallCampbell Q).map Prod.snd) := by
  let μ := (wallCampbell Q).map Prod.snd
  let Z := (⋃ n, B n)ᶜ
  have hZ : μ Z = 0 := by
    rw [Measure.map_apply measurable_snd (MeasurableSet.iUnion hm).compl]
    apply measure_eq_zero_iff_ae_notMem.2
    have hPc : MeasurableSet {x : PalmSample | ∃ n, x.2 ∈ B n} := by
      have he : {x : PalmSample | ∃ n, x.2 ∈ B n} =
          Prod.snd ⁻¹' ⋃ n, B n := by ext x; simp
      rw [he]
      exact (MeasurableSet.iUnion hm).preimage measurable_snd
    filter_upwards [wallCampbell_ae hPc hcover] with x hx
    rcases hx with ⟨n, hn⟩
    exact fun h => h (mem_iUnion.mpr ⟨n, hn⟩)
  have hmass (n : ℕ) : μ (Z ∪ B n) < ∞ := by
    apply lt_of_le_of_lt (measure_union_le _ _)
    rw [hZ, zero_add, wallCampbell_marginal_apply Q (hm n)]
    exact hfinite n
  have hspan : (⋃ n, Z ∪ B n) = univ := by
    ext W
    simp only [mem_iUnion, mem_union, exists_or, exists_const, mem_univ, iff_true]
    exact em (W ∈ ⋃ n, B n) |>.elim
      (fun h => Or.inr (mem_iUnion.mp h)) (fun h => Or.inl h)
  exact (show μ.FiniteSpanningSetsIn univ from
    ⟨fun n => Z ∪ B n, fun _ => mem_univ _, hmass, hspan⟩).sigmaFinite

end CriticalFK.P1024
