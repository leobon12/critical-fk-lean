import CriticalFK.P1237Var
import CriticalFK.P1237Cond

/-! P1237: in one random cell with a full record, the field on a test is, in mean square, a
finite recorded choice of tests supported in the cell plus a recorded variable. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1237
open S10 P801

variable {Ω : Type} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

theorem one_cell {U : Window} (hU : Bornology.IsBounded (points U)) {A : Set Ω}
    {h g : Ω → Fld U} {O : Ω → Window} (hr : FullRecordOn 𝒢 P U A h g O)
    (h2 : ∀ φ : Test U, MemLp (fun ω => h ω φ) 2 P) (φ : Test U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (ψ : Fin N → Test U) (C : Fin N → Set Ω) (Y : Ω → ℝ),
      (∀ i, MeasurableSet[𝒢] (C i) ∧ C i ⊆ A ∧ tsupport (ψ i) ⊆ tsupport φ ∧
        ∀ ω ∈ C i, tsupport (ψ i) ⊆ points (O ω)) ∧
      Measurable[𝒢] Y ∧ MemLp Y 2 P ∧
      ∫ ω in A, (h ω φ - ((∑ i, (C i).indicator (fun ω => h ω (ψ i)) ω) + Y ω)) ^ 2 ∂P ≤ ε := by
  obtain ⟨e, he⟩ := exists_surjective_nat (Finset ℕ × ℕ)
  set ψ : ℕ → Test U := fun n => cutT (e n) φ with hψ
  set G : ℕ → Set Ω := fun n => A ∩ ({ω | (P201.fu (e n).1 : Set ℂ) ⊆ points (O ω)} ∩
    {ω | P201.gv (points (O ω ⊓ U)) (φ - ψ n) ≤ ε / 2}) with hG
  have hGm : ∀ n, MeasurableSet[𝒢] (G n) := fun n => hr.success.inter
    ((hr.om (P201.meas_sub (P201.fu (e n).1).isOpen)).inter
      (((P201.meas_gv hU (φ - ψ n)).comp hr.om) measurableSet_Iic))
  set C : ℕ → Set Ω := disjointed G with hC
  have hCm : ∀ n, MeasurableSet[𝒢] (C n) := fun n => MeasurableSet.disjointed hGm n
  have hCG : ∀ n, C n ⊆ G n := fun n => disjointed_subset G n
  have hCA : ∀ n, C n ⊆ A := fun n => (hCG n).trans inter_subset_left
  have hdis : ∀ {i j : ℕ} {ω : Ω}, ω ∈ C i → ω ∈ C j → i = j := fun {i j ω} hi hj => by
    by_contra hne
    exact (disjoint_left.1 (disjoint_disjointed G hne)) hi hj
  have hcov : ∀ᵐ ω ∂P, ω ∈ A → ∃ n, ω ∈ C n := by
    filter_upwards [hr.sub] with ω hω hA
    obtain ⟨p, hp1, hp2⟩ := exists_cutT hU (hω hA) φ (half_pos hε)
    obtain ⟨n, rfl⟩ := he p
    have : ω ∈ ⋃ n, G n := mem_iUnion.2 ⟨n, hA, hp1, by
      show P201.gv (points (O ω ⊓ U)) (φ - ψ n) ≤ ε / 2
      rw [inf_eq_left.2 (hω hA)]; exact hp2⟩
    rw [← iUnion_disjointed] at this
    exact mem_iUnion.1 this
  have hres := fun n => residual_sq hU hr (hCA n) (hCm n) (φ - ψ n) (h2 _) (half_pos hε).le
    fun ω hω => (hCG n hω).2.2
  have hAm := hr.le _ hr.success
  have hCM : ∀ n, MeasurableSet (C n) := fun n => hr.le _ (hCm n)
  -- the part which is not reached by the first `N` choices
  set T : ℕ → Set Ω := fun N => A \ ⋃ i : Fin N, C i with hT
  have hTm : ∀ N, MeasurableSet (T N) := fun N =>
    hAm.diff (MeasurableSet.iUnion fun i => hCM i)
  have htail : Tendsto (fun N => ∫ ω in T N, h ω φ ^ 2 ∂P) atTop (𝓝 0) := by
    have hanti : Antitone T := fun M N hMN ω hω => ⟨hω.1, fun hM => hω.2 (by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hM
      exact mem_iUnion.2 ⟨⟨i, i.2.trans_le hMN⟩, hi⟩)⟩
    have h1 := tendsto_setIntegral_of_antitone (μ := P) (f := fun ω => h ω φ ^ 2) hTm hanti
      ⟨0, (h2 φ).integrable_sq.integrableOn⟩
    have h0 : P (⋂ N, T N) = 0 := by
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hcov)
      have hω' := mem_iInter.1 hω
      intro hn
      obtain ⟨n, hn⟩ := hn (hω' 0).1
      exact (hω' (n + 1)).2 (mem_iUnion.2 ⟨⟨n, n.lt_succ_self⟩, hn⟩)
    rwa [setIntegral_measure_zero _ h0] at h1
  obtain ⟨N, hN⟩ := (htail.eventually (gt_mem_nhds (half_pos hε))).exists
  set Y : Ω → ℝ := fun ω => ∑ i : Fin N, (C i).indicator (fun ω => g ω (φ - ψ i)) ω with hY
  have hYm : Measurable[𝒢] Y := Finset.measurable_fun_sum _ fun i _ =>
    ((LQGMetric.measurable_distOn_apply _).comp hr.gm).indicator (hCm i)
  refine ⟨N, fun i => ψ i, fun i => C i, Y, fun i => ⟨hCm i, hCA i, cutT_sub _ _,
    fun ω hω => (cutT_supp _ _).trans (hCG i hω).2.1⟩, hYm,
    memLp_finsetSum _ fun i _ => (hres i).1, ?_⟩
  set r : ℕ → Ω → ℝ := fun n =>
    (C n).indicator fun ω => (h ω (φ - ψ n) - g ω (φ - ψ n)) ^ 2 with hrd
  have hri : ∀ n, Integrable (r n) P := fun n => by
    refine (((h2 (φ - ψ n)).indicator (hCM n)).sub (hres n).1).integrable_sq.congr
      (ae_of_all _ fun ω => ?_)
    by_cases k : ω ∈ C n
    · simp only [hrd, Pi.sub_apply, indicator_of_mem k]
    · simp only [hrd, Pi.sub_apply, indicator_of_notMem k]; ring
  have hti : Integrable ((T N).indicator fun ω => h ω φ ^ 2) P :=
    (h2 φ).integrable_sq.indicator (hTm N)
  have key : (A.indicator fun ω => (h ω φ -
      ((∑ i : Fin N, (C i).indicator (fun ω => h ω (ψ i)) ω) + Y ω)) ^ 2) =
      fun ω => (T N).indicator (fun ω => h ω φ ^ 2) ω + ∑ i : Fin N, r i ω := by
    funext ω
    by_cases k : ∃ i : Fin N, ω ∈ C i
    · obtain ⟨i, hi⟩ := k
      have hs : ∀ f : ℕ → Ω → ℝ, ∑ j : Fin N, (C j).indicator (f j) ω = f i ω := fun f => by
        rw [Finset.sum_eq_single i (fun j _ hj => indicator_of_notMem
          (fun hj' => hj (Fin.ext (hdis hj' hi))) _) (fun h => (h (Finset.mem_univ _)).elim),
          indicator_of_mem hi]
      have hT' : ω ∉ T N := fun h => h.2 (mem_iUnion.2 ⟨i, hi⟩)
      rw [indicator_of_mem (hCA i hi), indicator_of_notMem hT', zero_add]
      simp only [hY, hrd]
      rw [hs fun n ω => h ω (ψ n), hs fun n ω => g ω (φ - ψ n),
        hs fun n ω => (h ω (φ - ψ n) - g ω (φ - ψ n)) ^ 2, map_sub (h ω)]
      ring
    · have hs : ∀ f : ℕ → Ω → ℝ, ∑ j : Fin N, (C j).indicator (f j) ω = 0 := fun f =>
        Finset.sum_eq_zero fun j _ => indicator_of_notMem (fun h => k ⟨j, h⟩) _
      simp only [hY, hrd]
      rw [hs fun n ω => (h ω (φ - ψ n) - g ω (φ - ψ n)) ^ 2]
      by_cases hA : ω ∈ A
      · have hT' : ω ∈ T N := ⟨hA, fun h => k (mem_iUnion.1 h)⟩
        rw [indicator_of_mem hA, indicator_of_mem hT', hs fun n ω => h ω (ψ n),
          hs fun n ω => g ω (φ - ψ n)]
        ring
      · rw [indicator_of_notMem hA, indicator_of_notMem fun h => hA h.1, add_zero]
  have hsi : Integrable (fun ω => ∑ i : Fin N, r i ω) P := integrable_finsetSum _ fun i _ => hri i
  have e2 : ∫ ω, ∑ i : Fin N, r i ω ∂P = ∑ i : Fin N, ∫ ω, r i ω ∂P :=
    integral_finsetSum _ fun i _ => hri i
  have e1 : ∫ ω, ((T N).indicator (fun ω => h ω φ ^ 2) ω + ∑ i : Fin N, r i ω) ∂P =
      (∫ ω, (T N).indicator (fun ω => h ω φ ^ 2) ω ∂P) + ∫ ω, ∑ i : Fin N, r i ω ∂P :=
    integral_add hti hsi
  rw [← integral_indicator hAm, key]
  refine e1.trans_le ?_
  rw [e2, integral_indicator (hTm N)]
  have h5 : ∑ i : Fin N, ∫ ω, r i ω ∂P ≤ ε / 2 := by
    calc _ ≤ ∑ i : Fin N, ε / 2 * P.real (C i) := Finset.sum_le_sum fun i _ => by
          simp only [hrd]
          rw [integral_indicator (hCM i)]
          exact (hres i).2
      _ = ε / 2 * P.real (⋃ i : Fin N, C i) := by
          rw [← Finset.mul_sum, measureReal_iUnion_fintype
            (fun i j hij => disjoint_left.2 fun ω hi hj => hij (Fin.ext (hdis hi hj)))
            fun i => hCM i]
      _ ≤ ε / 2 := mul_le_of_le_one_right (half_pos hε).le measureReal_le_one
  linarith

end CriticalFK.P1237
