import CriticalFK.S08DefsProjective
import IGBlueprint.Lib.N21_2Projective
import LQGMetric.Papers.DFGPS.L2_17Core3B

/-! The projective coupling principle: convergence of all finite marginals in a Polish
space gives one coupling with almost sure convergence of every coordinate. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P166

/-- Extension of consistent finite marginals. -/
theorem exists_projective {E : Type} [MeasurableSpace E] [StandardBorelSpace E]
    (μ : (k : ℕ) → Measure (Fin k → E)) (hμ : ∀ k, IsProbabilityMeasure (μ k))
    (hc : ∀ k, (μ (k + 1)).map (fun x (i : Fin k) => x i.castSucc) = μ k) :
    ∃ Q : Measure (ℕ → E), IsProbabilityMeasure Q ∧
      ∀ k, Q.map (fun x (i : Fin k) => x i) = μ k := by
  have : ∀ n, IsProbabilityMeasure (μ n) := hμ
  have hne : ∀ n, Nonempty (Fin n → E) := fun n => (μ n).nonempty_of_neZero
  obtain ⟨ν, hν, hmarg, hcompat⟩ :=
    IGBlueprint.Lib.N21_2.exists_compatible_sequence μ (fun _ x i => x i.castSucc)
      (fun _ => Measurable.of_eval fun _ => measurable_pi_apply _) hc
  let read : (∀ n, Fin n → E) → ℕ → E := fun x i => x (i + 1) (Fin.last i)
  have hr : Measurable read := Measurable.of_eval fun i =>
    (measurable_pi_apply _).comp (measurable_pi_apply _)
  have agree : ∀ x : ∀ n, Fin n → E, (∀ n, (fun i : Fin n => x (n + 1) i.castSucc) = x n) →
      ∀ n (i : Fin n), read x i = x n i := by
    intro x hx n i
    have he : ∀ n, ∀ j, ∀ h : j < n, x (j + 1) (Fin.last j) = x n ⟨j, h⟩ := by
      intro n
      induction n with
      | zero => intro j hj; omega
      | succ n ih =>
        intro j hj
        by_cases hjn : j < n
        · exact (ih j hjn).trans (congrFun (hx n) ⟨j, hjn⟩).symm
        · have : j = n := by omega
          subst j; rfl
    exact he n i i.2
  refine ⟨ν.map read, inferInstance, fun n => ?_⟩
  rw [Measure.map_map (Measurable.of_eval fun _ => measurable_pi_apply _) hr, ← hmarg n]
  refine Measure.map_congr ?_
  filter_upwards [hcompat] with x hx
  funext i
  exact agree x hx n i

theorem projectiveCoupling : S08.ProjectiveCouplingPrinciple := by
  intro E _ _ _ _ μ ν hμ hν hμc hνc hlim
  choose M hM1 hM using fun n => exists_projective (μ n) (hμ n) (hμc n)
  obtain ⟨N, hN1, hN⟩ := exists_projective ν hν hνc
  let pr : (k : ℕ) → (ℕ → E) → Fin k → E := fun k x i => x i
  have hpc : ∀ k, Continuous (pr k) := fun k => continuous_pi fun i => continuous_apply _
  let M' : ℕ → ProbabilityMeasure (ℕ → E) := fun n => ⟨M n, hM1 n⟩
  let N' : ProbabilityMeasure (ℕ → E) := ⟨N, hN1⟩
  have hT : Tendsto M' atTop (𝓝 N') := by
    refine tendsto_of_forall_isOpen_le_liminf_nat' fun G hG => ?_
    -- open cylinders inside `G`
    let U : (k : ℕ) → Set (Fin k → E) := fun k => interior {y | ∀ x, pr k x = y → x ∈ G}
    have hU : ∀ k, pr k ⁻¹' U k ⊆ G := fun k x hx => interior_subset hx x rfl
    have hmono : Monotone fun k => pr k ⁻¹' U k := by
      refine monotone_nat_of_le_succ fun k x hx => ?_
      let r : (Fin (k + 1) → E) → Fin k → E := fun y i => y i.castSucc
      have hr : Continuous r := continuous_pi fun i => continuous_apply _
      refine interior_maximal ?_ (isOpen_interior.preimage hr) (show pr (k + 1) x ∈ r ⁻¹' U k from hx)
      intro y hy x' hx'
      exact interior_subset hy x' (by rw [← hx']; rfl)
    have hcup : ⋃ k, pr k ⁻¹' U k = G := by
      refine subset_antisymm (iUnion_subset hU) fun x hx => ?_
      obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.1 hG x hx
      obtain ⟨k, hk⟩ : ∃ k, ∀ i ∈ I, i < k := ⟨I.sup id + 1, fun i hi =>
        Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩
      refine mem_iUnion.2 ⟨k, ?_⟩
      have hO : IsOpen {y : Fin k → E | ∀ i : Fin k, (i : ℕ) ∈ I → y i ∈ u i} := by
        have : {y : Fin k → E | ∀ i : Fin k, (i : ℕ) ∈ I → y i ∈ u i} =
            ⋂ i : Fin k, {y | (i : ℕ) ∈ I → y i ∈ u i} := by ext; simp
        rw [this]
        refine isOpen_iInter_of_finite fun i => ?_
        by_cases hi : (i : ℕ) ∈ I
        · simp only [hi, true_imp_iff]; exact (hu i hi).1.preimage (continuous_apply i)
        · simp [hi]
      refine interior_maximal ?_ hO fun i hi => (hu i hi).2
      intro y hy x' hx'
      refine hsub fun i hi => ?_
      have := hy ⟨i, hk i hi⟩ hi
      rw [← hx'] at this; exact this
    change N G ≤ liminf (fun n => M n G) atTop
    rw [← hcup, hmono.measure_iUnion]
    refine iSup_le fun k => ?_
    have hk : Tendsto (β := ProbabilityMeasure (Fin k → E)) (fun n => ⟨μ n k, hμ n k⟩) atTop
        (𝓝 ⟨ν k, hν k⟩) :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 (hlim k).2.2
    have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hk
      (isOpen_interior : IsOpen (U k))
    change ν k (U k) ≤ liminf (fun n => μ n k (U k)) atTop at h1
    have hUm : MeasurableSet (U k) := isOpen_interior.measurableSet
    rw [← hN k, Measure.map_apply (hpc k).measurable hUm] at h1
    refine h1.trans (liminf_le_liminf (.of_forall fun n => ?_))
    change μ n k (U k) ≤ M n _
    rw [← hM n k, Measure.map_apply (hpc k).measurable hUm]
    exact measure_mono (subset_iUnion (fun k => pr k ⁻¹' U k) k)
  obtain ⟨Ω, _, _, Pr, hPr, Y, Z, hY, hZ, hYl, hZl, hYZ⟩ :=
    LQGMetric.DFGPS.L217.exists_skorokhod_representation_sb hT
  have hYm : Measurable fun ω n => Y n ω := Measurable.of_eval hY
  have hm : Measurable fun ω => ((fun n => Y n ω), Z ω) := hYm.prodMk hZ
  refine ⟨Pr.map fun ω => ((fun n => Y n ω), Z ω), inferInstance,
    fun n k => ?_, fun k => ?_, ?_⟩
  · have h1 : Measurable fun x : (ℕ → ℕ → E) × (ℕ → E) => fun i : Fin k => x.1 n i := by fun_prop
    rw [Measure.map_map h1 hm, ← hM n k, ← show Pr.map (Y n) = M n from hYl n,
      Measure.map_map (hpc k).measurable (hY n)]
    rfl
  · have h1 : Measurable fun x : (ℕ → ℕ → E) × (ℕ → E) => fun i : Fin k => x.2 i := by fun_prop
    rw [Measure.map_map h1 hm, ← hN k, ← show Pr.map Z = N from hZl,
      Measure.map_map (hpc k).measurable hZ]
    rfl
  · have hS : MeasurableSet {x : (ℕ → ℕ → E) × (ℕ → E) |
        ∀ i, Tendsto (fun n => x.1 n i) atTop (𝓝 (x.2 i))} := by
      have : {x : (ℕ → ℕ → E) × (ℕ → E) | ∀ i, Tendsto (fun n => x.1 n i) atTop (𝓝 (x.2 i))} =
          ⋂ i, {x | Tendsto (fun n => x.1 n i) atTop (𝓝 (x.2 i))} := by ext; simp
      rw [this]
      exact .iInter fun i => measurableSet_tendsto_fun (fun n => by fun_prop) (by fun_prop)
    rw [ae_map_iff hm.aemeasurable hS]
    exact .of_forall fun ω i => (tendsto_pi_nhds.1 (hYZ ω)) i

#print axioms projectiveCoupling
end CriticalFK.P166
