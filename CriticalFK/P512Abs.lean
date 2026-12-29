import CriticalFK.P512Ref
import CriticalFK.P512Typical
import CriticalFK.I01StatementsMainTangents

/-! P512: absolute continuity of the two-sided windows of the main tangent limits
(Lemma 10.12, pp. 182-183), without hypotheses. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P512
open I01 S08 P574 P576

/-- Records with finite positions at window `j`. -/
def FiniteTwo (j : ℕ) : Set S20.TangentRecord :=
  {w | ∀ b i, w.offsets j b i ∈ ({⊥,⊤}ᶜ : Set EReal)}

lemma finiteTwo_open (j : ℕ) : IsOpen (FiniteTwo j) := by
  unfold FiniteTwo
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun b => isOpen_iInter_of_finite fun i =>
    (Set.toFinite _).isClosed.isOpen_compl.preimage (continuous_offset j b i)

lemma pairObs_continuousOn (j κ : ℕ) : ContinuousOn (pairObs j κ) (FiniteTwo j) := by
  have h1 : ∀ b i, ContinuousOn (fun w : S20.TangentRecord => (w.offsets j b i).toReal)
      (FiniteTwo j) := fun b i =>
    EReal.continuousOn_toReal.comp (continuous_offset j b i).continuousOn fun w hw => hw b i
  exact ((continuousOn_pi.mpr fun i => h1 true i).prodMk
    ((continuous_cut κ).comp (continuous_window j true)).continuousOn).prodMk
    ((continuousOn_pi.mpr fun i => (h1 false i).neg).prodMk
      (continuous_flip.comp ((continuous_cut κ).comp (continuous_window j false))).continuousOn)

lemma pairObs_measurable (j κ : ℕ) : Measurable (pairObs j κ) := by
  have h1 : ∀ b i, Measurable (fun w : S20.TangentRecord => (w.offsets j b i).toReal) :=
    fun b i => measurable_ereal_toReal.comp (continuous_offset j b i).measurable
  exact ((measurable_pi_iff.mpr fun i => h1 true i).prodMk
    ((continuous_cut κ).comp (continuous_window j true)).measurable).prodMk
    ((measurable_pi_iff.mpr fun i => (h1 false i).neg).prodMk
      (continuous_flip.comp ((continuous_cut κ).comp (continuous_window j false))).measurable)

variable {c : S20.ScaleParameters} {buffers : S19.Buffers} {s : ℕ → S20.LargeParameters}
  {interval φ : ℕ → ℕ} {μ : Measure (MainTangentArray c.moment)}

/-- The sampled bases are tested times. -/
lemma typical_base (hf : PersistentFailure c buffers s interval) (n : ℕ) :
    ∀ᵐ x ∂S20.typicalLaw c (mainExperiment c buffers s interval) n,
      ∀ i, x.1.2 i ∈ mainCandidates c (s n) (interval n) := by
  set E := mainExperiment c buffers s interval
  have hPr : IsProbabilityMeasure (finiteBalancedLaw (s n).p) := P509.MainProbability_of _
  have h4 := hf n
  have hPE : finiteBalancedLaw (s n).p (S20.liftEvent c E n) ≠ 0 := fun h0 => by
    rw [show finiteBalancedLaw (s n).p (S20.liftEvent c (mainExperiment c buffers s interval) n)
      = 0 from h0] at h4
    exact absurd h4 (not_le.mpr (ENNReal.ofReal_pos.mpr (Real.exp_pos _)))
  have h5 : ∀ᵐ q ∂S20.liftedLaw c E n, ∀ i, q.2 i ∈ mainCandidates c (s n) (interval n) := by
    filter_upwards [P395.lift_support (P := finiteBalancedLaw (s n).p) (d := c.moment)
      (E := S20.liftEvent c E n) (bad := E.bad n) .of_discrete (fun _ => .of_discrete) hPE]
      with q hq i
    exact mainBad_candidates _ _ _ _ _ (hq.2 i)
  exact Measure.quasiMeasurePreserving_fst.ae h5

theorem pair_null_two (hs : S20.AdmissibleSequence c s) (hf : PersistentFailure c buffers s interval)
    (hμ : IsMainTangentExtraction c buffers s interval φ μ) (h : ℤ) (a : Fin c.moment) (j κ : ℕ)
    {A : Set (Half × Half)} (hA : MeasurableSet A) (hA0 : twoRef κ A = 0) :
    μ {w | w h a ∈ FiniteTwo j ∧ pairObs j κ (w h a) ∈ A} = 0 := by
  have hP : IsProbabilityMeasure μ := hμ.2.1
  let g : MainTangentArray c.moment → S20.TangentRecord := fun w => w h a
  have hgc : Continuous g := (continuous_apply a).comp (continuous_apply h)
  have hG : IsOpen (g ⁻¹' FiniteTwo j) := (finiteTwo_open j).preimage hgc
  have hpm : Measurable fun w => pairObs j κ (g w) := (pairObs_measurable j κ).comp hgc.measurable
  set Θ := (μ.restrict (g ⁻¹' FiniteTwo j)).map fun w => pairObs j κ (g w) with hΘ
  have hΘA : ∀ B, MeasurableSet B → Θ B = μ {w | g w ∈ FiniteTwo j ∧ pairObs j κ (g w) ∈ B} := by
    intro B hB
    rw [hΘ, Measure.map_apply hpm hB, Measure.restrict_apply (hpm hB)]
    congr 1; ext w; exact and_comm
  change μ {w | g w ∈ FiniteTwo j ∧ pairObs j κ (g w) ∈ A} = 0
  rw [← hΘA A hA]
  by_contra hne
  obtain ⟨K,hKA,hK,hK0⟩ := exists_compact_pos Θ hA hne
  have hKr : twoRef κ K = 0 := measure_mono_null hKA hA0
  refine hK0 (le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le)
  rw [zero_add]
  have hε' : (0:ℝ) < ε := hε
  obtain ⟨β,hβ,hrare⟩ := main_typical hs hf a h j κ hε'
  obtain ⟨W,hW,hKW,r₀,hr₀⟩ := raw_cond_two j κ hK hKr hβ
  have hev := hrare (fun n i => hit j κ (unitAt c (s n) h i) W)
    (fun n i => measurable_hit j κ _ hW.measurableSet) ?_
  · let O : Set (MainTangentArray c.moment) := {w | g w ∈ FiniteTwo j ∧ pairObs j κ (g w) ∈ W}
    have hO : IsOpen O := ((pairObs_continuousOn j κ).comp hgc.continuousOn
      fun w hw => hw).isOpen_inter_preimage hG hW
    have hKO : Θ K ≤ μ O := by
      rw [hΘA K hK.measurableSet]
      exact measure_mono fun w hw => ⟨hw.1,hKW hw.2⟩
    have hmeas : ∀ n, Measurable (S20.shiftedTangentReading c
        (mainExperiment c buffers s interval) n) := fun n => measurable_of_countable _
    have hprob : ∀ᶠ n in atTop, IsProbabilityMeasure (mainShiftLaw c buffers s interval (φ n)) := by
      filter_upwards [hμ.1.tendsto_atTop.eventually (typical_prob_main hs hf)] with n hn
      exact (Measure.isProbabilityMeasure_map_iff (hmeas _).aemeasurable).2 hn
    refine hKO.trans ((weak_open_le hμ.2.2 hP hprob hO).trans ?_)
    refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
    filter_upwards [hμ.1.tendsto_atTop.eventually hev] with n hn
    unfold mainShiftLaw
    rw [Measure.map_apply (hmeas _) hO.measurableSet]
    refine (measure_mono_ae ?_).trans (hn.trans (by rw [ENNReal.ofReal_coe_nnreal]))
    filter_upwards [typical_base hf (φ n)] with x hx hxO
    obtain ⟨-,hxW⟩ := hxO
    obtain ⟨u,hu,-⟩ := P509.candidate_iff _ _ _ _ (hx a)
    have hta : (x.1.2 a).toNat = u := by omega
    have hr : 0 ≤ unitAt c (s (φ n)) h x.2 := mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
    have hgx : g (S20.shiftedTangentReading c (mainExperiment c buffers s interval) (φ n) x) =
        S20.observeTangent x.1.1.path (u : ℤ) (unitAt c (s (φ n)) h x.2)
          (perAt (unitAt c (s (φ n)) h x.2)) := by rw [hu]; rfl
    rw [hgx, pairObs_letters _ _ hr, ← hta] at hxW
    exact hxW
  · filter_upwards [units_large hs h (le_max_left 1 r₀)] with n hn i hi
    have hr1 : 1 ≤ unitAt c (s n) h i := (le_max_left _ _).trans (hn i hi).1
    exact ⟨hit_dep j κ (by linarith) W, hr₀ _ ((le_max_right _ _).trans (hn i hi).1)⟩

lemma local_store (j : ℕ) (w : S20.TangentRecord) :
    S20.localWindow w j = store j (pairObs j (j+1) w) := by
  have h : pairObs j (j+1) w = (((fun i => (w.offsets j true i).toReal), cut (j+1) (w.windows j true)),
    ((fun i => -(w.offsets j false i).toReal), cut (j+1) (flip (w.windows j false)))) := by
    unfold pairObs; rw [cut_flip]
  rw [h, store_cut j (((fun i => (w.offsets j true i).toReal), w.windows j true),
    ((fun i => -(w.offsets j false i).toReal), flip (w.windows j false)))]
  refine Prod.ext (funext fun b => ?_) (funext fun b => funext fun t => funext fun a => ?_)
  · cases b
    · funext i; exact (neg_neg _).symm
    · rfl
  · cases b
    · show _ = flip (flip (w.windows j false)) _ a
      rw [flip_flip]; rfl
    · rfl

/-- Lemma 10.12, absolute continuity. -/
theorem L10_12_absoluteContinuity_actual_of : CriticalFK.I01.L10_12_absoluteContinuity_actual := by
  intro c buffers s interval φ μ hs hf hμ h a j M _
  refine Measure.AbsolutelyContinuous.mk fun A hA hA0 => ?_
  have hloc : Measurable fun w : S20.TangentRecord => S20.localWindow w j := by
    simp only [local_store]
    exact (measurable_store j).comp (pairObs_measurable j (j+1))
  have hg : Measurable fun w : MainTangentArray c.moment => w h a := by fun_prop
  unfold mainTangentWindowLaw mainTangentLaw
  rw [Measure.map_apply hloc hA, Measure.restrict_apply (hloc hA)]
  have hN : MeasurableSet {w : S20.TangentRecord | w ∈ FiniteTwo j ∧
      pairObs j (j+1) w ∈ store j ⁻¹' A} :=
    (finiteTwo_open j).measurableSet.inter (pairObs_measurable j (j+1) (measurable_store j hA))
  refine measure_mono_null (t := {w | w ∈ FiniteTwo j ∧ pairObs j (j+1) w ∈ store j ⁻¹' A}) ?_ ?_
  · rintro w ⟨hw,-,hbd⟩
    refine ⟨fun b i => ?_,?_⟩
    · obtain ⟨h1,h2⟩ := hbd b i
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
      constructor
      · intro h3; rw [h3] at h1
        exact absurd (le_bot_iff.mp h1) (by rw [← EReal.coe_neg]; exact EReal.coe_ne_bot _)
      · intro h3; rw [h3] at h2
        exact EReal.coe_ne_top _ (top_le_iff.mp h2)
    · show store j _ ∈ A
      rw [← local_store]; exact hw
  · rw [Measure.map_apply hg hN]
    exact pair_null_two hs hf hμ h a j (j+1) (measurable_store j hA) (store_null j hA hA0)

end CriticalFK.P512
