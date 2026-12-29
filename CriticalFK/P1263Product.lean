import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! P1263: events of a product law which read disjoint sets of coordinates, and the
union bound for the number of occurring events (no Chernoff bound is needed). -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
namespace CriticalFK.P1263

section Product
variable {ι X : Type*} [Fintype ι] [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- The event `A` reads only the coordinates in `I`. -/
def Reads (A : Set (ι → X)) (I : Finset ι) : Prop :=
  ∀ v w, (∀ i ∈ I, v i = w i) → (v ∈ A ↔ w ∈ A)

omit [Fintype ι] [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X] in
lemma Reads.preimage {A : Set (ι → X)} {I : Finset ι} (h : Reads A I) :
    A = (fun v (i : I) => v i) ⁻¹' ((fun v (i : I) => v i) '' A) := by
  refine Subset.antisymm (subset_preimage_image _ _) ?_
  rintro v ⟨w, hw, e⟩
  exact (h w v fun i hi => congrFun e ⟨i, hi⟩).1 hw

omit [Fintype ι] [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X] in
lemma reads_inter {A B : Set (ι → X)} {I J : Finset ι} (hA : Reads A I) (hB : Reads B J) :
    Reads (A ∩ B) (I ∪ J) := fun v w h =>
  and_congr (hA v w fun i hi => h i (Finset.mem_union_left _ hi))
    (hB v w fun i hi => h i (Finset.mem_union_right _ hi))

variable (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)]

lemma pi_inter {A B : Set (ι → X)} {I J : Finset ι} (hA : Reads A I) (hB : Reads B J)
    (hIJ : Disjoint I J) :
    Measure.pi μ (A ∩ B) = Measure.pi μ A * Measure.pi μ B := by
  have h0 : iIndepFun (fun i (v : ι → X) => v i) (Measure.pi μ) :=
    iIndepFun_pi (X := fun _ x => x) fun i => aemeasurable_id
  have h := h0.indepFun_finset I J hIJ fun i => measurable_pi_apply i
  rw [hA.preimage, hB.preimage]
  exact h.measure_inter_preimage_eq_mul _ _ (Set.to_countable _).measurableSet
    (Set.to_countable _).measurableSet

lemma pi_biInter_le {κ : Type*} (S : Finset κ) (A : κ → Set (ι → X)) (I : κ → Finset ι)
    (hA : ∀ l ∈ S, Reads (A l) (I l))
    (hI : ∀ l ∈ S, ∀ l' ∈ S, l ≠ l' → Disjoint (I l) (I l'))
    {δ : ℝ≥0∞} (hδ : ∀ l ∈ S, Measure.pi μ (A l) ≤ δ) :
    Reads (⋂ l ∈ S, A l) (S.biUnion I) ∧ Measure.pi μ (⋂ l ∈ S, A l) ≤ δ ^ S.card := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun v w _ => by simp, by simp⟩
  | insert a S ha ih =>
    obtain ⟨h1, h2⟩ := ih (fun l hl => hA l (Finset.mem_insert_of_mem hl))
      (fun l hl l' hl' => hI l (Finset.mem_insert_of_mem hl) l' (Finset.mem_insert_of_mem hl'))
      (fun l hl => hδ l (Finset.mem_insert_of_mem hl))
    have ha' := hA a (Finset.mem_insert_self a S)
    rw [Finset.set_biInter_insert, Finset.biUnion_insert]
    refine ⟨reads_inter ha' h1, ?_⟩
    rw [pi_inter μ ha' h1, Finset.card_insert_of_notMem ha, pow_succ']
    · exact mul_le_mul' (hδ a (Finset.mem_insert_self a S)) h2
    · rw [Finset.disjoint_biUnion_right]
      intro l hl
      exact hI a (Finset.mem_insert_self a S) l (Finset.mem_insert_of_mem hl)
        (by rintro rfl; exact ha hl)

end Product

/-- If events in one residue class modulo `m` occur together with probability at most
`δ ^ card`, then many occurring events are exponentially rare. -/
lemma count_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (M : Finset ℤ)
    (bad : ℤ → Set Ω) {m : ℕ} (hm : 0 < m) {δ : ℝ≥0∞} (hδ : δ ≤ 1) (ε : ℝ)
    (h : ∀ S ⊆ M, (∀ l ∈ S, ∀ l' ∈ S, l % (m : ℤ) = l' % (m : ℤ)) →
      μ (⋂ l ∈ S, bad l) ≤ δ ^ S.card) :
    μ {ω | ε * M.card ≤ ((M.filter fun l => ω ∈ bad l).card : ℝ)} ≤
      2 ^ M.card * δ ^ ⌈ε * M.card / m⌉₊ := by
  set k := ⌈ε * M.card / m⌉₊
  let F := M.powerset.filter fun S =>
    (∀ l ∈ S, ∀ l' ∈ S, l % (m : ℤ) = l' % (m : ℤ)) ∧ k ≤ S.card
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hsub : {ω | ε * M.card ≤ ((M.filter fun l => ω ∈ bad l).card : ℝ)} ⊆
      ⋃ S ∈ F, ⋂ l ∈ S, bad l := by
    intro ω hω
    set B := M.filter fun l => ω ∈ bad l
    have hmaps : ∀ l ∈ B, l % (m : ℤ) ∈ Finset.Ico (0 : ℤ) m := fun l _ =>
      Finset.mem_Ico.2 ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    have hsum := Finset.card_eq_sum_card_fiberwise hmaps
    have hex : ∃ r ∈ Finset.Ico (0 : ℤ) m,
        (B.card : ℝ) / m ≤ ((B.filter fun l => l % (m : ℤ) = r).card : ℝ) := by
      by_contra hc
      push Not at hc
      have h1 := Finset.sum_lt_sum_of_nonempty
        (Finset.nonempty_Ico.2 (by omega : (0 : ℤ) < m)) hc
      rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul] at h1
      have h2 : ((((m : ℤ) - 0).toNat : ℕ) : ℝ) = m := by simp
      rw [h2, mul_div_cancel₀ _ hm0.ne'] at h1
      have h3 : (B.card : ℝ) =
          ∑ r ∈ Finset.Ico (0 : ℤ) m, ((B.filter fun l => l % (m : ℤ) = r).card : ℝ) := by
        exact_mod_cast hsum
      linarith
    obtain ⟨r, -, hr⟩ := hex
    refine mem_biUnion (x := B.filter fun l => l % (m : ℤ) = r) ?_ ?_
    · refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_powerset.2
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)), ?_, ?_⟩)
      · intro l hl l' hl'
        rw [(Finset.mem_filter.1 hl).2, (Finset.mem_filter.1 hl').2]
      · refine Nat.ceil_le.2 (le_trans ?_ hr)
        exact div_le_div_of_nonneg_right hω hm0.le
    · exact mem_iInter₂.2 fun l hl =>
        (Finset.mem_filter.1 (Finset.mem_filter.1 hl).1).2
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  calc ∑ S ∈ F, μ (⋂ l ∈ S, bad l) ≤ ∑ _S ∈ F, δ ^ k := by
        refine Finset.sum_le_sum fun S hS => ?_
        obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hS
        exact (h S (Finset.mem_powerset.1 h1) h2).trans (pow_le_pow_right_of_le_one' hδ h3)
    _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_powerset M).le

/-- The numerical choice of the failure probability. -/
lemma numeric {m : ℕ} (hm : 0 < m) {c L ε : ℝ} (hc : 0 < c) (hL : 0 < L) (hε : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (M : ℕ) (x : ℝ), 0 ≤ x → c * x ≤ M →
      (2 : ℝ≥0∞) ^ M * ENNReal.ofReal (Real.exp (-A)) ^ ⌈ε * M / m⌉₊ ≤
        ENNReal.ofReal (Real.exp (-L * x)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨m / ε * (Real.log 2 + L / c), by positivity, fun M x hx hM => ?_⟩
  set A := m / ε * (Real.log 2 + L / c)
  have hA : 0 ≤ A := by positivity
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal (Real.exp (Real.log 2)) := by
    rw [Real.exp_log (by norm_num)]; simp
  rw [h2, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (by positivity), ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h3 : ε * M / m * A ≤ ⌈ε * M / m⌉₊ * A := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hA
  have h4 : ε * M / m * A = M * Real.log 2 + M * (L / c) := by
    simp only [A]; field_simp
  have h5 : L * x ≤ M * (L / c) := by
    rw [mul_div_assoc', le_div_iff₀ hc]; nlinarith
  nlinarith

end CriticalFK.P1263
