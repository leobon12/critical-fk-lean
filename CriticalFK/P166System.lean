import CriticalFK.P166Kernel
import CriticalFK.S08DefsLocalLimits

/-! Pairs of kernels (discrete, continuum) whose records are compared by countably many
tests, and the vanishing of the best cost along converging data. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P166

/-- Discrete laws `κ b`, continuum laws `κ' z`; the test `τ` sees the continuum record only
through a natural number. -/
structure Sys (W V B Z : Type) [MeasurableSpace W] [MeasurableSpace V] [MeasurableSpace B]
    [MeasurableSpace Z] where
  κ : B → Measure W
  κ' : Z → Measure V
  prob : ∀ b, IsProbabilityMeasure (κ b)
  prob' : ∀ z, IsProbabilityMeasure (κ' z)
  meas' : Measurable κ'
  cell : ℕ → V → ℕ
  cell_meas : ∀ τ, Measurable (cell τ)
  rel : ℕ → ℝ → B → W → ℕ → Prop
  rel_meas : ∀ τ P b i, MeasurableSet {w | rel τ P b w i}
  Conv : (ℕ → ℝ) → (ℕ → B) → Z → Prop
  sub : ∀ {P b z ι}, StrictMono ι → Conv P b z → Conv (P ∘ ι) (b ∘ ι) z

variable {W V B Z : Type} [MeasurableSpace W] [MeasurableSpace V] [MeasurableSpace B]
  [MeasurableSpace Z] (S : Sys W V B Z)

def Sys.Marked (P : ℕ → ℝ) (b : ℕ → B) (w : ℕ → W) (v : V) : Prop :=
  ∀ τ, ∀ᶠ n in atTop, S.rel τ (P n) (b n) (w n) (S.cell τ v)

/-- All cells. -/
def Sys.cells (v : V) : ℕ → ℕ := fun τ => S.cell τ v

lemma Sys.measurable_cells : Measurable S.cells := Measurable.of_eval S.cell_meas

def Sys.fail (τ : ℕ) (P : ℝ) (b : B) (w : W) (i : ℕ) : ℝ≥0∞ :=
  if S.rel τ P b w i then 0 else 1

lemma Sys.fail_le (τ : ℕ) (P : ℝ) (b : B) (w : W) (i : ℕ) : S.fail τ P b w i ≤ 1 := by
  unfold Sys.fail; split_ifs <;> simp

lemma Sys.measurable_fail (τ : ℕ) (P : ℝ) (b : B) :
    Measurable fun x : W × ℕ => S.fail τ P b x.1 x.2 :=
  measurable_from_prod_countable_left fun i =>
    Measurable.ite (S.rel_meas τ P b i) measurable_const measurable_const

/-- The number of the first `m` cells. -/
def code (m : ℕ) (c : ℕ → ℕ) : ℕ := Encodable.encode (List.ofFn fun i : Fin m => c i)
def uncode (j τ : ℕ) : ℕ := ((Encodable.decode (α := List ℕ) j).getD []).getD τ 0

lemma uncode_code {m τ : ℕ} (h : τ < m) (c : ℕ → ℕ) : uncode (code m c) τ = c τ := by
  simp [uncode, code, List.getD, h]

lemma measurable_code (m : ℕ) : Measurable (code m) := by
  have : code m = (fun d : Fin m → ℕ => Encodable.encode (List.ofFn d)) ∘ fun c i => c i := rfl
  rw [this]
  exact (measurable_of_countable _).comp (Measurable.of_eval fun i => measurable_pi_apply _)

/-- Weighted number of failures among the first `m` tests. -/
def Sys.score (m : ℕ) (P : ℝ) (b : B) (x : W × ℕ) : ℝ≥0∞ :=
  ∑ τ ∈ Finset.range m, (2 : ℝ≥0∞)⁻¹ ^ (τ + 1) * S.fail τ P b x.1 (uncode x.2 τ)

lemma Sys.measurable_score (m : ℕ) (P : ℝ) (b : B) : Measurable (S.score m P b) := by
  refine Finset.measurable_fun_sum _ fun τ _ => measurable_const.mul ?_
  exact (S.measurable_fail τ P b).comp
    (measurable_fst.prodMk ((Measurable.of_discrete (f := fun j => uncode j τ)).comp measurable_snd))

lemma half_sum (M m : ℕ) : ∑ τ ∈ Finset.range m, (2 : ℝ≥0∞)⁻¹ ^ (M + τ + 1) + 2⁻¹ ^ (M + m) =
    2⁻¹ ^ M := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_assoc, ← ih, show M + (m + 1) = M + m + 1 by ring]
    congr 1
    rw [pow_succ, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]

lemma weighted_le {f : ℕ → ℝ≥0∞} (hf : ∀ τ, f τ ≤ 1) (M m : ℕ) :
    ∑ τ ∈ Finset.range m, (2 : ℝ≥0∞)⁻¹ ^ (τ + 1) * f τ ≤
      ∑ τ ∈ Finset.range (min m M), f τ + 2⁻¹ ^ M := by
  have h2 : (2 : ℝ≥0∞)⁻¹ ≤ 1 := by simp
  rcases le_total m M with h | h
  · rw [min_eq_left h]
    refine le_add_right (Finset.sum_le_sum fun τ _ => ?_)
    exact (mul_le_mul_left (pow_le_one₀ zero_le h2) _).trans (one_mul _).le
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [min_eq_right h, Finset.sum_range_add]
    refine add_le_add (Finset.sum_le_sum fun τ _ => ?_) ?_
    · exact (mul_le_mul_left (pow_le_one₀ zero_le h2) _).trans (one_mul _).le
    · refine le_trans (Finset.sum_le_sum fun τ _ => ?_) (le_of_add_le_left (half_sum M k).le)
      exact (mul_le_mul_right (hf _) _).trans (mul_one _).le

lemma Sys.score_le_one (m : ℕ) (P : ℝ) (b : B) (x : W × ℕ) : S.score m P b x ≤ 1 := by
  have := weighted_le (f := fun τ => S.fail τ P b x.1 (uncode x.2 τ))
    (fun τ => S.fail_le _ _ _ _ _) 0 m
  simpa [Sys.score] using this

/-- Conversely, small scores mean that the tests succeed. -/
lemma Sys.marked_of_score {P : ℕ → ℝ} {b : ℕ → B} {w : ℕ → W} {v : V} {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop)
    (h : Tendsto (fun n => S.score (m n) (P n) (b n) (w n, code (m n) (S.cells v))) atTop (𝓝 0)) :
    S.Marked P b w v := by
  intro τ
  filter_upwards [h.eventually_lt_const (ENNReal.pow_pos (by simp) (τ + 1) :
    (0 : ℝ≥0∞) < 2⁻¹ ^ (τ + 1)), hm.eventually_gt_atTop τ] with n h1 h2
  by_contra hr
  refine absurd h1 (not_lt.2 ?_)
  refine le_trans ?_ (Finset.single_le_sum (f := fun τ => (2 : ℝ≥0∞)⁻¹ ^ (τ + 1) *
    S.fail τ (P n) (b n) (w n) (uncode (code (m n) (S.cells v)) τ)) (fun _ _ => zero_le)
      (Finset.mem_range.2 h2))
  simp only [uncode_code h2]
  change _ ≤ _ * S.fail τ (P n) (b n) (w n) (S.cell τ v)
  rw [Sys.fail, ite_eq_right hr, mul_one]

/-- Couplings which pass the first `M` tests up to a small error exist. -/
def Sys.Approx : Prop := ∀ P b z, S.Conv P b z → ∀ (M : ℕ) (ε : ℝ≥0∞), ε ≠ 0 →
  ∃ n, ∃ σ : Measure (W × (ℕ → ℕ)), σ.map Prod.fst = S.κ (b n) ∧
    σ.map Prod.snd = (S.κ' z).map S.cells ∧
    ∫⁻ x, ∑ τ ∈ Finset.range M, S.fail τ (P n) (b n) x.1 (x.2 τ) ∂σ ≤ ε

/-- **The best cost vanishes along converging data, uniformly in the number of tests.** -/
theorem Sys.cost (h : S.Approx) {P : ℕ → ℝ} {b : ℕ → B} {z : Z} (hc : S.Conv P b z)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) : ∀ᶠ n in atTop, ∀ m,
      bestCost (S.κ (b n)) (fun j => (S.κ' z).map (fun v => code m (S.cells v)) {j})
        (S.score m (P n) (b n)) ≤ ε := by
  by_contra hcon
  have hfreq : ∃ᶠ n in atTop, ¬ ∀ m, bestCost (S.κ (b n))
      (fun j => (S.κ' z).map (fun v => code m (S.cells v)) {j}) (S.score m (P n) (b n)) ≤ ε :=
    not_eventually.1 hcon
  obtain ⟨ι, hι, hbad⟩ := extraction_of_frequently_atTop hfreq
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (2 : ℝ≥0∞)⁻¹ ^ M < ε / 2 :=
    ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp)).eventually_lt_const
      (pos_iff_ne_zero.2 hε2)).exists
  obtain ⟨n, σ, h1, h2, h3⟩ := h _ _ z (S.sub hι hc) M (ε / 2) hε2
  refine hbad n fun m => ?_
  have hmap : Measurable fun x : W × (ℕ → ℕ) => (x.1, code m x.2) :=
    measurable_fst.prodMk ((measurable_code m).comp measurable_snd)
  have hσ1 : IsProbabilityMeasure σ := by
    have := S.prob (b (ι n))
    refine ⟨?_⟩
    rw [← preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst .univ, h1]
    exact this.measure_univ
  have hfst : (σ.map fun x => (x.1, code m x.2)).map Prod.fst = S.κ (b (ι n)) := by
    rw [Measure.map_map measurable_fst hmap]; exact h1
  have hsnd : (σ.map fun x => (x.1, code m x.2)).map Prod.snd =
      (S.κ' z).map (fun v => code m (S.cells v)) := by
    rw [Measure.map_map measurable_snd hmap]
    have e : (fun v => code m (S.cells v)) = code m ∘ S.cells := rfl
    rw [e, ← Measure.map_map (measurable_code m) S.measurable_cells, ← h2,
      Measure.map_map (measurable_code m) measurable_snd]
    rfl
  refine (iInf_le _ ⟨σ.map fun x => (x.1, code m x.2), hfst, fun j => by rw [hsnd]⟩).trans ?_
  · change ∫⁻ x, S.score m (P (ι n)) (b (ι n)) x ∂σ.map (fun x => (x.1, code m x.2)) ≤ ε
    rw [lintegral_map (S.measurable_score _ _ _) hmap]
    have key : ∀ x : W × (ℕ → ℕ), S.score m (P (ι n)) (b (ι n)) (x.1, code m x.2) ≤
        ∑ τ ∈ Finset.range M, S.fail τ (P (ι n)) (b (ι n)) x.1 (x.2 τ) + 2⁻¹ ^ M := by
      intro x
      refine (weighted_le (fun τ => S.fail_le _ _ _ _ _) M m).trans ?_
      gcongr
      refine (Finset.sum_congr rfl fun τ hτ => ?_).trans_le
        (Finset.sum_le_sum_of_subset (Finset.range_mono (min_le_right m M)))
      rw [uncode_code ((Finset.mem_range.1 hτ).trans_le (min_le_left _ _))]
    calc _ ≤ ∫⁻ x, (∑ τ ∈ Finset.range M, S.fail τ (P (ι n)) (b (ι n)) x.1 (x.2 τ) +
            2⁻¹ ^ M) ∂σ := lintegral_mono key
      _ ≤ ε / 2 + ε / 2 := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
        exact add_le_add h3 hM.le
      _ = ε := ENNReal.add_halves ε

/-- A coupling with almost sure marks gives the approximate couplings. -/
theorem Sys.approx_of_coupling (H : ∀ P b z, S.Conv P b z → ∃ ι : ℕ → ℕ, StrictMono ι ∧
    ∃ μ : Measure ((ℕ → W) × V), IsProbabilityMeasure μ ∧
      (∀ n, μ.map (fun x => x.1 n) = S.κ (b (ι n))) ∧ μ.map Prod.snd = S.κ' z ∧
      ∀ᵐ x ∂μ, S.Marked (P ∘ ι) (b ∘ ι) x.1 x.2) : S.Approx := by
  intro P b z hc M ε hε
  obtain ⟨ι, hι, μ, hμ, h1, h2, h3⟩ := H P b z hc
  let F : ℕ → ((ℕ → W) × V) → ℝ≥0∞ := fun n x =>
    ∑ τ ∈ Finset.range M, S.fail τ (P (ι n)) (b (ι n)) (x.1 n) (S.cell τ x.2)
  have hw : ∀ n, Measurable fun x : (ℕ → W) × V => x.1 n := fun n =>
    (measurable_pi_apply n).comp measurable_fst
  have hF : ∀ n, Measurable (F n) := fun n => Finset.measurable_fun_sum _ fun τ _ =>
    (S.measurable_fail τ _ _).comp ((hw n).prodMk ((S.cell_meas τ).comp measurable_snd))
  have hlim : Tendsto (fun n => ∫⁻ x, F n x ∂μ) atTop (𝓝 (∫⁻ _, 0 ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => (M : ℝ≥0∞)) hF
      (fun n => .of_forall fun x => ?_) (by simp) ?_
    · calc F n x ≤ ∑ τ ∈ Finset.range M, 1 := Finset.sum_le_sum fun τ _ => S.fail_le _ _ _ _ _
        _ = M := by simp
    · filter_upwards [h3] with x hx
      have : ∀ᶠ n in atTop, ∀ τ ∈ Finset.range M, S.rel τ (P (ι n)) (b (ι n)) (x.1 n) (S.cell τ x.2) :=
        (Filter.eventually_all_finset _).2 fun τ _ => hx τ
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [this] with n hn
      refine (Finset.sum_eq_zero fun τ hτ => ?_).symm
      rw [Sys.fail, ite_eq_left (hn τ hτ)]
  rw [lintegral_zero] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const (pos_iff_ne_zero.2 hε)).exists
  have hp : Measurable fun x : (ℕ → W) × V => (x.1 n, S.cells x.2) :=
    (hw n).prodMk (S.measurable_cells.comp measurable_snd)
  refine ⟨ι n, μ.map fun x => (x.1 n, S.cells x.2), ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hp, ← h1]; rfl
  · rw [Measure.map_map measurable_snd hp, ← h2, Measure.map_map S.measurable_cells measurable_snd]
    rfl
  · rw [lintegral_map _ hp]
    · exact hn.le
    · exact Finset.measurable_fun_sum _ fun τ _ => (S.measurable_fail τ _ _).comp
        (measurable_fst.prodMk ((measurable_pi_apply τ).comp measurable_snd))

end CriticalFK.P166
