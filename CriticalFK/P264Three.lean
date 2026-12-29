import CriticalFK.P264Seq
import CriticalFK.F05PathDefs

/-! One completed switch: cut its duration in three pieces. The first piece stays nonnegative,
the last one, read backwards, too, and the middle one has a prescribed displacement. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace CriticalFK.P264

/-- The walk stays nonnegative for `n` steps. -/
def stay (n : ℕ) : Set (Fin n → ℤ) := {w | ∀ k ≤ n, 0 ≤ F05.wordPrefix w k}

/-- First negative value at time `d`, and it is `-1`. -/
def switchAt (d : ℕ) : Set (Fin d → ℤ) :=
  {w | F05.wordPrefix w d = -1 ∧ ∀ k < d, 0 ≤ F05.wordPrefix w k}

/-- The reflected step law. -/
def refl (p : PMF ℤ) : PMF ℤ := p.map (fun x => -x)

lemma prefix_seq (w : ℕ → ℤ) {k n : ℕ} (h : k ≤ n) :
    F05.wordPrefix (fun i : Fin n => w i) k = ∑ i ∈ Finset.range k, w i := by
  unfold F05.wordPrefix
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then w i else 0) n, ← Finset.sum_filter]
  congr 1
  ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega

lemma prefix_full {n : ℕ} (w : Fin n → ℤ) : F05.wordPrefix w n = ∑ i, w i := by
  unfold F05.wordPrefix; simp

/-- Backwards, the last `m` steps stay negative. -/
def back (m : ℕ) : Set (ℕ → ℤ) := {w | ∀ j ≤ m, ∑ i ∈ Finset.Ico (m - j) m, w i ≤ 0}

lemma measurableSet_back (m : ℕ) : MeasurableSet (back m) := by
  have : back m = ⋂ j ∈ Finset.range (m + 1), {w | ∑ i ∈ Finset.Ico (m - j) m, w i ≤ 0} := by
    ext w; simp [back]
  rw [this]
  refine Finset.measurableSet_biInter _ fun j _ => ?_
  exact measurableSet_le (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
    measurable_const

lemma back_mass (p : PMF ℤ) (m : ℕ) :
    seqLaw p.toMeasure (back m) = F05.wordMeasure (refl p) m (stay m) := by
  let R : (Fin m → ℤ) → (Fin m → ℤ) := fun w i => -w (Fin.rev i)
  have hR : (Measure.pi fun _ : Fin m => p.toMeasure).map R = F05.wordMeasure (refl p) m := by
    have h1 := Measure.pi_map_pi (μ := fun _ : Fin m => p.toMeasure)
      (f := fun _ (x : ℤ) => -x) (hμ := fun _ => by
        have := Measure.isProbabilityMeasure_map_iff (μ := p.toMeasure)
          (measurable_of_countable (fun x : ℤ => -x)).aemeasurable |>.2 inferInstance
        infer_instance) fun _ => (measurable_of_countable _).aemeasurable
    have h2 : (refl p).toMeasure = p.toMeasure.map (fun x => -x) :=
      (PMF.toMeasure_map (fun x : ℤ => -x) p (measurable_of_countable _)).symm
    unfold F05.wordMeasure
    rw [h2, ← h1]
    conv_rhs => rw [← rev_law p.toMeasure m]
    rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    rfl
  rw [← hR, Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
    ← word_marginal, Measure.map_apply (measurable_word m) MeasurableSet.of_discrete]
  congr 1
  ext w
  simp only [back, stay, mem_ofPred_eq, mem_preimage]
  refine forall₂_congr fun j hj => ?_
  have e : F05.wordPrefix (R fun i : Fin m => w i) j = -∑ i ∈ Finset.Ico (m - j) m, w i := by
    have e1 : (R fun i : Fin m => w i) = fun i : Fin m => (fun k : ℕ => -w (m - 1 - k)) i := by
      funext i; simp only [R, Fin.val_rev]; congr 2; omega
    rw [e1, prefix_seq (fun k : ℕ => -w (m - 1 - k)) hj, Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_nbij' (fun k => m - 1 - k) (fun k => m - 1 - k) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range, Finset.mem_Ico] at *; omega
    · intro k hk; simp only [Finset.mem_range, Finset.mem_Ico] at *; omega
    · intro k hk; simp only [Finset.mem_range] at *; omega
    · intro k hk; simp only [Finset.mem_Ico] at *; omega
    · intro k _; rfl
  rw [e]; omega

/-- The middle and the last piece. -/
lemma two_pieces (p : PMF ℤ) (r m : ℕ) {K : ℝ≥0∞}
    (hK : ∀ x : ℤ, F05.wordMeasure p r {w | ∑ i, w i = x} ≤ K) (x : ℤ) :
    seqLaw p.toMeasure {v | ∑ i ∈ Finset.range r, v i = x - ∑ i ∈ Finset.range m, shift r v i ∧
      shift r v ∈ back m} ≤ K * seqLaw p.toMeasure (back m) := by
  have hs (n : ℕ) : Measurable fun v : ℕ → ℤ => ∑ i ∈ Finset.range n, v i :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have hm : MeasurableSet {v : ℕ → ℤ | ∑ i ∈ Finset.range r, v i =
      x - ∑ i ∈ Finset.range m, shift r v i ∧ shift r v ∈ back m} :=
    (measurableSet_eq_fun (hs r) (measurable_const.sub ((hs m).comp (measurable_shift r)))).inter
      (measurable_shift r (measurableSet_back m))
  conv_lhs => rw [← glue_map p.toMeasure r]
  rw [Measure.map_apply (measurable_glue r) hm, Measure.prod_apply_symm (measurable_glue r hm),
    ← lintegral_indicator_const (measurableSet_back m)]
  refine lintegral_mono fun v => ?_
  by_cases hv : v ∈ back m
  · rw [indicator_of_mem hv]
    refine le_trans (measure_mono fun u hu => ?_) (hK (x - ∑ i ∈ Finset.range m, v i))
    have h1 := hu.1
    rw [shift_glue] at h1
    rw [mem_ofPred_eq, ← h1, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => (glue_left (u, v) i.2).symm
  · rw [indicator_of_notMem hv]
    refine le_of_eq (measure_mono_null (fun u hu => ?_) measure_empty)
    have h1 := hu.2
    rw [shift_glue] at h1
    exact hv h1

theorem three_pieces (p : PMF ℤ) (r m : ℕ) {K : ℝ≥0∞}
    (hK : ∀ x : ℤ, F05.wordMeasure p r {w | ∑ i, w i = x} ≤ K) (hr : 0 < r + m) :
    F05.wordMeasure p (m + (r + m)) (switchAt (m + (r + m))) ≤
      K * F05.wordMeasure (refl p) m (stay m) * F05.wordMeasure p m (stay m) := by
  rw [← back_mass]
  unfold F05.wordMeasure
  rw [← word_marginal, Measure.map_apply (measurable_word _) MeasurableSet.of_discrete]
  conv_lhs => rw [← glue_map p.toMeasure m]
  have hE : MeasurableSet ((fun (w : ℕ → ℤ) (i : Fin (m + (r + m))) => w i) ⁻¹'
    switchAt (m + (r + m))) := measurable_word _ MeasurableSet.of_discrete
  rw [Measure.map_apply (measurable_glue m) hE, Measure.prod_apply (measurable_glue m hE),
    ← lintegral_indicator_const (MeasurableSet.of_discrete (s := stay m))]
  refine lintegral_mono fun u => ?_
  have key (v : ℕ → ℤ) (hv : (fun i : Fin (m + (r + m)) => glue m (u, v) i) ∈
      switchAt (m + (r + m))) : u ∈ stay m ∧
      v ∈ {v | ∑ i ∈ Finset.range r, v i = (-1 - ∑ i, u i) - ∑ i ∈ Finset.range m, shift r v i ∧
        shift r v ∈ back m} := by
    obtain ⟨h1, h2⟩ := hv
    rw [prefix_seq _ le_rfl] at h1
    have h3 : ∀ k < m + (r + m), 0 ≤ ∑ i ∈ Finset.range k, glue m (u, v) i := fun k hk => by
      rw [← prefix_seq _ hk.le]; exact h2 k hk
    have hu : (fun i : Fin m => glue m (u, v) i) = u := by
      funext i; exact glue_left (u, v) i.2
    have e2 : ∑ i ∈ Finset.range m, glue m (u, v) i = ∑ i, u i := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ => glue_left (u, v) i.2
    refine ⟨fun k hk => ?_, ?_, fun j hj => ?_⟩
    · rw [← hu, prefix_seq _ hk]; exact h3 k (by omega)
    · rw [Finset.sum_range_add, e2, Finset.sum_congr rfl fun i _ => glue_right (u, v) i,
        Finset.sum_range_add] at h1
      change _ = _ - ∑ i ∈ Finset.range m, v (r + i)
      linarith
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp
      have h4 := h3 (m + (r + (m - j))) (by omega)
      have h5 : ∑ i ∈ Finset.range (m + (r + m)), glue m (u, v) i =
          ∑ i ∈ Finset.range (m + (r + (m - j))), glue m (u, v) i +
            ∑ i ∈ Finset.Ico (m - j) m, shift r v i := by
        rw [← Finset.sum_range_add_sum_Ico _ (show m + (r + (m - j)) ≤ m + (r + m) by omega)]
        congr 1
        rw [show m + (r + (m - j)) = (m - j) + (m + r) by omega,
          show m + (r + m) = m + (m + r) by omega, ← Finset.sum_Ico_add']
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show i + (m + r) = m + (r + i) by omega, glue_right]; rfl
      rw [h5] at h1
      linarith
  by_cases hu : u ∈ stay m
  · rw [indicator_of_mem hu]
    exact (measure_mono fun v hv => (key v hv).2).trans (two_pieces p r m hK _)
  · rw [indicator_of_notMem hu]
    exact le_of_eq (measure_mono_null (fun v hv => hu (key v hv).1) measure_empty)

end CriticalFK.P264
