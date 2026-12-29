import CriticalFK.P185Conv
import CriticalFK.P185Series
import CriticalFK.S09StatementsFluctuation

/-! The weak Spitzer identity for an arbitrary real increment law. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal MeasureTheory
namespace CriticalFK.P185

/-- Sum of the first `k` coordinates, as in `S09.WeakSpitzerReal`. -/
def psum {n : ℕ} (w : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), w i

lemma measurable_psum (n k : ℕ) : Measurable fun w : Fin n → ℝ => psum w k := by
  unfold psum; fun_prop

lemma psum_full {n : ℕ} (w : Fin n → ℝ) : psum w n = ∑ i, w i := by
  unfold psum
  rw [Finset.filter_true_of_mem fun i _ => i.isLt]

lemma psum_snoc_of_le {n : ℕ} (w : Fin (n + 1) → ℝ) {k : ℕ} (hk : k ≤ n) :
    psum w k = psum (fun i : Fin n => w i.castSucc) k := by
  unfold psum
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
  simp [hk]

lemma psum_snoc_full {n : ℕ} (w : Fin (n + 1) → ℝ) :
    psum w (n + 1) = psum (fun i : Fin n => w i.castSucc) n + w (Fin.last n) := by
  rw [psum_full, psum_full, Fin.sum_univ_castSucc]

/-- The paths of length `n` which stay in `s`. -/
def stay (s : Set ℝ) (n : ℕ) : Set (Fin n → ℝ) := {w | ∀ k ≤ n, psum w k ∈ s}

lemma measurableSet_stay {s : Set ℝ} (hs : MeasurableSet s) (n : ℕ) :
    MeasurableSet (stay s n) := by
  have : stay s n = ⋂ k, ⋂ (_ : k ≤ n), (fun w => psum w k) ⁻¹' s := by
    ext w; simp [stay]
  rw [this]
  exact .iInter fun k => .iInter fun _ => measurable_psum n k hs

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- Splitting off the last increment. -/
lemma map_split (n : ℕ) :
    (Measure.pi fun _ : Fin (n + 1) => μ).map
        (fun w => ((fun i : Fin n => w i.castSucc), w (Fin.last n))) =
      (Measure.pi fun _ : Fin n => μ).prod μ := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) (Fin.last n)).map_eq
  have h2 := congrArg (Measure.map Prod.swap) h
  rw [Measure.prod_swap, Measure.map_map measurable_swap (MeasurableEquiv.measurable _)] at h2
  rw [← h2]
  congr 1
  ext w i
  · simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.init]
  · simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

/-- The killed convolution powers are the laws of the last partial sum. -/
theorem killed_eq_map {s : Set ℝ} (hs : MeasurableSet s) (h0 : (0 : ℝ) ∈ s) (n : ℕ) :
    killed μ s n = ((Measure.pi fun _ : Fin n => μ).restrict (stay s n)).map
      (fun w => psum w n) := by
  induction n with
  | zero =>
    have h1 : stay s 0 = univ := by
      ext w; simp [stay, psum, h0]
    have h2 : (fun w : Fin 0 → ℝ => psum w 0) = fun _ => 0 := by
      funext w; simp [psum]
    rw [h1, h2, Measure.restrict_univ, Measure.map_const]
    simp [killed]
  | succ n ih =>
    have hS := measurableSet_stay hs n
    have hsplit : Measurable fun w : Fin (n + 1) → ℝ =>
        ((fun i : Fin n => w i.castSucc), w (Fin.last n)) := by fun_prop
    have hadd : Measurable fun x : (Fin n → ℝ) × ℝ => psum x.1 n + x.2 :=
      ((measurable_psum n n).comp measurable_fst).add measurable_snd
    have hprod : (killed μ s n).prod μ =
        (((Measure.pi fun _ : Fin n => μ).prod μ).restrict (stay s n ×ˢ univ)).map
          (Prod.map (fun w => psum w n) id) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ,
        ← Measure.map_prod_map _ _ (measurable_psum n n) measurable_id, Measure.map_id, ih]
    ext E hE
    rw [killed, Measure.restrict_apply hE, Measure.conv,
      Measure.map_apply (by fun_prop) (hE.inter hs), hprod,
      Measure.map_apply ((measurable_psum n n).prodMap measurable_id)
        ((show Measurable fun x : ℝ × ℝ => x.1 + x.2 by fun_prop) (hE.inter hs)),
      show Prod.map (fun w : Fin n → ℝ => psum w n) (id : ℝ → ℝ) ⁻¹'
          ((fun x : ℝ × ℝ => x.1 + x.2) ⁻¹' (E ∩ s)) =
        (fun x : (Fin n → ℝ) × ℝ => psum x.1 n + x.2) ⁻¹' (E ∩ s) from rfl,
      Measure.restrict_apply (hadd (hE.inter hs)), ← map_split,
      Measure.map_apply hsplit ((hadd (hE.inter hs)).inter (hS.prod .univ)),
      Measure.map_apply (measurable_psum _ _) hE,
      Measure.restrict_apply (measurable_psum _ _ hE)]
    congr 1
    ext w
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_univ, and_true, stay, mem_ofPred_eq,
      psum_snoc_full]
    constructor
    · rintro ⟨⟨hE', hs'⟩, h⟩
      refine ⟨hE', fun k hk => ?_⟩
      rcases Nat.lt_or_ge n k with h' | h'
      · obtain rfl : k = n + 1 := by omega
        rwa [psum_snoc_full]
      · rw [psum_snoc_of_le w h']; exact h k h'
    · rintro ⟨hE', h⟩
      refine ⟨⟨hE', ?_⟩, fun k hk => ?_⟩
      · rw [← psum_snoc_full]; exact h _ le_rfl
      · rw [← psum_snoc_of_le w hk]; exact h k (by omega)

lemma stay_mass (n : ℕ) : (killed μ (Ici 0) n).real univ =
    (Measure.pi fun _ : Fin n => μ).real (stay (Ici 0) n) := by
  rw [killed_eq_map μ measurableSet_Ici self_mem_Ici, measureReal_def,
    Measure.map_apply (measurable_psum _ _) .univ, preimage_univ, Measure.restrict_apply_univ,
    measureReal_def]

lemma end_mass (n : ℕ) : (killed μ univ n).real (Ici 0) =
    (Measure.pi fun _ : Fin n => μ).real {w | 0 ≤ ∑ i, w i} := by
  have : stay univ n = univ := by ext w; simp [stay]
  rw [killed_eq_map μ .univ (mem_univ _), this, Measure.restrict_univ, measureReal_def,
    Measure.map_apply (measurable_psum _ _) measurableSet_Ici, measureReal_def]
  simp only [psum_full]; rfl

lemma abs_real_le_one {α : Type*} [MeasurableSpace α] (m : Measure α) [IsProbabilityMeasure m]
    (s : Set α) : |m.real s| ≤ 1 := by
  rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one

/-- **The weak Spitzer identity**, without any hypothesis. -/
theorem WeakSpitzerReal_of : CriticalFK.S09.WeakSpitzerReal := by
  intro μ _ z hz hz1
  have h := exp_of_recurrence
    (fun k => (Measure.pi fun _ : Fin (k + 1) => μ).real {w | 0 ≤ ∑ i, w i})
    (fun n => (Measure.pi fun _ : Fin n => μ).real (stay (Ici 0) n))
    (fun n => abs_real_le_one _ _) (fun n => abs_real_le_one _ _)
    (by rw [← stay_mass]; simp [killed])
    (fun n => by
      have := mass_recurrence μ n
      simpa only [stay_mass, end_mass] using this)
    (z := z) (by rwa [abs_of_nonneg hz])
  refine Eq.trans (tsum_congr fun n => ?_) h
  exact mul_comm _ _

end CriticalFK.P185
