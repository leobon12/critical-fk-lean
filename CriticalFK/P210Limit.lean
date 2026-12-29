import CriticalFK.P210Absorb
import InteractingSLE.WangWu.BridgeTrace

/-! P210 (Lemma 6.5): the coupling with all cells: given all curves, the root field has the
Gaussian law with the constants `±λ` in the cells and the Green function of the cells. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N4_5K (gCF)

variable {z : Cvs}

/-- The cells of depth `n`. -/
def ded (z : Cvs) (n : ℕ) : Set ℂ := ⋃ i, ⋃ (_ : ok z n i ∧ ¬ (ty n i).live), pc z n i

/-- All cells. -/
def cls (z : Cvs) : Set ℂ := ⋃ n, ded z n

theorem out_split (z : Cvs) (n : ℕ) : out z n = ded z n ∪ alv z n := by
  ext w
  constructor
  · intro h
    obtain ⟨i, hi, hw⟩ := mem_iUnion₂.1 h
    by_cases hl : (ty n i).live
    · exact Or.inr (mem_iUnion₂.2 ⟨i, ⟨hi, hl⟩, hw⟩)
    · exact Or.inl (mem_iUnion₂.2 ⟨i, ⟨hi, hl⟩, hw⟩)
  · rintro (h | h) <;> obtain ⟨i, hi, hw⟩ := mem_iUnion₂.1 h <;> exact mem_iUnion₂.2 ⟨i, hi.1, hw⟩

theorem ded_alv {n : ℕ} (h : Fine z n) : Disjoint (ded z n) (alv z n) := by
  refine disjoint_left.2 fun w h1 h2 => ?_
  obtain ⟨i, hi, hw⟩ := mem_iUnion₂.1 h1
  obtain ⟨j, hj, hw'⟩ := mem_iUnion₂.1 h2
  by_cases e : i = j
  · subst e; exact hi.2 hj.2
  · exact disjoint_left.1 (pc_disjoint h hi.1 hj.1 e) hw hw'

theorem isOpen_ded {n : ℕ} (h : Fine z n) : IsOpen (ded z n) := isOpen_iUnion fun _ => isOpen_iUnion fun hi => (cht_ok h hi.1).isOpen_reg

theorem isOpen_alv {n : ℕ} (h : Fine z n) : IsOpen (alv z n) := isOpen_iUnion fun _ => isOpen_iUnion fun hi => (cht_ok h hi.1).isOpen_reg

theorem ded_out (z : Cvs) (n : ℕ) : ded z n ⊆ out z n := by rw [out_split]; exact subset_union_left

theorem alv_out (z : Cvs) (n : ℕ) : alv z n ⊆ out z n := by rw [out_split]; exact subset_union_right

theorem cell_child {n : ℕ} {i : Idx n} (hi : ok z n i ∧ ¬ (ty n i).live) :
    ok z (n + 1) (i, 0) ∧ cht z (n + 1) (i, 0) = cht z n i ∧ ty (n + 1) (i, 0) = ty n i := by
  refine ⟨⟨hi.1, ?_⟩, ?_, ?_⟩
  · unfold val; rw [ite_eq_right hi.2]
  · show cht z n i ∘ sch _ _ _ = _
    unfold sch; rw [ite_eq_right hi.2]; rfl
  · show cty (ty n i) 0 = _
    have := hi.2
    cases hτ : ty n i with
    | root => rw [hτ] at this; exact absurd trivial this
    | side s => rw [hτ] at this; exact absurd trivial this
    | cell s => rfl

theorem ded_succ (z : Cvs) (n : ℕ) : ded z n ⊆ ded z (n + 1) := by
  intro w h
  obtain ⟨i, hi, hw⟩ := mem_iUnion₂.1 h
  obtain ⟨h1, h2, h3⟩ := cell_child hi
  exact mem_iUnion₂.2 ⟨(i, 0), ⟨h1, by rw [h3]; exact hi.2⟩, by unfold pc; rw [h2]; exact hw⟩

theorem ded_mono (z : Cvs) : Monotone (ded z) := monotone_nat_of_le_succ (ded_succ z)

theorem mn_succ {n : ℕ} (h : Fine z (n + 1)) {w : ℂ} (hw : w ∈ ded z n) : mn z (n + 1) w = mn z n w := by
  obtain ⟨i, hi, v, hv, rfl⟩ := mem_iUnion₂.1 hw
  obtain ⟨h1, h2, h3⟩ := cell_child hi
  have h4 := mn_at h h1 hv
  rw [h2, h3] at h4
  rw [h4, mn_at (h.mono (by omega)) hi.1 hv]

theorem mn_stable (h : ∀ n, Fine z n) {n : ℕ} {w : ℂ} (hw : w ∈ ded z n) : ∀ {m}, n ≤ m → mn z m w = mn z n w := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [mn_succ (h _) (ded_mono z hm hw), ih]

theorem out_anti (h : ∀ n, Fine z n) : Antitone (out z) := antitone_nat_of_succ_le fun n => by
  rw [out_succ (h _)]; exact sdiff_subset

/-- The mean of all cells. -/
def mlim (z : Cvs) (w : ℂ) : ℝ := if h : ∃ n, w ∈ ded z n then mn z h.choose w else 0

theorem mlim_at (h : ∀ n, Fine z n) {n : ℕ} {w : ℂ} (hw : w ∈ ded z n) : mlim z w = mn z n w := by
  have hx : ∃ n, w ∈ ded z n := ⟨n, hw⟩
  unfold mlim
  rw [dite_eq_left hx]
  rcases le_total n hx.choose with h1 | h1
  · exact mn_stable h hw h1
  · exact (mn_stable h hx.choose_spec h1).symm

theorem mlim_off {w : ℂ} (hw : w ∉ cls z) : mlim z w = 0 := by
  unfold mlim; rw [dite_eq_right]
  rintro ⟨n, hn⟩; exact hw (mem_iUnion.2 ⟨n, hn⟩)

theorem isOpen_cls (h : ∀ n, Fine z n) : IsOpen (cls z) := isOpen_iUnion fun n => isOpen_ded (h n)

theorem cls_sub (h : ∀ n, Fine z n) : cls z ⊆ H := iUnion_subset fun n => (ded_out z n).trans (out_sub (h n))

theorem cls_split (h : ∀ n, Fine z n) (n : ℕ) : cls z = ded z n ∪ (cls z ∩ alv z n) := by
  refine Subset.antisymm (fun w hw => ?_) (union_subset (subset_iUnion _ n) inter_subset_left)
  obtain ⟨m, hm⟩ := mem_iUnion.1 hw
  rcases le_total n m with h1 | h1
  · have h2 := out_anti h h1 (ded_out z m hm)
    rw [out_split] at h2
    exact h2.imp id fun h3 => ⟨hw, h3⟩
  · exact Or.inl (ded_mono z h1 hm)

/-- What is not in the cells has no area. -/
def Thin (z : Cvs) : Prop := (∀ n, Fine z n) ∧ ∀ᵐ w ∂(volume : Measure ℂ), w ∈ H → ∃ n, w ∉ alv z n

theorem alv_anti (h : ∀ n, Fine z n) : Antitone (alv z) := antitone_nat_of_succ_le fun n w hw => by
  have h1 := out_anti h (Nat.le_succ n) (alv_out z _ hw)
  rw [out_split] at h1
  exact h1.resolve_left fun h2 => disjoint_left.1 (ded_alv (h _)) (ded_succ z n h2) hw

theorem alive_int (h : Thin z) {g : ℂ → ℝ} (hg : Integrable g) : Tendsto (fun n => ∫ w in alv z n, g w) atTop (𝓝 0) := by
  have h1 := tendsto_setIntegral_of_antitone (μ := volume) (s := alv z) (f := g) (fun n => (isOpen_alv (h.1 n)).measurableSet) (alv_anti h.1) ⟨0, hg.integrableOn⟩
  have h2 : volume (⋂ n, alv z n) = 0 := by
    refine measure_mono_null (fun w hw => ?_) (ae_iff.1 h.2)
    rw [mem_iInter] at hw
    exact fun h3 => (h3 (out_sub (h.1 0) (alv_out z 0 (hw 0)))).elim fun n hn => hn (hw n)
  rwa [setIntegral_measure_zero _ h2] at h1

theorem ae_cls (h : Thin z) : ∀ᵐ w ∂(volume : Measure ℂ), w ∈ H → w ∈ cls z := by
  have h1 : ∀ᵐ w ∂(volume : Measure ℂ), ∀ n, w ∈ H → w ∈ out z n := ae_all_iff.2 fun n => by
    have h2 : dimH (H \ out z n) < 2 := (out_dim (h.1 n)).trans_lt (by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num))
    have h3 := InteractingSLE.volume_eq_zero_of_dimH_lt_two h2
    refine measure_mono_null (fun w hw => ?_) h3
    by_contra h4
    exact hw fun h5 => by_contra fun h6 => h4 ⟨h5, h6⟩
  filter_upwards [h1, h.2] with w h2 h3 hw
  obtain ⟨n, hn⟩ := h3 hw
  have := h2 n hw
  rw [out_split] at this
  exact mem_iUnion.2 ⟨n, this.resolve_right hn⟩

theorem green_lim (h : Thin z) (Φ : HTest) : Tendsto (fun n => greenCov (out z n) Φ Φ) atTop (𝓝 (greenCov (cls z) Φ Φ)) := by
  obtain ⟨C, hC, hb⟩ := green_bdd Φ
  have h1 := (alive_int h (sq_int Φ)).const_mul (2 * C)
  rw [mul_zero] at h1
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h1)
  have o1 := isOpen_ded (h.1 n)
  have o2 := isOpen_alv (h.1 n)
  have o3 : IsOpen (cls z ∩ alv z n) := (isOpen_cls h.1).inter o2
  have s1 := (ded_out z n).trans (out_sub (h.1 n))
  have s2 := (alv_out z n).trans (out_sub (h.1 n))
  have s3 : cls z ∩ alv z n ⊆ H := inter_subset_right.trans s2
  have e1 := N42_1CovSplit.greenCov_union o1 o2 s1 s2 (ded_alv (h.1 n)) Φ Φ
  have e2 := N42_1CovSplit.greenCov_union o1 o3 s1 s3 ((ded_alv (h.1 n)).mono_right inter_subset_right) Φ Φ
  rw [← out_split] at e1
  rw [← cls_split h.1] at e2
  rw [e1, e2, Real.norm_eq_abs]
  have b1 := hb _ o2 s2
  have b2 := hb _ o3 s3
  have b3 : ∫ w in cls z ∩ alv z n, Φ w ^ 2 ≤ ∫ w in alv z n, Φ w ^ 2 :=
    setIntegral_mono_set (sq_int Φ).integrableOn (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun w hw => hw.2)
  have b4 := mul_le_mul_of_nonneg_left b3 hC
  have b5 := abs_sub (greenCov (alv z n) Φ Φ) (greenCov (cls z ∩ alv z n) Φ Φ)
  rw [show greenCov (ded z n) Φ Φ + greenCov (alv z n) Φ Φ - (greenCov (ded z n) Φ Φ + greenCov (cls z ∩ alv z n) Φ Φ) =
    greenCov (alv z n) Φ Φ - greenCov (cls z ∩ alv z n) Φ Φ by ring]
  linarith

theorem mean_lim (h : Thin z) (Φ : HTest) : Tendsto (fun n => ∫ w, mn z n w * Φ w) atTop (𝓝 (∫ w, mlim z w * Φ w)) := by
  have hΦ : Integrable Φ := Φ.continuous.integrable_of_hasCompactSupport Φ.hasCompactSupport
  refine tendsto_integral_of_dominated_convergence (fun w => lam 4 * |Φ w|) (fun n => (mn_meas (h.1 n)).mul hΦ.1) (hΦ.abs.const_mul _)
    (fun n => ae_of_all _ fun w => ?_) ?_
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (abs_mn_le _ _ _) (abs_nonneg _)
  · filter_upwards [ae_cls h] with w hw
    by_cases hH : w ∈ H
    · obtain ⟨n, hn⟩ := mem_iUnion.1 (hw hH)
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono fun m hm => ?_)
      show _ = mn z m w * Φ w
      rw [mlim_at h.1 hn, mn_stable h.1 hn hm]
    · have : Φ w = 0 := image_eq_zero_of_notMem_tsupport fun hh => hH (Φ.tsupport_subset hh)
      simp [this]

end CriticalFK.P210
