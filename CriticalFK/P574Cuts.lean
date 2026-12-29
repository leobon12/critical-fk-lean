import GMCTilings.Skorokhod.Topology
import Mathlib.MeasureTheory.Measure.Tight

/-! Local J1 path space: multiplication by a cut-off is continuous, and compactness and
tightness can be tested on the cut-off paths. -/
noncomputable section
open MeasureTheory Set Filter Topology GMCTilings
open scoped ENNReal NNReal Classical
namespace CriticalFK.P574

variable {d : ℕ}

lemma continuous_cutoff (k : ℕ) : Continuous (cutoff k) := by
  unfold cutoff
  fun_prop

/-- `t ↦ a g_k(t) x(t)`. -/
def scal (k : ℕ) (a : ℝ) (x : CadlagPath d) : CadlagPath d where
  toFun t := (a * cutoff k t) • x t
  cadlag := by
    have hc : Continuous fun t => a * cutoff k t := continuous_const.mul (continuous_cutoff k)
    refine ⟨fun t => hc.continuousWithinAt.smul (x.cadlag.isRightContinuous t), fun t => ?_⟩
    obtain ⟨l,hl⟩ := x.cadlag.tendsto_nhdsLT t
    exact ⟨_, (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).smul hl⟩

lemma scal_apply (k : ℕ) (a : ℝ) (x : CadlagPath d) (t : ℝ≥0) :
    scal k a x t = (a * cutoff k t) • x t := rfl

abbrev cut (k : ℕ) : CadlagPath d → CadlagPath d := scal k 1

lemma cut_apply (k : ℕ) (x : CadlagPath d) (t : ℝ≥0) : cut k x t = cutoff k t • x t := by
  rw [scal_apply, one_mul]

lemma path_ext {x y : CadlagPath d} (h : ∀ t, x t = y t) : x = y :=
  CadlagPath.ext (funext h)

lemma cut_cut {k m : ℕ} (h : k < m) (x : CadlagPath d) : cut k (cut m x) = cut k x := by
  refine path_ext fun t => ?_
  simp only [cut_apply]
  by_cases ht : (t : ℝ) ≤ m
  · rw [cutoff_eq_one ht, one_smul]
  · have hk : (k : ℝ) + 1 ≤ m := by exact_mod_cast h
    rw [cutoff_eq_zero (k := k) (t := t) (by linarith [not_le.mp ht]), zero_smul, zero_smul]

theorem tendsto_scal {ι : Type*} {F : Filter ι} (k : ℕ) {a : ι → ℝ} {b : ℝ}
    {z : ι → CadlagPath d} {x : CadlagPath d} (ha : Tendsto a F (𝓝 b)) (hz : Tendsto z F (𝓝 x)) :
    Tendsto (fun i => scal k (a i) (z i)) F (𝓝 (scal k b x)) := by
  rw [CadlagPath.tendsto_iff_forall_timeChange] at hz ⊢
  intro ε hε T
  obtain ⟨B,hB0,hB⟩ := x.exists_bound T
  set A := |b| + 1 with hA
  have hA1 : 1 ≤ A := by rw [hA]; linarith [abs_nonneg b]
  have hAB : 0 < A * (1 + 2 * B) := by positivity
  set δ := min (min 1 ε) (ε / (A * (1 + 2 * B))) with hδd
  have hδ : 0 < δ := lt_min (lt_min one_pos hε) (div_pos hε hAB)
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδε : δ ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
  have hδm : A * (1 + 2 * B) * δ ≤ ε := by
    have := min_le_right (min 1 ε) (ε / (A * (1 + 2 * B)))
    rw [← hδd, le_div_iff₀ hAB] at this
    linarith
  filter_upwards [hz δ hδ T, Metric.tendsto_nhds.mp ha δ hδ] with i ⟨l,hl,hlz⟩ hai
  rw [Real.dist_eq] at hai
  refine ⟨l, fun t => (hl t).trans hδε, fun t ht => ?_⟩
  have h1 := hlz t ht
  have hx := hB t ht
  have hg0 := cutoff_nonneg k (l t)
  have hg1 := cutoff_le_one k (l t)
  have hai' : |a i| ≤ A := by
    have := abs_sub_abs_le_abs_sub (a i) b
    rw [hA]; linarith
  have h2 : |a i * cutoff k (l t)| ≤ A := by
    rw [abs_mul, abs_of_nonneg hg0]
    nlinarith [abs_nonneg (a i)]
  have h3 : |a i * cutoff k (l t) - b * cutoff k t| ≤ 2 * A * δ := by
    have h4 : a i * cutoff k (l t) - b * cutoff k t =
        (a i - b) * cutoff k (l t) + b * (cutoff k (l t) - cutoff k t) := by ring
    rw [h4]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hg0]
    have h5 := (abs_cutoff_sub_le k (l t) t).trans (hl t)
    have h6 : |b| ≤ A := by rw [hA]; linarith
    have h7 : |a i - b| * cutoff k (l t) ≤ δ * 1 :=
      mul_le_mul hai.le hg1 hg0 hδ.le
    have h8 : |b| * |cutoff k (l t) - cutoff k t| ≤ A * δ :=
      mul_le_mul h6 h5 (abs_nonneg _) (by linarith)
    nlinarith
  rw [scal_apply, scal_apply, dist_eq_norm]
  have h9 : (a i * cutoff k (l t)) • z i (l t) - (b * cutoff k t) • x t =
      (a i * cutoff k (l t)) • (z i (l t) - x t) +
        (a i * cutoff k (l t) - b * cutoff k t) • x t := by
    rw [smul_sub, sub_smul]; abel
  rw [h9]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, ← dist_eq_norm]
  have h10 : |a i * cutoff k (l t)| * dist (z i (l t)) (x t) ≤ A * δ :=
    mul_le_mul h2 h1 dist_nonneg (by linarith)
  have h11 : |a i * cutoff k (l t) - b * cutoff k t| * ‖x t‖ ≤ 2 * A * δ * B :=
    mul_le_mul h3 hx (norm_nonneg _) (by positivity)
  nlinarith

theorem continuous_scal (k : ℕ) :
    Continuous (fun p : ℝ × CadlagPath d => scal k p.1 p.2) :=
  continuous_iff_continuousAt.mpr fun p =>
    tendsto_scal k (continuous_fst.tendsto p) (continuous_snd.tendsto p)

theorem continuous_cut (k : ℕ) : Continuous (cut k : CadlagPath d → CadlagPath d) :=
  (continuous_scal k).comp (continuous_const.prodMk continuous_id)

/-- A set of paths whose cut-off paths stay in compact sets is compact. -/
theorem compact_of_cuts (L : ℕ → Set (CadlagPath d)) (hL : ∀ k, IsCompact (L k)) :
    IsCompact {x : CadlagPath d | ∀ k, cut k x ∈ L k} := by
  rw [isCompact_iff_isSeqCompact]
  intro u hu
  obtain ⟨z,hz,φ,hφ,hlim⟩ := (isCompact_univ_pi hL).isSeqCompact
    (x := fun j k => cut k (u j)) (fun j k _ => hu j k)
  rw [tendsto_pi_nhds] at hlim
  have hcons : ∀ k, z k = cut k (z (k+1)) := by
    intro k
    refine tendsto_nhds_unique (hlim k) ?_
    have h := ((continuous_cut k).tendsto (z (k+1))).comp (hlim (k+1))
    refine h.congr fun j => ?_
    exact cut_cut (Nat.lt_succ_self k) (u (φ j))
  have hstep : ∀ (k : ℕ) (t : ℝ≥0), (t : ℝ) ≤ k → z k t = z (k+1) t := by
    intro k t ht
    conv_lhs => rw [hcons k]
    rw [cut_apply, cutoff_eq_one ht, one_smul]
  have hall : ∀ (k m : ℕ) (t : ℝ≥0), (t : ℝ) ≤ k → k ≤ m → z k t = z m t := by
    intro k m t ht hkm
    induction m, hkm using Nat.le_induction with
    | base => rfl
    | succ m hm ih => exact ih.trans (hstep m t (ht.trans (by exact_mod_cast hm)))
  let f : ℝ≥0 → EuclideanSpace ℝ (Fin d) := fun t => z ⌈(t : ℝ)⌉₊ t
  have hf : ∀ (k : ℕ) (t : ℝ≥0), (t : ℝ) ≤ k → f t = z k t := fun k t ht =>
    hall _ k t (Nat.le_ceil _) (Nat.ceil_le.mpr ht)
  have hev : ∀ t : ℝ≥0, ∀ᶠ s in 𝓝 t, f s = z (⌈(t : ℝ)⌉₊ + 1) s := by
    intro t
    have ho : IsOpen {s : ℝ≥0 | (s : ℝ) < ((⌈(t : ℝ)⌉₊ + 1 : ℕ) : ℝ)} :=
      isOpen_lt NNReal.continuous_coe continuous_const
    have hm : t ∈ {s : ℝ≥0 | (s : ℝ) < ((⌈(t : ℝ)⌉₊ + 1 : ℕ) : ℝ)} := by
      simp only [mem_ofPred_eq, Nat.cast_add, Nat.cast_one]
      linarith [Nat.le_ceil (t : ℝ)]
    filter_upwards [ho.mem_nhds hm] with s hs
    exact hf _ s (le_of_lt hs)
  let x : CadlagPath d := ⟨f, by
    constructor
    · intro t
      refine ((z _).cadlag.isRightContinuous t).congr_of_eventuallyEq
        ((hev t).filter_mono nhdsWithin_le_nhds) (hev t).self_of_nhds
    · intro t
      obtain ⟨l,hl⟩ := (z (⌈(t : ℝ)⌉₊ + 1)).cadlag.tendsto_nhdsLT t
      exact ⟨l, hl.congr' (((hev t).filter_mono nhdsWithin_le_nhds).mono fun s hs => hs.symm)⟩⟩
  have hx : ∀ t, x t = f t := fun _ => rfl
  have hcut : ∀ k, cut k x = z k := by
    intro k
    refine path_ext fun t => ?_
    rw [hcons k, cut_apply, cut_apply]
    by_cases ht : (t : ℝ) ≤ k + 1
    · rw [hx, hf (k+1) t (by exact_mod_cast ht)]
    · rw [cutoff_eq_zero (k := k) (t := t) (le_of_not_ge ht), zero_smul, zero_smul]
  refine ⟨x, fun k => (hcut k).symm ▸ hz k (mem_univ k), φ, hφ, ?_⟩
  rw [CadlagPath.tendsto_iff_forall_timeChange]
  intro ε hε T
  obtain ⟨k,hk⟩ := exists_nat_ge ((T : ℝ) + 1)
  have h := hlim k
  rw [← hcut k, CadlagPath.tendsto_iff_forall_timeChange] at h
  filter_upwards [h (min ε 1) (lt_min hε one_pos) T] with j ⟨l,hl,hlz⟩
  refine ⟨l, fun t => (hl t).trans (min_le_left _ _), fun t ht => ?_⟩
  have ht' : (t : ℝ) ≤ T := by exact_mod_cast ht
  have hlt : (l t : ℝ) ≤ k := by
    have := (abs_le.mp ((hl t).trans (min_le_right _ _))).2
    linarith
  have h2 : dist (cut k (u (φ j)) (l t)) (cut k x t) ≤ ε := (hlz t ht).trans (min_le_left _ _)
  simp only [cut_apply] at h2
  rwa [cutoff_eq_one hlt, cutoff_eq_one (by linarith : (t : ℝ) ≤ k), one_smul, one_smul] at h2

/-- Tightness in the local J1 space is tightness of all cut-off paths. -/
theorem tight_of_cuts {ι : Type*} (μ : ι → Measure (CadlagPath d))
    (h : ∀ k, IsTightMeasureSet (range fun i => (μ i).map (cut k))) :
    IsTightMeasureSet (range μ) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨e,he,hes⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  have hk : ∀ k, ∃ L : Set (CadlagPath d), IsCompact L ∧
      ∀ i, (μ i).map (cut k) Lᶜ ≤ e k := fun k => by
    obtain ⟨L,hL,hLm⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (h k) (e k) (he k)
    exact ⟨L,hL,fun i => hLm _ ⟨i,rfl⟩⟩
  choose L hL hLm using hk
  refine ⟨_, compact_of_cuts L hL, ?_⟩
  rintro _ ⟨i,rfl⟩
  have hs : {x : CadlagPath d | ∀ k, cut k x ∈ L k}ᶜ = ⋃ k, cut k ⁻¹' (L k)ᶜ := by
    ext x; simp
  rw [hs]
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun k => ?_).trans hes.le)
  rw [← Measure.map_apply (continuous_cut k).measurable (hL k).measurableSet.compl]
  exact hLm k i

end CriticalFK.P574
