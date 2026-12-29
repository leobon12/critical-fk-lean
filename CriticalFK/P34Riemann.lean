import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SumIntegralComparisons

/-! Riemann sums of a decreasing integrable function on `(0,∞)`, which may be
unbounded at zero. -/

noncomputable section
open Set MeasureTheory Filter Topology
namespace CriticalFK.P34

lemma antitone_block {f : ℝ → ℝ} (ha : AntitoneOn f (Ioi 0)) (hi : IntegrableOn f (Ioi 0))
    {h : ℝ} (hh : 0 < h) (k : ℕ) :
    h * f (((k + 1 : ℕ) : ℝ) * h) ≤ ∫ t in Ioc ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h), f t := by
  have hv : volume.real (Ioc ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h)) = h := by
    rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal]
    · push_cast; ring
    · push_cast; nlinarith
  have hsub : Ioc ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h) ⊆ Ioi 0 := fun t ht =>
    lt_of_le_of_lt (by positivity) ht.1
  have := setIntegral_mono_on (μ := volume) (f := fun _ => f (((k + 1 : ℕ) : ℝ) * h)) (g := f)
    (s := Ioc ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h))
    (integrableOn_const (by simp)) (hi.mono_set hsub) measurableSet_Ioc
    (fun t ht => ha (hsub ht) (show (0 : ℝ) < ((k + 1 : ℕ) : ℝ) * h by positivity) ht.2)
  rwa [setIntegral_const, hv, smul_eq_mul] at this

lemma antitone_block' {f : ℝ → ℝ} (ha : AntitoneOn f (Ioi 0)) (hi : IntegrableOn f (Ioi 0))
    {h : ℝ} (hh : 0 < h) (k : ℕ) :
    ∫ t in Ioc (((k + 1 : ℕ) : ℝ) * h) (((k + 2 : ℕ) : ℝ) * h), f t ≤
      h * f (((k + 1 : ℕ) : ℝ) * h) := by
  have hv : volume.real (Ioc (((k + 1 : ℕ) : ℝ) * h) (((k + 2 : ℕ) : ℝ) * h)) = h := by
    rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal]
    · push_cast; ring
    · push_cast; nlinarith
  have hsub : Ioc (((k + 1 : ℕ) : ℝ) * h) (((k + 2 : ℕ) : ℝ) * h) ⊆ Ioi 0 := fun t ht =>
    lt_of_le_of_lt (by positivity) ht.1
  have := setIntegral_mono_on (μ := volume) (g := fun _ => f (((k + 1 : ℕ) : ℝ) * h)) (f := f)
    (s := Ioc (((k + 1 : ℕ) : ℝ) * h) (((k + 2 : ℕ) : ℝ) * h))
    (hi.mono_set hsub) (integrableOn_const (by simp)) measurableSet_Ioc
    (fun t ht => ha (show (0 : ℝ) < ((k + 1 : ℕ) : ℝ) * h by positivity) (hsub ht) ht.1.le)
  rwa [setIntegral_const, hv, smul_eq_mul] at this

lemma iUnion_blocks {h : ℝ} (hh : 0 < h) (m : ℕ) :
    ⋃ k : ℕ, Ioc (((k + m : ℕ) : ℝ) * h) (((k + m + 1 : ℕ) : ℝ) * h) = Ioi ((m : ℝ) * h) := by
  ext t
  simp only [mem_iUnion, mem_Ioc, mem_Ioi]
  constructor
  · rintro ⟨k, h1, -⟩
    refine lt_of_le_of_lt ?_ h1
    push_cast; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · intro ht
    have h0 : (m : ℝ) < t / h := (lt_div_iff₀ hh).2 ht
    have hc : m + 1 ≤ ⌈t / h⌉₊ := Nat.lt_ceil.2 h0
    refine ⟨⌈t / h⌉₊ - (m + 1), ?_, ?_⟩
    · rw [← lt_div_iff₀ hh]
      exact Nat.lt_ceil.1 (by omega)
    · rw [← div_le_iff₀ hh, show ⌈t / h⌉₊ - (m + 1) + m + 1 = ⌈t / h⌉₊ by omega]
      exact Nat.le_ceil _

lemma hasSum_blocks {f : ℝ → ℝ} (hi : IntegrableOn f (Ioi 0)) {h : ℝ} (hh : 0 < h) (m : ℕ) :
    HasSum (fun k : ℕ => ∫ t in Ioc (((k + m : ℕ) : ℝ) * h) (((k + m + 1 : ℕ) : ℝ) * h), f t)
      (∫ t in Ioi ((m : ℝ) * h), f t) := by
  rw [← iUnion_blocks hh m]
  refine hasSum_integral_iUnion (fun _ => measurableSet_Ioc) ?_ ?_
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro t ⟨h1, h2⟩ ⟨h3, h4⟩
    rcases lt_or_gt_of_ne hij with h | h
    · have : ((i + m + 1 : ℕ) : ℝ) ≤ ((j + m : ℕ) : ℝ) := by exact_mod_cast (by omega)
      nlinarith
    · have : ((j + m + 1 : ℕ) : ℝ) ≤ ((i + m : ℕ) : ℝ) := by exact_mod_cast (by omega)
      nlinarith
  · rw [iUnion_blocks hh m]
    exact hi.mono_set (Ioi_subset_Ioi (by positivity))

/-- Riemann sums with mesh `h → 0`. -/
theorem riemann_tendsto {f : ℝ → ℝ} (ha : AntitoneOn f (Ioi 0)) (hi : IntegrableOn f (Ioi 0))
    (h0 : ∀ t, 0 < t → 0 ≤ f t) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hl : Tendsto h atTop (𝓝 0)) :
    (∀ n, Summable fun k : ℕ => h n * f (((k + 1 : ℕ) : ℝ) * h n)) ∧
    Tendsto (fun n => ∑' k : ℕ, h n * f (((k + 1 : ℕ) : ℝ) * h n)) atTop
      (𝓝 (∫ t in Ioi 0, f t)) := by
  have b (n : ℕ) := hasSum_blocks hi (hh n) 0
  have b' (n : ℕ) := hasSum_blocks hi (hh n) 1
  simp only [add_zero, Nat.cast_zero, zero_mul, Nat.cast_one, one_mul] at b b'
  have s (n : ℕ) : Summable fun k : ℕ => h n * f (((k + 1 : ℕ) : ℝ) * h n) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (hh n).le (h0 _ (by have := hh n; positivity)))
      (fun k => antitone_block ha hi (hh n) k) (b n).summable
  refine ⟨s, tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n => ∫ t in Ioi (h n), f t)
    ?_ tendsto_const_nhds (fun n => ?_) (fun n => ?_)⟩
  · have e (n : ℕ) : ∫ t in Ioi (h n), f t =
        (∫ t in Ioi 0, f t) - ∫ t in (0 : ℝ)..h n, f t := by
      rw [intervalIntegral.integral_of_le (hh n).le, ← Ioc_union_Ioi_eq_Ioi (hh n).le,
        setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi (hh n).le))]
      ring
    simp only [e]
    have hc : Tendsto (fun n => ∫ t in (0 : ℝ)..h n, f t) atTop (𝓝 0) := by
      have hii : IntegrableOn f (Ioc 0 1) := hi.mono_set Ioc_subset_Ioi_self
      have hci := intervalIntegral.continuousOn_primitive_Icc
        (f := f) (μ := volume) (a := 0) (b := 1) ((integrableOn_Icc_iff_integrableOn_Ioc).2 hii)
      have h1 := (hci 0 (by simp)).tendsto
      simp only [Icc_self, Measure.restrict_singleton, Real.volume_singleton, zero_smul,
        integral_zero_measure] at h1
      have h2 : Tendsto h atTop (𝓝[Icc 0 1] 0) := tendsto_nhdsWithin_iff.2
        ⟨hl, (hl.eventually_lt_const one_pos).mono fun n hn => ⟨(hh n).le, hn.le⟩⟩
      refine (h1.comp h2).congr fun n => ?_
      rw [Function.comp, intervalIntegral.integral_of_le (hh n).le, integral_Icc_eq_integral_Ioc]
    simpa using tendsto_const_nhds.sub hc
  · change ∫ t in Ioi (h n), f t ≤ _
    rw [← (b' n).tsum_eq]
    exact Summable.tsum_le_tsum (fun k => antitone_block' ha hi (hh n) k) (b' n).summable (s n)
  · change _ ≤ ∫ t in Ioi 0, f t
    rw [← (b n).tsum_eq]
    exact Summable.tsum_le_tsum (fun k => antitone_block ha hi (hh n) k) (s n) (b n).summable

end CriticalFK.P34
