import CriticalFK.P162Intensity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P162
open S08

lemma rawMove_atom (a : RawMove) : rawMoveLaw S03.cStar S03.f S03.gTilde {a} =
    ENNReal.ofReal (sideWeight S03.cStar S03.f S03.gTilde a.2) := by
  rw [rawMoveLaw, Measure.sum_apply _ (measurableSet_singleton a), tsum_eq_single a]
  · simp [moveWeight]
  · intro c hc
    simp [hc]

lemma rawMove_Ioc {a b P : ℝ} (ha : 0 < a) (hP : 0 < P) :
    (rawMoveLaw S03.cStar S03.f S03.gTilde
      {x | x.1 = .left ∧ (x.2 : ℝ) / P ∈ Ioc a b}).toReal =
      ∑ n ∈ Finset.Ioc ⌊a * P⌋₊ ⌊b * P⌋₊,
        sideWeight S03.cStar S03.f S03.gTilde (n : ℤ) := by
  let g : ℕ → RawMove := fun n => (.left, n)
  have hinj : Function.Injective g := by
    intro n m h
    have hh : (n : ℤ) = m := congrArg Prod.snd h
    exact_mod_cast hh
  have he : {x : RawMove | x.1 = .left ∧ (x.2 : ℝ) / P ∈ Ioc a b} =
      ((Finset.Ioc ⌊a * P⌋₊ ⌊b * P⌋₊).image g : Set RawMove) := by
    ext x
    simp only [mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Finset.mem_Ioc, mem_Ioc]
    constructor
    · rintro ⟨hx, hl, hu⟩
      have hd : 0 ≤ x.2 := by
        have hh := (lt_div_iff₀ hP).1 (ha.trans hl)
        exact_mod_cast (le_of_lt (by simpa using hh : (0 : ℝ) < x.2))
      have hcast : (x.2.toNat : ℤ) = x.2 := Int.toNat_of_nonneg hd
      have hcastR : (x.2.toNat : ℝ) = (x.2 : ℝ) := by exact_mod_cast hcast
      refine ⟨x.2.toNat, ⟨?_, ?_⟩, ?_⟩
      · rw [Nat.floor_lt (mul_pos ha hP).le]
        rw [hcastR]
        exact (lt_div_iff₀ hP).1 hl
      · apply Nat.le_floor
        rw [hcastR]
        exact (div_le_iff₀ hP).1 hu
      · exact Prod.ext hx.symm hcast
    · rintro ⟨n, ⟨hl, hu⟩, rfl⟩
      refine ⟨rfl, ?_, ?_⟩
      · exact (lt_div_iff₀ hP).2 (by exact_mod_cast (Nat.floor_lt (mul_pos ha hP).le).1 hl)
      · apply (div_le_iff₀ hP).2
        have hn : n ≠ 0 := by omega
        exact_mod_cast (Nat.le_floor_iff' hn).1 hu
  rw [he, ← sum_measure_singleton, Finset.sum_image (fun _ _ _ _ h => hinj h)]
  simp_rw [rawMove_atom]
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  apply Finset.sum_congr rfl
  intro n hn
  exact ENNReal.toReal_ofReal (sideWeight_nonneg n)

lemma marked_Ioc_intensity (hd : S03.U3_criticalDisk) (hs : S03.U3_smooth)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun P : ℝ => F05.peelingTime P *
      (rawMoveLaw S03.cStar S03.f S03.gTilde
        {x | x.1 = .left ∧ (x.2 : ℝ) / P ∈ Ioc a b}).toReal)
      atTop (𝓝 ((a⁻¹ - b⁻¹) / 2)) := by
  apply (lattice_intensity (positive_side_tail hd hs) ha hab).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
  rw [rawMove_Ioc ha hP]

lemma marked_Ioo_intensity (h : S08.E5_1) (hd : S03.U3_criticalDisk)
    (hs : S03.U3_smooth) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun P : ℝ => F05.peelingTime P *
      (rawMoveLaw S03.cStar S03.f S03.gTilde
        {x | x.1 = .left ∧ (x.2 : ℝ) / P ∈ Ioo a b}).toReal)
      atTop (𝓝 ((a⁻¹ - b⁻¹) / 2)) := by
  let _ := rawMove_probability h
  have hb := ha.trans hab
  rw [tendsto_order]
  constructor
  · intro l hl
    have hc : ContinuousAt (fun c : ℝ => (a⁻¹ - c⁻¹) / 2) b :=
      (continuousAt_const.sub (continuousAt_id.inv₀ hb.ne')).div_const 2
    have ht := hc.tendsto.mono_left (show 𝓝[<] b ≤ 𝓝 b from nhdsWithin_le_nhds)
    have he : ∀ᶠ c : ℝ in 𝓝[<] b, a < c ∧ c < b ∧ l < (a⁻¹ - c⁻¹) / 2 := by
      filter_upwards [(eventually_gt_nhds hab).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin, ht.eventually (eventually_gt_nhds hl)] with c hc₁ hc₂ hc₃
      exact ⟨hc₁, hc₂, hc₃⟩
    obtain ⟨c, hac, hcb, hlc⟩ := he.exists
    filter_upwards [(marked_Ioc_intensity hd hs ha hac).eventually (eventually_gt_nhds hlc),
      eventually_gt_atTop (1 : ℝ)] with P hlt hP
    apply hlt.trans_le
    have hlog := log_pos hP
    apply mul_le_mul_of_nonneg_left _ (by unfold F05.peelingTime; positivity)
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono
    intro x hx
    exact ⟨hx.1, hx.2.1, hx.2.2.trans_lt hcb⟩
  · intro u hu
    filter_upwards [(marked_Ioc_intensity hd hs ha hab).eventually (eventually_lt_nhds hu),
      eventually_gt_atTop (1 : ℝ)] with P hlt hP
    apply lt_of_le_of_lt _ hlt
    have hlog := log_pos hP
    apply mul_le_mul_of_nonneg_left _ (by unfold F05.peelingTime; positivity)
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono
    intro x hx
    exact ⟨hx.1, hx.2.1, hx.2.2.le⟩

lemma cauchy_levy_interval {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (∫ x in Ioo a b, 1 / (2 * x ^ 2)) = (a⁻¹ - b⁻¹) / 2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  have hn : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [uIcc_of_le hab.le]
    simp only [mem_Icc, not_and]
    intro h
    linarith
  have hi := integral_zpow (a := a) (b := b) (n := -2) (Or.inr ⟨by norm_num, hn⟩)
  norm_num at hi
  calc
    _ = (1 / 2 : ℝ) * ∫ x in a..b, (x ^ 2)⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1
      funext x
      simp only [one_div, mul_inv_rev]
      ring
    _ = _ := by rw [hi]; ring

/-- Sixth clause of L5.10e, with the open interval and exact Levy density. -/
theorem levy_intensity (h : S08.E5_1) (hd : S03.U3_criticalDisk) (hs : S03.U3_smooth) :
    ∀ a b : ℝ, 0 < a → a < b →
    Tendsto (fun P : ℝ => F05.peelingTime P *
      (rawMoveLaw S03.cStar S03.f S03.gTilde
        {x | x.1 = .left ∧ (x.2 : ℝ) / P ∈ Ioo a b}).toReal)
      atTop (𝓝 (∫ x in Ioo a b, 1 / (2 * x ^ 2))) := by
  intro a b ha hab
  rw [cauchy_levy_interval ha hab]
  exact marked_Ioo_intensity h hd hs ha hab

end CriticalFK.P162
