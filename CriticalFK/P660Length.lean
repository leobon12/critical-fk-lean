import CriticalFK.P494Couple
import CriticalFK.P494Inputs
import CriticalFK.S48DefsFan

/-! P660: the perimeters of the mixed pair and the limit length, in one coupling: the number of the cell of length `1/P` is the first
perimeter, and the smaller of the two densities is common. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P660
open S48 S03

theorem ring_conc : S03.U3_ringConcentration := P85.U3_ringConcentration_of P494.disk_bounds P494.partition_growth

/-- The perimeter at the length `s`. -/
def perim (P s : ℝ) : ℕ := ⌈s * P⌉₊

/-- The smooth weight. -/
def smooth (s : ℝ) : ℝ := Real.exp (-s - 1 / s)

def rk (k l : ℕ) : ℝ≥0∞ := ENNReal.ofReal (ringKernel k l)

theorem measurable_perim (P : ℝ) : Measurable (perim P) := Nat.measurable_ceil.comp (measurable_id.mul_const P)
theorem measurable_smooth : Measurable smooth := by unfold smooth; fun_prop
theorem smooth_pos (s : ℝ) : 0 < smooth s := Real.exp_pos _

theorem rk_sum (k : ℕ) : ∑' l, rk k l = 2 := by
  have h := ring_conc.1 k
  have h0 : ∀ l, 0 ≤ ringKernel k l := fun l => by unfold ringKernel; positivity
  unfold rk
  rw [← ENNReal.ofReal_tsum_of_nonneg h0 h.summable, h.tsum_eq]; norm_num

/-- Mass of the noncentral perimeters. -/
def far (k : ℕ) : ℝ≥0∞ := ∑' l, if ¬ centralWindow k l then rk k l else 0

theorem far_le (k : ℕ) : far k ≤ 2 := by
  rw [← rk_sum k]; exact ENNReal.tsum_le_tsum fun l => by split_ifs <;> simp

theorem far_tendsto : Tendsto far atTop (𝓝 0) := by
  obtain ⟨c, C, K, hc, hC, h⟩ := ring_conc.2.2.1
  have h1 : Tendsto (fun k : ℕ => ENNReal.ofReal (C * Real.exp (-c * √k))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have h2 : Tendsto (fun k : ℕ => -c * √(k : ℝ)) atTop atBot :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop_of_neg (neg_lt_zero.2 hc)
    simpa using (Real.tendsto_exp_atBot.comp h2).const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun _ => zero_le)
    ((eventually_ge_atTop K).mono fun k hk => h k hk)

/-- Lengths with a second perimeter. -/
def Lam : Measure (ℝ × ℕ) := (volume.restrict (Ioi (0 : ℝ))).prod Measure.count

theorem lam_integral {f : ℝ × ℕ → ℝ≥0∞} (hf : Measurable f) : ∫⁻ q, f q ∂Lam = ∫⁻ s in Ioi 0, ∑' l, f (s, l) := by
  unfold Lam
  rw [lintegral_prod _ hf.aemeasurable]
  exact lintegral_congr fun s => lintegral_count _

theorem measurable_index {A : Type} [MeasurableSpace A] (P : ℝ) (f : ℕ → ℕ → A) : Measurable fun q : ℝ × ℕ => f (perim P q.1) q.2 :=
  (Measurable.of_discrete (f := fun p : ℕ × ℕ => f p.1 p.2)).comp (((measurable_perim P).comp measurable_fst).prodMk measurable_snd)

theorem lam_kernel (P : ℝ) {h : ℝ → ℝ≥0∞} (hh : Measurable h) : ∫⁻ q, h q.1 * rk (perim P q.1) q.2 ∂Lam = 2 * ∫⁻ s in Ioi 0, h s := by
  rw [lam_integral (f := fun q => h q.1 * rk (perim P q.1) q.2) ((hh.comp measurable_fst).mul (measurable_index P rk)), ← lintegral_const_mul _ hh]
  refine lintegral_congr fun s => ?_
  change ∑' l : ℕ, h s * rk (perim P s) l = _
  rw [ENNReal.tsum_mul_left, rk_sum, mul_comm]

theorem lam_far (P : ℝ) {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ q, h q.1 * (if ¬ centralWindow (perim P q.1) q.2 then rk (perim P q.1) q.2 else 0) ∂Lam = ∫⁻ s in Ioi 0, h s * far (perim P s) := by
  rw [lam_integral (f := fun q => h q.1 * (if ¬ centralWindow (perim P q.1) q.2 then rk (perim P q.1) q.2 else 0))
    ((hh.comp measurable_fst).mul (measurable_index P fun k l => if ¬ centralWindow k l then rk k l else 0))]
  refine lintegral_congr fun s => ?_
  change ∑' l : ℕ, h s * (if ¬ centralWindow (perim P s) l then rk (perim P s) l else 0) = _
  rw [ENNReal.tsum_mul_left]; rfl

/-- Density of the finite law. -/
def weightAt (P : ℝ) (k : ℕ) : ℝ := Real.exp (-((k : ℝ) / P) - P / k)
def finDens (P : ℝ) (q : ℝ × ℕ) : ℝ≥0∞ :=
  if centralWindow (perim P q.1) q.2 then ENNReal.ofReal (weightAt P (perim P q.1)) * rk (perim P q.1) q.2 else 0
def limDens (P : ℝ) (q : ℝ × ℕ) : ℝ≥0∞ := ENNReal.ofReal (smooth q.1) * rk (perim P q.1) q.2

theorem measurable_finDens (P : ℝ) : Measurable (finDens P) :=
  measurable_index P fun k l => if centralWindow k l then ENNReal.ofReal (weightAt P k) * rk k l else 0
theorem measurable_limDens (P : ℝ) : Measurable (limDens P) :=
  (measurable_smooth.ennreal_ofReal.comp measurable_fst).mul (measurable_index P rk)

/-- The law of the two perimeters, before normalization. -/
def indexLaw (P : ℝ) : Measure (ℕ × ℕ) :=
  Measure.sum fun p : ℕ × ℕ => (if 0 < p.1 ∧ centralWindow p.1 p.2 then ENNReal.ofReal (I01.perimeterDensity P p.1 * ringKernel p.1 p.2) else 0) •
    Measure.dirac p

theorem index_eq {P : ℝ} (hP : 0 < P) : (Lam.withDensity (finDens P)).map (fun q => (perim P q.1, q.2)) = indexLaw P := by
  have m : Measurable fun q : ℝ × ℕ => (perim P q.1, q.2) := ((measurable_perim P).comp measurable_fst).prodMk measurable_snd
  refine Measure.ext_of_singleton fun ⟨k, l⟩ => ?_
  have hs : MeasurableSet ({(k, l)} : Set (ℕ × ℕ)) := measurableSet_singleton _
  have e : (fun q : ℝ × ℕ => (perim P q.1, q.2)) ⁻¹' {(k, l)} = {s | perim P s = k} ×ˢ {l} := by
    ext q; simp [Prod.ext_iff]
  have hk : MeasurableSet {s | perim P s = k} := measurable_perim P (measurableSet_singleton k)
  rw [Measure.map_apply m hs, withDensity_apply _ (m hs), e, setLIntegral_congr_fun (g := fun _ => if centralWindow k l then
    ENNReal.ofReal (weightAt P k) * rk k l else 0) (hk.prod (measurableSet_singleton l)) (by
      rintro ⟨s, l'⟩ ⟨h1, h2⟩
      obtain rfl : perim P s = k := h1
      obtain rfl : l' = l := h2
      rfl), setLIntegral_const, Lam, Measure.prod_prod, Measure.count_singleton, mul_one, Measure.restrict_apply hk, indexLaw,
    Measure.sum_apply _ hs, tsum_eq_single (k, l) (by
      intro p hp
      rw [Measure.smul_apply, Measure.dirac_apply' _ hs, indicator_of_notMem (by simpa using hp), smul_zero]),
    Measure.smul_apply, Measure.dirac_apply' _ hs, indicator_of_mem (mem_singleton _), Pi.one_apply, smul_eq_mul, mul_one]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have : {s | perim P s = 0} ∩ Ioi 0 = ∅ := by
      refine eq_empty_of_forall_notMem fun s hs => ?_
      have h1 : s * P ≤ 0 := Nat.ceil_eq_zero.1 hs.1
      exact absurd h1 (not_le.2 (mul_pos hs.2 hP))
    rw [this, measure_empty, mul_zero, ite_eq_right (by simp)]
  · have : {s | perim P s = k} ∩ Ioi 0 = Ioc (((k : ℝ) - 1) / P) (k / P) := by
      ext s
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioc, perim, Nat.ceil_eq_iff hk0.ne', Nat.cast_pred hk0,
        div_lt_iff₀ hP, le_div_iff₀ hP]
      refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      by_contra h2
      nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 h2)) hP.le]
    rw [this, Real.volume_Ioc, ← sub_div, sub_sub_cancel]
    by_cases hc : centralWindow k l
    · have h0 : 0 ≤ ringKernel k l := by unfold ringKernel; positivity
      rw [ite_eq_left hc, ite_eq_left ⟨hk0, hc⟩, I01.perimeterDensity, ite_eq_left ⟨hP, hk0⟩, weightAt, rk,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.2), zero_mul]

theorem limit_eq (P : ℝ) : (Lam.withDensity (limDens P)).map Prod.fst =
    (2 : ℝ≥0∞) • (volume.restrict (Ioi (0 : ℝ))).withDensity (fun s => ENNReal.ofReal (smooth s)) := by
  ext A hA
  have m := measurable_smooth.ennreal_ofReal
  have e : ∀ q : ℝ × ℕ, (Prod.fst ⁻¹' A).indicator (limDens P) q = A.indicator (fun s => ENNReal.ofReal (smooth s)) q.1 * rk (perim P q.1) q.2 := by
    intro q
    by_cases h : q.1 ∈ A
    · rw [indicator_of_mem (show q ∈ Prod.fst ⁻¹' A from h), indicator_of_mem h]; rfl
    · rw [indicator_of_notMem (show q ∉ Prod.fst ⁻¹' A from h), indicator_of_notMem h, zero_mul]
  rw [Measure.map_apply measurable_fst hA, withDensity_apply _ (measurable_fst hA), ← lintegral_indicator (measurable_fst hA),
    lintegral_congr e, lam_kernel P (m.indicator hA), lintegral_indicator hA, Measure.smul_apply, withDensity_apply _ hA, smul_eq_mul]

theorem mixedLength_eq (P : ℝ) : S09.normalizedFinite ((Lam.withDensity (limDens P)).map Prod.fst) = mixedLength := by
  have e : (volume.withDensity fun s : ℝ => if 0 < s then ENNReal.ofReal (Real.exp (-s - 1 / s)) else 0) =
      (volume.restrict (Ioi (0 : ℝ))).withDensity (fun s => ENNReal.ofReal (smooth s)) := by
    rw [← withDensity_indicator measurableSet_Ioi]
    rfl
  rw [limit_eq, mixedLength, e, S09.normalizedFinite, S09.normalizedFinite, Measure.smul_apply, smul_smul, smul_eq_mul,
    ENNReal.mul_inv (by simp) (by simp), mul_right_comm, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

end CriticalFK.P660
#print axioms CriticalFK.P660.index_eq
#print axioms CriticalFK.P660.mixedLength_eq
