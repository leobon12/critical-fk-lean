import CriticalFK.P456Laws
import MoT.Pf.S02_B3a

/-! # P456, part 3. The path on a grid up to an exponential time: before and after the minimum are independent -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456
open P143 (shift)
open S42 (IsCauchySide)

/-! ## The exponential time -/

/-- The exponential law with mean 1 on `[0,∞)`. -/
def ex : Measure ℝ≥0 := leb.withDensity fun s => ENNReal.ofReal (Real.exp (-s))

lemma lint_leb {F : ℝ≥0 → ℝ≥0∞} (hF : Measurable F) : ∫⁻ s, F s ∂leb = ∫⁻ x in Ioi (0 : ℝ), F x.toNNReal := by
  rw [leb, lintegral_map hF measurable_real_toNNReal, setLIntegral_congr Ioi_ae_eq_Ici.symm]

lemma meas_expn : Measurable fun s : ℝ≥0 => ENNReal.ofReal (Real.exp (-s)) := by fun_prop

lemma lint_ex {F : ℝ≥0 → ℝ≥0∞} (hF : Measurable F) : ∫⁻ s, F s ∂ex = ∫⁻ s, ENNReal.ofReal (Real.exp (-s)) * F s ∂leb := by
  rw [ex, lintegral_withDensity_eq_lintegral_mul _ meas_expn hF]; rfl

instance : IsProbabilityMeasure ex := ⟨by
  have h := lint_ex (F := fun _ => 1) measurable_const
  rw [lintegral_one] at h
  rw [h, lint_leb (by fun_prop)]
  have h2 : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(x.toNNReal : ℝ))) * 1 = ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp only [Real.coe_toNNReal x (le_of_lt hx), mul_one]
  rw [h2, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0) (.of_forall fun x => (Real.exp_pos _).le),
    integral_exp_neg_Ioi]
  simp⟩

/-- Restart of the Lebesgue integral. -/
lemma leb_from {F : ℝ≥0 → ℝ≥0∞} (hF : Measurable F) (d : ℝ≥0) :
    ∫⁻ s in Ioi d, F (s - d) ∂leb = ∫⁻ s, F s ∂leb := by
  conv_rhs => rw [← MoT.Pf.S02_B3.leb_shift d]
  exact (lintegral_map hF (measurable_id.sub_const d)).symm

/-! ## Words -/

/-- First place of the minimum among `S 0, …, S k`. -/
def dj (k : ℕ) (S : ℕ → ℝ) : ℕ := sInf {i | i ≤ k ∧ ∀ i' ≤ k, S i ≤ S i'}

lemma dj_mem (k : ℕ) (S : ℕ → ℝ) : dj k S ≤ k ∧ ∀ i' ≤ k, S (dj k S) ≤ S i' := by
  refine Nat.sInf_mem (s := {i | i ≤ k ∧ ∀ i' ≤ k, S i ≤ S i'}) ?_
  obtain ⟨i, hi, h⟩ := Finset.exists_min_image (Finset.range (k + 1)) S ⟨0, by simp⟩
  exact ⟨i, Nat.lt_succ_iff.1 (Finset.mem_range.1 hi), fun i' hi' => h i' (Finset.mem_range.2 (Nat.lt_succ_iff.2 hi'))⟩

lemma dj_lt {k i : ℕ} {S : ℕ → ℝ} (h : i < dj k S) : S (dj k S) < S i := by
  have h1 := Nat.notMem_of_lt_sInf h
  have h2 := dj_mem k S
  by_contra hc
  push Not at hc
  exact h1 ⟨h.le.trans h2.1, fun i' hi' => hc.trans (h2.2 i' hi')⟩

lemma dj_eq_iff {j k : ℕ} (hj : j ≤ k) (S : ℕ → ℝ) :
    dj k S = j ↔ (∀ i < j, S j < S i) ∧ ∀ i ≤ k - j, 0 ≤ S (j + i) - S j := by
  constructor
  · rintro rfl
    exact ⟨fun i hi => dj_lt hi, fun i hi => sub_nonneg.2 ((dj_mem k S).2 _ (by omega))⟩
  · rintro ⟨h1, h2⟩
    have h3 := dj_mem k S
    rcases lt_trichotomy (dj k S) j with h | h | h
    · exact absurd (h1 _ h) (not_lt.2 (h3.2 j hj))
    · exact h
    · have := dj_lt h
      have h4 := h2 (dj k S - j) (by omega)
      rw [show j + (dj k S - j) = dj k S by omega] at h4
      linarith

/-- The dyadic times. -/
def dy (m : ℕ) : ℝ≥0 := (Nat.unpair m).1 / 2 ^ (Nat.unpair m).2
def idx (n m : ℕ) : ℕ := ⌊dy m * 2 ^ n⌋₊

/-- What is read of a piece: height, duration, the values at the dyadic times. -/
abbrev W := (ℝ × ℝ) × (ℕ → ℝ)

/-- The part of a word before the minimum. -/
def dcut (n j : ℕ) (S : ℕ → ℝ) : W := ((S 0 - S j, j / 2 ^ n), fun m => if idx n m < j then S (idx n m) - S j else 0)
def dpre (n k : ℕ) (S : ℕ → ℝ) : W := dcut n (dj k S) S
/-- The reversed word. -/
def Rv (k : ℕ) (S : ℕ → ℝ) : ℕ → ℝ := fun i => S (k - i) - S k
/-- The samples of a path. -/
def sm (n : ℕ) (w : SP) : ℕ → ℝ := fun i => w.val (i / 2 ^ n)

lemma meas_sm (n : ℕ) : Measurable (sm n) := measurable_pi_iff.2 fun _ => meas_at _
lemma meas_Rv (k : ℕ) : Measurable (Rv k) := by unfold Rv; fun_prop
lemma meas_dcut (n j : ℕ) : Measurable (dcut n j) := by
  unfold dcut
  refine (by fun_prop : Measurable fun S : ℕ → ℝ => (S 0 - S j, (j : ℝ) / 2 ^ n)).prodMk (measurable_pi_iff.2 fun m => ?_)
  split_ifs <;> fun_prop

lemma measSet_low (j : ℕ) : MeasurableSet {S : ℕ → ℝ | ∀ i < j, S j < S i} := by
  simp only [ofPred_forall]
  exact .iInter fun i => .iInter fun _ => measurableSet_lt (by fun_prop) (by fun_prop)

lemma measSet_up (l : ℕ) : MeasurableSet {S : ℕ → ℝ | ∀ i ≤ l, 0 ≤ S i} := by
  simp only [ofPred_forall]
  exact .iInter fun i => .iInter fun _ => measurableSet_le (by fun_prop) (by fun_prop)

lemma meas_dj (k : ℕ) : Measurable (dj k) := by
  refine measurable_to_countable' fun j => ?_
  by_cases hj : j ≤ k
  · have e : dj k ⁻¹' {j} = {S | ∀ i < j, S j < S i} ∩ (fun S : ℕ → ℝ => fun i => S (j + i) - S j) ⁻¹' {S | ∀ i ≤ k - j, 0 ≤ S i} := by
      ext S; exact dj_eq_iff hj S
    rw [e]
    exact (measSet_low j).inter ((by fun_prop : Measurable fun S : ℕ → ℝ => fun i => S (j + i) - S j) (measSet_up _))
  · have e : dj k ⁻¹' {j} = ∅ := by
      ext S; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      exact fun h => hj (h ▸ (dj_mem k S).1)
    rw [e]; exact .empty

lemma meas_dpre (n k : ℕ) : Measurable (dpre n k) := by
  have h : Measurable fun p : ℕ × (ℕ → ℝ) => dcut n p.1 p.2 := measurable_from_prod_countable_right fun j => meas_dcut n j
  exact h.comp ((meas_dj k).prodMk measurable_id)

/-- The reversed word only sees what comes after the first minimum. -/
lemma dpre_Rv {n k j : ℕ} {S : ℕ → ℝ} (hj : dj k S = j) :
    dpre n k (Rv k S) = dpre n (k - j) (Rv (k - j) fun i => S (j + i) - S j) := by
  have h1 := dj_mem k S
  rw [hj] at h1
  set l := k - j with hl
  have hk : k = j + l := by omega
  set S' : ℕ → ℝ := fun i => S (j + i) - S j with hS'
  have hv : ∀ i ≤ l, Rv l S' i = Rv k S i := by
    intro i hi
    simp only [Rv, hS']
    rw [show k - i = j + (l - i) by omega, hk]; ring
  have hmin : ∀ i ≤ k, Rv k S l ≤ Rv k S i := by
    intro i hi
    simp only [Rv]
    have := h1.2 (k - i) (by omega)
    rw [show k - l = j by omega]; linarith
  have h2 := dj_mem l (Rv l S')
  have h3 := dj_mem k (Rv k S)
  have hle : dj k (Rv k S) ≤ l := Nat.sInf_le ⟨by omega, hmin⟩
  have he : dj k (Rv k S) = dj l (Rv l S') := by
    refine le_antisymm (Nat.sInf_le ⟨h2.1.trans (by omega), fun i hi => ?_⟩) (Nat.sInf_le ⟨hle, fun i hi => ?_⟩)
    · have := h2.2 l le_rfl
      rw [hv _ h2.1, hv _ le_rfl] at this
      exact this.trans (hmin i hi)
    · rw [hv _ hle, hv _ hi]; exact h3.2 i (by omega)
  unfold dpre dcut
  rw [he, hv _ h2.1, hv 0 (Nat.zero_le _)]
  congr 1
  funext m
  split_ifs with h
  · rw [hv _ (h.le.trans h2.1)]
  · rfl

variable {μ : Measure SP}

/-- The factor of the past. -/
def FF (n j : ℕ) (f : W → ℝ≥0∞) (w : SP) : ℝ≥0∞ := {S : ℕ → ℝ | ∀ i < j, S j < S i}.indicator (fun S => f (dcut n j S)) (sm n w)
/-- The factor of the future. -/
def GG (n l : ℕ) (g : W → ℝ≥0∞) (w : SP) : ℝ≥0∞ :=
  {S : ℕ → ℝ | ∀ i ≤ l, 0 ≤ S i}.indicator (fun S => g (dpre n l (Rv l S))) (sm n w)

lemma meas_FF (n j : ℕ) {f : W → ℝ≥0∞} (hf : Measurable f) : Measurable (FF n j f) :=
  ((hf.comp (meas_dcut n j)).indicator (measSet_low j)).comp (meas_sm n)
lemma meas_GG (n l : ℕ) {g : W → ℝ≥0∞} (hg : Measurable g) : Measurable (GG n l g) :=
  ((hg.comp ((meas_dpre n l).comp (meas_Rv l))).indicator (measSet_up l)).comp (meas_sm n)

lemma sm_shift (n j : ℕ) (w : SP) : sm n (shift (j / 2 ^ n) w) = fun i => sm n w (j + i) - sm n w j := by
  funext i
  simp only [sm, P143.shift_val]
  rw [← add_div, ← Nat.cast_add]

lemma FF_stop (n j : ℕ) (f : W → ℝ≥0∞) (w : SP) : FF n j f (stop (j / 2 ^ n) w) = FF n j f w := by
  have h : ∀ i ≤ j, sm n (stop (j / 2 ^ n) w) i = sm n w i := by
    intro i hi
    simp only [sm, stop_val]
    rw [min_eq_left]
    gcongr
  have hc : dcut n j (sm n (stop (j / 2 ^ n) w)) = dcut n j (sm n w) := by
    unfold dcut
    rw [h 0 (Nat.zero_le _), h j le_rfl]
    congr 1
    funext m
    split_ifs with hm
    · rw [h _ hm.le]
    · rfl
  unfold FF indicator
  simp only [mem_ofPred_eq, hc]
  refine if_congr ?_ rfl rfl
  exact forall₂_congr fun i hi => by rw [h i hi.le, h j le_rfl]

/-- For a fixed number of steps. -/
lemma grid_fixed (hμ : IsCauchySide μ) (n k : ℕ) {f g : W → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ w, f (dpre n k (sm n w)) * g (dpre n k (Rv k (sm n w))) ∂μ =
      ∑ j ∈ Finset.range (k + 1), (∫⁻ w, FF n j f w ∂μ) * ∫⁻ w, GG n (k - j) g w ∂μ := by
  have h1 : ∀ w, f (dpre n k (sm n w)) * g (dpre n k (Rv k (sm n w))) =
      ∑ j ∈ Finset.range (k + 1), FF n j f (stop (j / 2 ^ n) w) * GG n (k - j) g (shift (j / 2 ^ n) w) := by
    intro w
    have h2 := (dj_mem k (sm n w)).1
    rw [Finset.sum_eq_single (dj k (sm n w))]
    · have h3 := (dj_eq_iff h2 (sm n w)).1 rfl
      rw [FF_stop, FF, GG, sm_shift]
      simp only [indicator, mem_ofPred_eq]
      rw [ite_eq_left h3.1, ite_eq_left h3.2, dpre_Rv rfl]
      rfl
    · intro j hj hne
      have hj' : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [FF_stop, FF, GG, sm_shift]
      by_cases ha : sm n w ∈ {S : ℕ → ℝ | ∀ i < j, S j < S i}
      · rw [indicator_of_notMem (show (fun i => sm n w (j + i) - sm n w j) ∉ {S : ℕ → ℝ | ∀ i ≤ k - j, 0 ≤ S i} from
          fun hb => hne ((dj_eq_iff hj' (sm n w)).2 ⟨ha, hb⟩).symm), mul_zero]
      · rw [indicator_of_notMem ha, zero_mul]
    · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_iff.2 h2)) h
  simp only [h1]
  refine (lintegral_finsetSum _ (f := fun (j : ℕ) w => FF n j f (stop (j / 2 ^ n) w) * GG n (k - j) g (shift (j / 2 ^ n) w))
    fun j _ => ((meas_FF n j hf).comp (meas_stop _)).mul ((meas_GG n _ hg).comp (P143.measurable_shift _))).trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [markov hμ (j / 2 ^ n) (F := fun a b => FF n j f a * GG n (k - j) g b)
    (((meas_FF n j hf).comp measurable_fst).mul ((meas_GG n _ hg).comp measurable_snd))]
  simp only [FF_stop, lintegral_const_mul _ (meas_GG n (k - j) hg)]
  rw [lintegral_mul_const _ (meas_FF n j hf)]

/-! ## A geometric number of steps -/

lemma tsum_conv (u v : ℕ → ℝ≥0∞) : ∑' k, ∑ j ∈ Finset.range (k + 1), u j * v (k - j) = (∑' j, u j) * ∑' l, v l := by
  have h1 : ∀ k, ∑ j ∈ Finset.range (k + 1), u j * v (k - j) = ∑' j, if j ≤ k then u j * v (k - j) else 0 := by
    intro k
    rw [tsum_eq_sum (s := Finset.range (k + 1)) fun j hj => ite_eq_right fun h => hj (Finset.mem_range.2 (Nat.lt_succ_iff.2 h))]
    exact Finset.sum_congr rfl fun j hj => (ite_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).symm
  simp only [h1]
  rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun j => ?_
  rw [← ENNReal.tsum_mul_left]
  have hi : Function.Injective fun l : ℕ => l + j := add_left_injective j
  rw [← hi.tsum_eq (f := fun k => if j ≤ k then u j * v (k - j) else 0)]
  · refine tsum_congr fun l => ?_
    rw [ite_eq_left (Nat.le_add_left j l), Nat.add_sub_cancel]
  · intro k hk
    by_cases h : j ≤ k
    · exact ⟨k - j, Nat.sub_add_cancel h⟩
    · exact absurd (ite_eq_right h) hk

def stp (n : ℕ) (s : ℝ≥0) : ℕ := ⌊s * 2 ^ n⌋₊
lemma meas_stp (n : ℕ) : Measurable (stp n) := Nat.measurable_floor.comp (by fun_prop)

lemma stp_eq (n : ℕ) (s : ℝ≥0) (k : ℕ) : stp n s = k ↔ (k : ℝ≥0) / 2 ^ n ≤ s ∧ s < (k + 1) / 2 ^ n := by
  rw [stp, Nat.floor_eq_iff zero_le, div_le_iff₀ (by positivity), lt_div_iff₀ (by positivity)]

lemma geom (n k : ℕ) : ex {s | stp n s = k} = ENNReal.ofReal (Real.exp (-((k : ℝ) / 2 ^ n))) * ex {s | stp n s = 0} := by
  have hm : ∀ k, MeasurableSet {s | stp n s = k} := fun k => meas_stp n (measurableSet_singleton k)
  have h1 : ∀ k, ex {s | stp n s = k} = ∫⁻ s, ENNReal.ofReal (Real.exp (-s)) * {s | stp n s = k}.indicator 1 s ∂leb := by
    intro k
    rw [← lint_ex (measurable_one.indicator (hm k)), lintegral_indicator_one (hm k)]
  set d : ℝ≥0 := k / 2 ^ n with hd
  have hF : Measurable fun s : ℝ≥0 => ENNReal.ofReal (Real.exp (-s)) * {s | stp n s = 0}.indicator 1 s :=
    meas_expn.mul (measurable_one.indicator (hm 0))
  rw [h1 k, h1 0, ← lintegral_const_mul _ hF, ← leb_from (hF.const_mul _) d, ← lintegral_indicator measurableSet_Ioi]
  have hz : ∀ᵐ s ∂leb, s ≠ d := by
    have : leb {d} = 0 := by
      rw [leb, Measure.map_apply measurable_real_toNNReal (measurableSet_singleton d)]
      refine measure_mono_null (t := {(d : ℝ)} ∪ Iio 0) ?_ ?_
      · intro x hx
        rcases lt_or_ge x 0 with h | h
        · exact Or.inr h
        · left; rw [← (hx : x.toNNReal = d), Real.coe_toNNReal x h]; rfl
      · rw [measure_union_null_iff]
        refine ⟨?_, ?_⟩
        · exact Measure.restrict_le_self.absolutelyContinuous (by simp)
        · rw [Measure.restrict_apply measurableSet_Iio, show Iio (0 : ℝ) ∩ Ici 0 = ∅ by ext; simp, measure_empty]
    exact measure_eq_zero_iff_ae_notMem.1 this
  refine lintegral_congr_ae (hz.mono fun s hs => ?_)
  rcases lt_or_gt_of_ne hs with h | h
  · dsimp only
    rw [indicator_of_notMem (show s ∉ {s | stp n s = k} from fun hh => absurd ((stp_eq n s k).1 hh).1 (not_le.2 h)),
      indicator_of_notMem (show s ∉ Ioi d from not_lt.2 h.le), mul_zero]
  · dsimp only
    rw [indicator_of_mem (show s ∈ Ioi d from h), ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    have e1 : -((k : ℝ) / 2 ^ n) + -((s - d : ℝ≥0) : ℝ) = -s := by
      rw [NNReal.coe_sub h.le, hd]; push_cast; ring
    rw [e1]
    congr 1
    have e2 : (stp n s = k) ↔ stp n (s - d) = 0 := by
      rw [stp_eq, stp_eq]
      simp only [Nat.cast_zero, zero_div, zero_le, true_and, zero_add]
      rw [tsub_lt_iff_left h.le, hd, ← add_div]
      exact and_iff_right h.le
    unfold indicator
    simp only [mem_ofPred_eq, e2, Pi.one_apply]

/-- The law of (time, path): the time is exponential and independent of the path. -/
abbrev PP (μ : Measure SP) : Measure (ℝ≥0 × SP) := ex.prod μ

def V1 (n : ℕ) (p : ℝ≥0 × SP) : W := dpre n (stp n p.1) (sm n p.2)
def V2 (n : ℕ) (p : ℝ≥0 × SP) : W := dpre n (stp n p.1) (Rv (stp n p.1) (sm n p.2))

lemma meas_V1 (n : ℕ) : Measurable (V1 n) := by
  have h : Measurable fun p : ℕ × SP => dpre n p.1 (sm n p.2) :=
    measurable_from_prod_countable_right fun j => (meas_dpre n j).comp (meas_sm n)
  exact h.comp (((meas_stp n).comp measurable_fst).prodMk measurable_snd)
lemma meas_V2 (n : ℕ) : Measurable (V2 n) := by
  have h : Measurable fun p : ℕ × SP => dpre n p.1 (Rv p.1 (sm n p.2)) :=
    measurable_from_prod_countable_right fun j => (meas_dpre n j).comp ((meas_Rv j).comp (meas_sm n))
  exact h.comp (((meas_stp n).comp measurable_fst).prodMk measurable_snd)

lemma grid_prod (hμ : IsCauchySide μ) (n : ℕ) {f g : W → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ p, f (V1 n p) * g (V2 n p) ∂PP μ = ex {s | stp n s = 0} *
      ((∑' j : ℕ, ENNReal.ofReal (Real.exp (-((j : ℝ) / 2 ^ n))) * ∫⁻ w, FF n j f w ∂μ) *
        ∑' l : ℕ, ENNReal.ofReal (Real.exp (-((l : ℝ) / 2 ^ n))) * ∫⁻ w, GG n l g w ∂μ) := by
  have := hμ.prob
  rw [lintegral_prod (fun p => f (V1 n p) * g (V2 n p)) (((hf.comp (meas_V1 n)).mul (hg.comp (meas_V2 n))).aemeasurable)]
  set Ψ : ℕ → ℝ≥0∞ := fun k => ∫⁻ w, f (dpre n k (sm n w)) * g (dpre n k (Rv k (sm n w))) ∂μ with hΨ
  have h1 : ∫⁻ s, ∫⁻ w, f (V1 n (s, w)) * g (V2 n (s, w)) ∂μ ∂ex = ∫⁻ s, Ψ (stp n s) ∂ex := rfl
  have h2 : ∫⁻ s, Ψ (stp n s) ∂ex = ∑' k, Ψ k * ex {s | stp n s = k} := by
    rw [← lintegral_map (measurable_from_top (f := Ψ)) (meas_stp n), lintegral_countable']
    refine tsum_congr fun k => ?_
    rw [Measure.map_apply (meas_stp n) (measurableSet_singleton k)]; rfl
  rw [h1, h2, ← tsum_conv, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [hΨ, geom n k]
  dsimp only
  rw [grid_fixed hμ n k hf hg, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have e : Real.exp (-((k : ℝ) / 2 ^ n)) = Real.exp (-((j : ℝ) / 2 ^ n)) * Real.exp (-(((k - j : ℕ) : ℝ) / 2 ^ n)) := by
    rw [← Real.exp_add, Nat.cast_sub hjk]; congr 1; ring
  rw [e, ENNReal.ofReal_mul (Real.exp_pos _).le]
  ring

/-- **Independence on the grid.** -/
theorem grid_indep (hμ : IsCauchySide μ) (n : ℕ) {f g : W → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ p, f (V1 n p) * g (V2 n p) ∂PP μ = (∫⁻ p, f (V1 n p) ∂PP μ) * ∫⁻ p, g (V2 n p) ∂PP μ := by
  have := hμ.prob
  have h1 := grid_prod hμ n hf (g := fun _ => 1) measurable_const
  have h2 := grid_prod hμ n (f := fun _ => 1) measurable_const hg
  have h3 := grid_prod hμ n (f := fun _ => 1) (g := fun _ => 1) measurable_const measurable_const
  simp only [mul_one, one_mul, lintegral_one, measure_univ] at h1 h2 h3
  rw [grid_prod hμ n hf hg, h1, h2]
  have key : ∀ c a b a1 b1 : ℝ≥0∞, 1 = c * (a1 * b1) → c * (a * b) = c * (a * b1) * (c * (a1 * b)) := by
    intro c a b a1 b1 h
    calc c * (a * b) = c * (a * b) * 1 := (mul_one _).symm
      _ = c * (a * b) * (c * (a1 * b1)) := by rw [← h]
      _ = _ := by ring
  exact key _ _ _ _ _ h3

end CriticalFK.P456
