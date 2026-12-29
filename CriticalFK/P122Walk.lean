import CriticalFK.S06StatementsEstimates

/-! U4.10-walk. The proof uses no stopping times: with `ψ = 1` at killed states and
`ψ(w) = M - exp (-λ w)` at living ones, `exp (θ · visits) ψ` is a supermartingale. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P122

/-- The bound `M = 1 + e^15` of the test function. -/
def MM : ℝ := 1 + Real.exp 15

lemma MM_gt : 2 < MM := by
  have : (15 : ℝ) + 1 ≤ Real.exp 15 := Real.add_one_le_exp 15
  unfold MM; linarith

lemma MM_pos : 0 < MM := by linarith [MM_gt]

lemma integral_exp_two (t : ℝ) : ∫ g, Real.exp (t * g) ∂(gaussianReal 0 2) = Real.exp (t ^ 2) := by
  have h : mgf id (gaussianReal 0 2) t = _ := congrFun (mgf_id_gaussianReal (μ := 0) (v := 2)) t
  simp only [mgf, id] at h
  rw [h]; congr 1; push_cast; ring

/-- The test function at the next position. -/
def psi (l u : ℝ) : ℝ := if 0 ≤ u then MM - Real.exp (-l * u) else 1

lemma one_le_psi {l u : ℝ} (hl : 0 ≤ l) : 1 ≤ psi l u := by
  unfold psi
  split_ifs with h
  · have : Real.exp (-l * u) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    linarith [MM_gt]
  · exact le_rfl

lemma psi_le {l u : ℝ} : psi l u ≤ MM := by
  unfold psi
  split_ifs with h
  · linarith [Real.exp_pos (-l * u)]
  · linarith [MM_gt]

lemma measurable_psi (l : ℝ) : Measurable (psi l) :=
  Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

lemma psi_dom {l w g : ℝ} (hl : 0 < l) (hw : 0 ≤ w) :
    psi l (w + g) ≤ MM - Real.exp (-l * w) * Real.exp (-l * g) +
      Real.exp (-l * w) * (Real.exp (-(15 / l)) * Real.exp (-(l + 1) * g)) := by
  have e1 : Real.exp (-l * w) * Real.exp (-l * g) = Real.exp (-l * (w + g)) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : 0 ≤ Real.exp (-l * w) * (Real.exp (-(15 / l)) * Real.exp (-(l + 1) * g)) := by
    positivity
  rw [e1]
  unfold psi
  split_ifs with h
  · linarith
  · by_cases h2 : Real.exp (-l * (w + g)) ≤ Real.exp 15
    · unfold MM; linarith
    · rw [not_le, Real.exp_lt_exp] at h2
      have h3 : 15 / l ≤ -g := by
        rw [div_le_iff₀ hl]; nlinarith [mul_nonneg hl.le hw]
      have h4 : Real.exp (-l * (w + g)) ≤
          Real.exp (-l * w) * (Real.exp (-(15 / l)) * Real.exp (-(l + 1) * g)) := by
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        linarith
      linarith [MM_gt]

lemma scalar_gain {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) :
    1 + l ^ 2 / 2 ≤ Real.exp (l ^ 2) - Real.exp (-(15 / l)) * Real.exp ((l + 1) ^ 2) := by
  have h1 := Real.add_one_le_exp (l ^ 2)
  have hx : (11 : ℝ) / l ≤ 15 / l - (l + 1) ^ 2 := by
    have : (4 : ℝ) ≤ 4 / l := by rw [le_div_iff₀ hl]; linarith
    have e : (15 : ℝ) / l = 11 / l + 4 / l := by ring
    nlinarith
  have h2 : Real.exp (-(15 / l)) * Real.exp ((l + 1) ^ 2) ≤ Real.exp (-(11 / l)) := by
    rw [← Real.exp_add, Real.exp_le_exp]; linarith
  have hp : 0 < 11 / l := by positivity
  have h3 : Real.exp (-(11 / l)) ≤ l ^ 2 / 2 := by
    have h4 := Real.quadratic_le_exp_of_nonneg hp.le
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    refine le_trans ?_ h4
    have e : (l ^ 2 / 2)⁻¹ = (2 / 121) * (11 / l) ^ 2 := by field_simp; norm_num
    rw [e]; nlinarith [sq_nonneg (11 / l)]
  linarith

/-- **One step** of the test function. -/
lemma psi_step {l w : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (hw : 0 ≤ w) :
    ∫ g, psi l (w + g) ∂(gaussianReal 0 2) ≤ psi l w - Real.exp (-l * w) * (l ^ 2 / 2) := by
  have i1 := integrable_exp_mul_gaussianReal (μ := 0) (v := 2) (-l)
  have i2 := integrable_exp_mul_gaussianReal (μ := 0) (v := 2) (-(l + 1))
  have i3 := (integrable_const (μ := gaussianReal 0 2) MM).sub (i1.const_mul (Real.exp (-l * w)))
  have i4 := (i2.const_mul (Real.exp (-(15 / l)))).const_mul (Real.exp (-l * w))
  have i0 : Integrable (fun g => psi l (w + g)) (gaussianReal 0 2) := by
    refine Integrable.of_bound ((measurable_psi l).comp
      (measurable_const.add measurable_id)).aestronglyMeasurable MM (Eventually.of_forall fun g => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [one_le_psi (u := w + g) hl.le])]
    exact psi_le
  refine (integral_mono i0 (i3.add i4) fun g => psi_dom hl hw).trans ?_
  have e := integral_add i3 i4
  have e3 := integral_sub (integrable_const (μ := gaussianReal 0 2) MM)
    (i1.const_mul (Real.exp (-l * w)))
  simp only [Pi.add_apply, Pi.sub_apply] at e e3 ⊢
  rw [e, e3, integral_const_mul, integral_const_mul, integral_const_mul, integral_exp_two,
    integral_exp_two]
  simp only [integral_const, probReal_univ, neg_sq, smul_eq_mul, one_mul]
  have h := scalar_gain hl hl1
  have hp := Real.exp_pos (-l * w)
  have h5 := mul_le_mul_of_nonneg_left h hp.le
  rw [psi, ite_eq_left hw]
  nlinarith

/-! ### Sequences -/

def Alive (n : ℕ) (c : ℕ → ℝ) : Prop := ∀ i ≤ n, 0 ≤ c i

/-- Living visits to the band `[0,a]` before time `n`. -/
def cnt (a : ℝ) (n : ℕ) (c : ℕ → ℝ) : ℕ :=
  ((Finset.range n).filter fun i => Alive i c ∧ c i ≤ a).card

lemma measurableSet_alive (n : ℕ) : MeasurableSet {c | Alive n c} := by
  simp only [Alive, ofPred_forall]
  exact .iInter fun i => .iInter fun _ => measurableSet_le measurable_const (measurable_pi_apply i)

lemma measurable_cnt (a : ℝ) (n : ℕ) : Measurable (cnt a n) := by
  unfold cnt
  simp only [Finset.card_filter]
  refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_alive i).inter (measurableSet_le (measurable_pi_apply i) measurable_const)

lemma cnt_succ (a : ℝ) (n : ℕ) (c : ℕ → ℝ) :
    cnt a (n + 1) c = cnt a n c + if Alive n c ∧ c n ≤ a then 1 else 0 := by
  simp only [cnt, Finset.card_filter, Finset.sum_range_succ]

lemma cnt_congr {a : ℝ} {n : ℕ} {c d : ℕ → ℝ} (h : ∀ i < n, c i = d i) :
    cnt a n c = cnt a n d := by
  unfold cnt
  congr 1
  refine Finset.filter_congr fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [h i hi]
  refine and_congr_left fun _ => forall₂_congr fun j hj => ?_
  rw [h j (hj.trans_lt hi)]

lemma cnt_mono (a : ℝ) {m n : ℕ} (h : m ≤ n) (c : ℕ → ℝ) : cnt a m c ≤ cnt a n c :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

/-- The rate of the exponential bound. -/
def rate (B l : ℝ) : ℝ := Real.exp (-B) * (l ^ 2 / 2) / MM

lemma rate_pos (B : ℝ) {l : ℝ} (hl : 0 < l) : 0 < rate B l := by
  have := MM_pos; unfold rate; positivity

lemma rate_le_one {B l : ℝ} (hB : 0 ≤ B) (hl : 0 < l) (hl1 : l ≤ 1) : rate B l ≤ 1 := by
  unfold rate
  rw [div_le_one MM_pos]
  have h1 : Real.exp (-B) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : l ^ 2 / 2 ≤ 1 := by nlinarith
  have := mul_le_mul h1 h2 (by positivity) zero_le_one
  linarith [MM_gt]

/-- The supermartingale. -/
def zed (t l a : ℝ) (n : ℕ) (c : ℕ → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (t * cnt a n c) * if Alive n c then psi l (c n) else 1)

lemma kernel_step {B l a : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (ha : l * a ≤ B) (n : ℕ)
    (c : ℕ → ℝ) :
    ∫⁻ g, ENNReal.ofReal (Real.exp (rate B l * cnt a (n + 1) c) *
      if Alive n c then psi l (c n + g) else 1) ∂(gaussianReal 0 2) ≤ zed (rate B l) l a n c := by
  unfold zed
  by_cases hA : Alive n c
  · simp only [hA, ite_true]
    have hw : 0 ≤ c n := hA n le_rfl
    have hnn : ∀ g, 0 ≤ psi l (c n + g) := fun g => by linarith [one_le_psi (u := c n + g) hl.le]
    simp_rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rw [lintegral_const_mul _ (show Measurable fun g => ENNReal.ofReal (psi l (c n + g)) from
        ((measurable_psi l).comp (measurable_const.add measurable_id)).ennreal_ofReal),
      ← ofReal_integral_eq_lintegral_ofReal ?_ (Eventually.of_forall hnn),
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    swap
    · refine Integrable.of_bound ((measurable_psi l).comp
        (measurable_const.add measurable_id)).aestronglyMeasurable MM
        (Eventually.of_forall fun g => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn g)]
      exact psi_le
    refine ENNReal.ofReal_le_ofReal ?_
    have hs := psi_step hl hl1 hw
    rw [cnt_succ]
    by_cases hb : c n ≤ a
    · rw [ite_eq_left ⟨hA, hb⟩]
      push_cast
      rw [mul_add, Real.exp_add, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
      have h1 : Real.exp (-B) ≤ Real.exp (-l * c n) :=
        Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hb hl.le])
      have h2 : rate B l * psi l (c n) ≤ Real.exp (-l * c n) * (l ^ 2 / 2) := by
        have e : rate B l * MM = Real.exp (-B) * (l ^ 2 / 2) := by
          unfold rate; field_simp [MM_pos.ne']
        have := mul_le_mul_of_nonneg_left (psi_le (l := l) (u := c n)) (rate_pos B hl).le
        have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ l ^ 2 / 2 by positivity)
        linarith
      have h3 : ∫ g, psi l (c n + g) ∂(gaussianReal 0 2) ≤ Real.exp (-rate B l) * psi l (c n) := by
        have h4 := Real.add_one_le_exp (-rate B l)
        have h5 := mul_le_mul_of_nonneg_right h4
          (show 0 ≤ psi l (c n) by linarith [one_le_psi (u := c n) hl.le])
        nlinarith
      calc Real.exp (rate B l * 1) * ∫ g, psi l (c n + g) ∂(gaussianReal 0 2)
          ≤ Real.exp (rate B l * 1) * (Real.exp (-rate B l) * psi l (c n)) :=
            mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg _)
        _ = psi l (c n) := by
            rw [← mul_assoc, ← Real.exp_add]; simp
    · rw [ite_eq_right fun h => hb h.2, add_zero]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
      have : 0 ≤ Real.exp (-l * c n) * (l ^ 2 / 2) := by positivity
      linarith
  · simp only [hA, ite_false, cnt_succ, false_and, add_zero, lintegral_const, measure_univ, mul_one,
      le_refl]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The hypothesis on the process up to the horizon `N`: each increment is `N(0,2)` and
independent of the past. The starting height is arbitrary. -/
structure IsWalkTo (P : Measure Ω) (W : ℕ → Ω → ℝ) (N : ℕ) : Prop where
  meas : ∀ n, Measurable (W n)
  law : ∀ n < N, P.map (fun ω => W (n + 1) ω - W n ω) = gaussianReal 0 2
  indep : ∀ n < N, IndepFun (fun ω (i : ℕ) => W (min i n) ω) (fun ω => W (n + 1) ω - W n ω) P

lemma zed_le [IsProbabilityMeasure P] {W : ℕ → Ω → ℝ} {N : ℕ} (hW : IsWalkTo P W N) {B l a : ℝ}
    (hl : 0 < l) (hl1 : l ≤ 1) (ha : l * a ≤ B) :
    ∀ n ≤ N, ∫⁻ ω, zed (rate B l) l a n (fun i => W i ω) ∂P ≤ ENNReal.ofReal MM := by
  intro n
  induction n with
  | zero =>
    intro _
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal MM) fun ω => ?_).trans (by simp)
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [cnt, Finset.range_zero, Finset.filter_empty, Finset.card_empty, Nat.cast_zero,
      mul_zero, Real.exp_zero, one_mul]
    split_ifs
    · exact psi_le
    · linarith [MM_gt]
  | succ n ih =>
    intro hn
    refine le_trans ?_ (ih (by omega))
    let F : (ℕ → ℝ) × ℝ → ℝ≥0∞ := fun p =>
      ENNReal.ofReal (Real.exp (rate B l * cnt a (n + 1) p.1) *
        if Alive n p.1 then psi l (p.1 n + p.2) else 1)
    have hF : Measurable F := by
      refine Measurable.ennreal_ofReal (Measurable.mul ?_ ?_)
      · have : Measurable fun p : (ℕ → ℝ) × ℝ => (cnt a (n + 1) p.1 : ℝ) :=
          (measurable_from_top (f := fun k : ℕ => (k : ℝ))).comp
            ((measurable_cnt a (n + 1)).comp measurable_fst)
        exact (this.const_mul _).exp
      · exact Measurable.ite (measurable_fst (measurableSet_alive n))
          ((measurable_psi l).comp (((measurable_pi_apply n).comp measurable_fst).add
            measurable_snd)) measurable_const
    let past : Ω → ℕ → ℝ := fun ω i => W (min i n) ω
    have hpast : Measurable past := measurable_pi_iff.2 fun i => hW.meas _
    have hD : Measurable fun ω => W (n + 1) ω - W n ω := (hW.meas _).sub (hW.meas _)
    have hagree : ∀ ω, ∀ i < n + 1, past ω i = W i ω := fun ω i hi => by
      simp only [past]; rw [min_eq_left (by omega)]
    have hal : ∀ ω, Alive n (past ω) ↔ Alive n fun i => W i ω := fun ω =>
      forall₂_congr fun i hi => by rw [hagree ω i (by omega)]
    have h1 : ∀ ω, zed (rate B l) l a (n + 1) (fun i => W i ω) =
        F (past ω, W (n + 1) ω - W n ω) := fun ω => by
      simp only [zed, F]
      rw [cnt_congr (hagree ω), hagree ω n (by omega), add_sub_cancel]
      congr 2
      have h2 : Alive (n + 1) (fun i => W i ω) ↔
          Alive n (fun i => W i ω) ∧ 0 ≤ W (n + 1) ω := by
        constructor
        · exact fun h => ⟨fun i hi => h i (by omega), h _ le_rfl⟩
        · rintro ⟨h, h'⟩ i hi
          rcases Nat.lt_or_ge n i with h3 | h3
          · rwa [show i = n + 1 by omega]
          · exact h i h3
      by_cases hA : Alive n fun i => W i ω
      · rw [ite_eq_left ((hal ω).2 hA)]
        by_cases h0 : 0 ≤ W (n + 1) ω
        · rw [ite_eq_left (h2.2 ⟨hA, h0⟩)]
        · rw [ite_eq_right fun h => h0 (h2.1 h).2, psi, ite_eq_right h0]
      · rw [ite_eq_right fun h => hA ((hal ω).1 h), ite_eq_right fun h => hA (h2.1 h).1]
    have h3 := (indepFun_iff_map_prod_eq_prod_map_map hpast.aemeasurable hD.aemeasurable).1
      (hW.indep n (by omega))
    have : IsProbabilityMeasure (P.map past) := 
      ⟨by rw [Measure.map_apply hpast .univ, preimage_univ, measure_univ]⟩
    calc ∫⁻ ω, zed (rate B l) l a (n + 1) (fun i => W i ω) ∂P
        = ∫⁻ ω, F (past ω, W (n + 1) ω - W n ω) ∂P := lintegral_congr h1
      _ = ∫⁻ p, F p ∂((P.map past).prod (gaussianReal 0 2)) := by
          rw [← hW.law n (by omega), ← h3, lintegral_map hF (hpast.prodMk hD)]
      _ = ∫⁻ c, ∫⁻ g, F (c, g) ∂(gaussianReal 0 2) ∂(P.map past) := lintegral_prod _ hF.aemeasurable
      _ ≤ ∫⁻ c, zed (rate B l) l a n c ∂(P.map past) :=
          lintegral_mono fun c => kernel_step hl hl1 ha n c
      _ ≤ ∫⁻ ω, zed (rate B l) l a n (past ω) ∂P := le_of_eq (lintegral_map' (Measurable.ennreal_ofReal (Measurable.mul
            (((measurable_from_top (f := fun k : ℕ => (k : ℝ))).comp
              (measurable_cnt a n)).const_mul _).exp
            (Measurable.ite (measurableSet_alive n) ((measurable_psi l).comp
              (measurable_pi_apply n)) measurable_const))).aemeasurable hpast.aemeasurable)
      _ = ∫⁻ ω, zed (rate B l) l a n (fun i => W i ω) ∂P := by
          refine lintegral_congr fun ω => ?_
          unfold zed
          rw [cnt_congr fun i hi => hagree ω i (by omega), hagree ω n (by omega)]
          simp only [hal ω]

/-- **The visit bound** up to a finite horizon, for any starting height. -/
theorem visits_le [IsProbabilityMeasure P] {W : ℕ → Ω → ℝ} {N : ℕ} (hW : IsWalkTo P W N) {B l a : ℝ}
    (hB : 0 ≤ B) (hl : 0 < l) (hl1 : l ≤ 1) (ha : l * a ≤ B) (k : ℕ) :
    P {ω | k ≤ cnt a (N + 1) fun i => W i ω} ≤
      ENNReal.ofReal (Real.exp 1 * MM * Real.exp (-(rate B l * k))) := by
  set t := rate B l
  have ht : 0 < t := rate_pos B hl
  have hp : ∀ x : ℝ, 0 < Real.exp x := Real.exp_pos
  have hmc : Measurable fun ω => cnt a (N + 1) fun i => W i ω :=
    (measurable_cnt a (N + 1)).comp (measurable_pi_iff.2 hW.meas)
  have hset : MeasurableSet {ω | k ≤ cnt a (N + 1) fun i => W i ω} :=
    hmc (measurableSet_Ici (a := k))
  have h1 : ENNReal.ofReal (Real.exp (t * k - 1)) * P {ω | k ≤ cnt a (N + 1) fun i => W i ω} ≤
      ENNReal.ofReal MM := by
    rw [← lintegral_indicator_const hset]
    refine (lintegral_mono fun ω => ?_).trans (zed_le hW hl hl1 ha N le_rfl)
    by_cases hω : k ≤ cnt a (N + 1) fun i => W i ω
    · rw [indicator_of_mem (show ω ∈ {ω | k ≤ cnt a (N + 1) fun i => W i ω} from hω)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : (k : ℝ) ≤ cnt a N (fun i => W i ω) + 1 := by
        have : k ≤ cnt a N (fun i => W i ω) + 1 := by
          rw [cnt_succ] at hω
          split_ifs at hω <;> omega
        exact_mod_cast this
      have h3 : Real.exp (t * k - 1) ≤ Real.exp (t * cnt a N fun i => W i ω) := by
        refine Real.exp_le_exp.2 ?_
        have := rate_le_one hB hl hl1
        nlinarith
      refine h3.trans (le_mul_of_one_le_right (hp _).le ?_)
      split_ifs
      · exact one_le_psi hl.le
      · exact le_rfl
    · rw [indicator_of_notMem (show ω ∉ {ω | k ≤ cnt a (N + 1) fun i => W i ω} from hω)]
      exact zero_le
  have h4 : ENNReal.ofReal (Real.exp 1 * MM * Real.exp (-(t * k))) =
      ENNReal.ofReal (Real.exp (-(t * k - 1))) * ENNReal.ofReal MM := by
    rw [← ENNReal.ofReal_mul (hp _).le]; congr 1
    rw [neg_sub, sub_eq_add_neg, Real.exp_add]; ring
  rw [h4]
  calc P {ω | k ≤ cnt a (N + 1) fun i => W i ω}
      = ENNReal.ofReal (Real.exp (-(t * k - 1))) * (ENNReal.ofReal (Real.exp (t * k - 1)) *
          P {ω | k ≤ cnt a (N + 1) fun i => W i ω}) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (hp _).le, ← Real.exp_add]; simp
    _ ≤ _ := mul_le_mul_right h1 _

end CriticalFK.P122
