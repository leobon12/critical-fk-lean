import CriticalFK.P494Density
import CriticalFK.P161RingWords
import CriticalFK.S09StatementsReservoir
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! P494: the base weights of a cell of scales with nearly equal perimeters, and the ranks of the ring word. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P494
open S03 S09

/-- The tested perimeter. -/
def tested (side : Bool) (p : ℕ × ℕ) : ℕ := if side then p.2 else p.1

/-- The pair of perimeters lies in the cell. -/
def InCell (side : Bool) (J : Set ℝ) (η : ℝ) (n : ℕ) (p : ℕ × ℕ) : Prop :=
  (tested side p : ℝ) / B n ∈ J ∧ |(p.1 : ℝ) / B n - p.2 / B n| < η

def cellSum (side : Bool) (J : Set ℝ) (η : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∑' p : ℕ × ℕ, if InCell side J η n p then ENNReal.ofReal (basePairWeight n p.1 p.2) else 0

def windowSum (side : Bool) (a b : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∑' p : ℕ × ℕ, if scaleWindow a b n (tested side p) then ENNReal.ofReal (basePairWeight n p.1 p.2) else 0

theorem weight_symm (n k l : ℕ) : basePairWeight n k l = basePairWeight n l k := by
  unfold basePairWeight ringKernel
  rw [add_comm l k, Nat.choose_symm_add]; ring

theorem cellSum_swap (J : Set ℝ) (η : ℝ) (n : ℕ) : cellSum true J η n = cellSum false J η n := by
  unfold cellSum
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
  refine tsum_congr fun p => ?_
  have e : InCell true J η n (Equiv.prodComm ℕ ℕ p) ↔ InCell false J η n p := by
    simp only [InCell, tested, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, ite_true, Bool.false_eq_true, ite_false]
    rw [abs_sub_comm]
  rw [if_congr e rfl rfl]
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [weight_symm]

theorem windowSum_swap (a b : ℝ) (n : ℕ) : windowSum true a b n = windowSum false a b n := by
  unfold windowSum
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
  refine tsum_congr fun p => ?_
  simp only [tested, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, ite_true, Bool.false_eq_true, ite_false]
  rw [weight_symm]

/-- The observation: both scaled perimeters. -/
def seen (n k l : ℕ) : Measure (ℝ × ℝ) := Measure.dirac ((k : ℝ) / B n, (l : ℝ) / B n)

theorem seen_weakly (h : CriticalFK.S09.U5_18a) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    FiniteWeakly (baseMixture a b seen) (perimeterMixture a b fun s => Measure.dirac (s, s)) := by
  refine h (ℝ × ℝ) seen (fun s => Measure.dirac (s, s)) (fun _ _ _ => by unfold seen; infer_instance) (fun _ _ => inferInstance)
    (Measure.measurable_dirac.comp (by fun_prop)) (fun k l s _ hk hl => ?_) a b ha hab
  refine ⟨fun _ => by unfold seen; infer_instance, inferInstance, fun f hf _ => ?_⟩
  simp only [seen, integral_dirac]
  exact (hf.tendsto (s, s)).comp (hk.prodMk_nhds hl)

theorem mixture_eq (a b : ℝ) : perimeterMixture a b (fun s => Measure.dirac (s, s)) = (scaleLaw (Icc a b)).map fun s => (s, s) := by
  rw [← Measure.bind_dirac_eq_map _ (by fun_prop : Measurable fun s : ℝ => (s, s))]
  rfl

/-- Weak convergence of finite measures gives the masses of the sets with a null boundary. -/
theorem finite_portmanteau {μ : ℕ → FiniteMeasure (ℝ × ℝ)} {ν : FiniteMeasure (ℝ × ℝ)} (ht : Tendsto μ atTop (𝓝 ν)) {A : Set (ℝ × ℝ)}
    (hA : (ν : Measure (ℝ × ℝ)) (frontier A) = 0) : Tendsto (fun n => (μ n : Measure (ℝ × ℝ)) A) atTop (𝓝 ((ν : Measure (ℝ × ℝ)) A)) := by
  have hm : Tendsto (fun n => (μ n : Measure (ℝ × ℝ)) univ) atTop (𝓝 ((ν : Measure (ℝ × ℝ)) univ)) := by
    simp_rw [← FiniteMeasure.ennreal_mass]
    exact ENNReal.tendsto_coe.2 ((FiniteMeasure.continuous_mass.tendsto ν).comp ht)
  by_cases h0 : ν = 0
  · subst h0
    simp only [FiniteMeasure.toMeasure_zero, Measure.coe_zero, Pi.zero_apply] at hm ⊢
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm (fun _ => zero_le) fun n => measure_mono (subset_univ _)
  · have h1 := FiniteMeasure.tendsto_normalize_of_tendsto ht h0
    have e : ∀ (m : FiniteMeasure (ℝ × ℝ)) (S : Set (ℝ × ℝ)), (m : Measure (ℝ × ℝ)) S =
        (m : Measure (ℝ × ℝ)) univ * (m.normalize : Measure (ℝ × ℝ)) S := fun m S => by
      have := m.self_eq_mass_mul_normalize S
      rw [← FiniteMeasure.ennreal_mass, ← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, this, ENNReal.coe_mul,
        ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    have h2 : (ν.normalize : Measure (ℝ × ℝ)) (frontier A) = 0 := by
      have := e ν (frontier A)
      rw [hA] at this
      refine (mul_eq_zero.1 this.symm).resolve_left fun h => h0 ?_
      rw [← FiniteMeasure.ennreal_mass, ENNReal.coe_eq_zero] at h
      exact ν.mass_zero_iff.1 h
    have h3 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h1 h2
    rw [e ν A]
    simp_rw [fun n => e (μ n) A]
    exact ENNReal.Tendsto.mul hm (Or.inr (measure_ne_top _ _)) h3 (Or.inr (measure_ne_top _ _))

theorem weak_sets (h : CriticalFK.S09.U5_18a) {a b : ℝ} (ha : 0 < a) (hab : a < b) {A : Set (ℝ × ℝ)}
    (hA : (scaleLaw (Icc a b)).map (fun s => (s, s)) (frontier A) = 0) :
    Tendsto (fun n => baseMixture a b seen n A) atTop (𝓝 ((scaleLaw (Icc a b)).map (fun s => (s, s)) A)) := by
  obtain ⟨h1, h2, h3⟩ := seen_weakly h ha hab
  rw [← mixture_eq] at hA ⊢
  let μ : ℕ → FiniteMeasure (ℝ × ℝ) := fun n => ⟨baseMixture a b seen n, h1 n⟩
  let ν : FiniteMeasure (ℝ × ℝ) := ⟨perimeterMixture a b fun s => Measure.dirac (s, s), h2⟩
  have ht : Tendsto μ atTop (𝓝 ν) :=
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => h3 f f.continuous f.isBounded_range
  exact finite_portmanteau ht hA

theorem mixture_apply (a b : ℝ) (n : ℕ) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) : baseMixture a b seen n A =
    ∑' p : ℕ × ℕ, if scaleWindow a b n p.1 ∧ ((p.1 : ℝ) / B n, (p.2 : ℝ) / B n) ∈ A then ENNReal.ofReal (basePairWeight n p.1 p.2) else 0 := by
  rw [ENNReal.tsum_prod', baseMixture, Measure.sum_apply _ hA]
  refine tsum_congr fun k => ?_
  rw [Measure.sum_apply _ hA]
  refine tsum_congr fun l => ?_
  dsimp only
  by_cases h1 : scaleWindow a b n k
  · rw [ite_eq_left h1, Measure.smul_apply, seen, Measure.dirac_apply' _ hA, smul_eq_mul]
    by_cases h2 : ((k : ℝ) / B n, (l : ℝ) / B n) ∈ A
    · rw [indicator_of_mem h2, ite_eq_left ⟨h1, h2⟩]; simp
    · rw [indicator_of_notMem h2, ite_eq_right fun h => h2 h.2, mul_zero]
  · rw [ite_eq_right h1, ite_eq_right fun h => h1 h.1]; rfl

theorem scaleLaw_singleton (J : Set ℝ) (x : ℝ) : scaleLaw J {x} = 0 := by
  have h : scaleLaw J ≪ volume := (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict
  exact h (Real.volume_singleton)

theorem scaleLaw_mono {J J' : Set ℝ} (hJ' : MeasurableSet J') (h : J' ⊆ J) : (scaleLaw J).restrict J' = scaleLaw J' := by
  unfold scaleLaw
  rw [restrict_withDensity hJ', Measure.restrict_restrict hJ', inter_eq_left.2 h]

/-- All pairs of the window. -/
theorem window_tendsto (h : CriticalFK.S09.U5_18a) {a b : ℝ} (ha : 0 < a) (hab : a < b) (side : Bool) :
    Tendsto (windowSum side a b) atTop (𝓝 (scaleLaw (Icc a b) univ)) := by
  have h0 := weak_sets h ha hab (A := univ) (by simp)
  rw [Measure.map_apply (by fun_prop) .univ, preimage_univ] at h0
  refine h0.congr fun n => ?_
  have e : windowSum side a b n = windowSum false a b n := by
    cases side
    · rfl
    · exact windowSum_swap a b n
  rw [e, mixture_apply a b n .univ]
  simp only [mem_univ, and_true]
  rfl

/-- The pairs of one cell. -/
theorem cell_tendsto (h : CriticalFK.S09.U5_18a) {a b : ℝ} (ha : 0 < a) (hab : a < b) (side : Bool) {c d η : ℝ} (hc : a ≤ c)
    (hd : d ≤ b) (hη : 0 < η) : Tendsto (cellSum side (Ico c d) η) atTop (𝓝 (scaleLaw (Ico c d) univ)) := by
  set A : Set (ℝ × ℝ) := {q | q.1 ∈ Ico c d ∧ |q.1 - q.2| < η} with hA
  have mA : MeasurableSet A := (measurable_fst measurableSet_Ico).inter
    (measurableSet_lt (by fun_prop : Measurable fun q : ℝ × ℝ => |q.1 - q.2|) measurable_const)
  have hsub : (fun s : ℝ => (s, s)) ⁻¹' frontier A ⊆ {c} ∪ {d} := by
    intro s hs
    by_contra hn
    simp only [singleton_union, mem_insert_iff, mem_singleton_iff, not_or] at hn
    refine absurd hs ?_
    rw [mem_preimage, frontier, Set.mem_sdiff, not_and, not_not]
    intro hcl
    have ho : IsOpen {q : ℝ × ℝ | q.1 ∈ Ioo c d ∧ |q.1 - q.2| < η} :=
      (isOpen_Ioo.preimage continuous_fst).inter (isOpen_lt (by fun_prop : Continuous fun q : ℝ × ℝ => |q.1 - q.2|) continuous_const)
    have hos : {q : ℝ × ℝ | q.1 ∈ Ioo c d ∧ |q.1 - q.2| < η} ⊆ A := fun q hq => ⟨⟨hq.1.1.le, hq.1.2⟩, hq.2⟩
    refine interior_maximal hos ho ⟨?_, by simpa using hη⟩
    have hcs : A ⊆ (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Icc c d := fun q hq => ⟨hq.1.1, hq.1.2.le⟩
    have hc' : s ∈ Icc c d := closure_minimal hcs (isClosed_Icc.preimage continuous_fst) hcl
    exact ⟨lt_of_le_of_ne hc'.1 (Ne.symm hn.1), lt_of_le_of_ne hc'.2 hn.2⟩
  have h0 := weak_sets h ha hab (A := A) (by
    rw [Measure.map_apply (by fun_prop) isClosed_frontier.measurableSet]
    refine measure_mono_null hsub ?_
    rw [measure_union_null_iff]
    exact ⟨scaleLaw_singleton _ _, scaleLaw_singleton _ _⟩)
  have e1 : (scaleLaw (Icc a b)).map (fun s => (s, s)) A = scaleLaw (Ico c d) univ := by
    rw [Measure.map_apply (by fun_prop) mA, ← scaleLaw_mono measurableSet_Ico
      (show Ico c d ⊆ Icc a b from fun x hx => ⟨hc.trans hx.1, hx.2.le.trans hd⟩), Measure.restrict_apply_univ]
    congr 1
    ext s
    simp [hA, hη]
  rw [e1] at h0
  refine h0.congr fun n => ?_
  have e : cellSum side (Ico c d) η n = cellSum false (Ico c d) η n := by
    cases side
    · rfl
    · exact cellSum_swap _ _ n
  rw [e, mixture_apply a b n mA]
  refine tsum_congr fun p => ?_
  have : (scaleWindow a b n p.1 ∧ ((p.1 : ℝ) / B n, (p.2 : ℝ) / B n) ∈ A) ↔ InCell false (Ico c d) η n p := by
    refine ⟨fun h => h.2, fun h => ⟨⟨hc.trans h.1.1, (le_of_lt h.1.2).trans hd⟩, h⟩⟩
  simp only [this]

/-- The word discrepancy of `S48.PairNear`. -/
def WordNear (ε : ℝ) {k l : ℕ} (w : RingWord k l) : Prop :=
  ∀ i : Fin (k + l), |(wordRank w i true : ℝ) / k - (i : ℝ) / (k + l : ℕ)| < ε ∧ |(wordRank w i false : ℝ) / l - (i : ℝ) / (k + l : ℕ)| < ε

theorem wordNear_of {k l : ℕ} (hk : 0 < k) (hl : 0 < l) {ε : ℝ} {w : RingWord k l} (h : w ∉ P161.badWords k l (ε / 2)) (hε : 0 < ε) :
    WordNear ε w := by
  intro i
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hr : (wordRank w i true : ℝ) + wordRank w i false = i.val := by exact_mod_cast P161.rank_add w i
  have h1 : |(wordRank w i true : ℝ) / k - (wordRank w i false : ℝ) / l| ≤ ε / 2 := by
    by_contra hn; exact h ⟨i, not_le.1 hn⟩
  set x : ℝ := (wordRank w i true : ℝ) / k - (wordRank w i false : ℝ) / l with hx
  have e1 : (wordRank w i true : ℝ) / k - (i : ℝ) / (k + l : ℕ) = l / (k + l) * x := by
    rw [← hr, hx]; push_cast; field_simp; ring
  have e2 : (wordRank w i false : ℝ) / l - (i : ℝ) / (k + l : ℕ) = -(k / (k + l) * x) := by
    rw [← hr, hx]; push_cast; field_simp; ring
  have c1 : (l : ℝ) / (k + l) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have c2 : (k : ℝ) / (k + l) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hx0 := abs_nonneg x
  constructor
  · rw [e1, abs_mul, abs_of_nonneg (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right c1 hx0]
  · rw [e2, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right c2 hx0]

/-- The ranks are near for most words, uniformly for comparable large perimeters. -/
theorem word_small {ε : ℝ} (hε : 0 < ε) {e : ℝ} (he : 0 < e) : ∃ N : ℕ, ∀ k l : ℕ, 0 < k → 0 < l → (1 / 2 : ℝ) * k ≤ l → (l : ℝ) ≤ 2 * k →
    N ≤ k + l → ringWordLaw k l {w | ¬ WordNear ε w} ≤ ENNReal.ofReal e := by
  set u := min (ε / 2) 1 with hu
  have hu0 : 0 < u := lt_min (by positivity) one_pos
  have hu1 : u ≤ 1 := min_le_right _ _
  set c : ℝ := u ^ 2 / 100 with hc
  have hc0 : 0 < c := by positivity
  have hlim : Tendsto (fun N : ℕ => ((N : ℝ) + 1) * (N * (2 * Real.exp (-c * N)))) atTop (𝓝 0) := by
    have hr : |Real.exp (-c)| < 1 := by rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; linarith
    have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 hr
    have h2 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 hr
    have h3 := (h1.add h2).const_mul 2
    rw [add_zero, mul_zero] at h3
    refine h3.congr fun N => ?_
    rw [mul_comm (-c), Real.exp_nat_mul]; ring
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually_le_const he)
  refine ⟨N, fun k l hk hl h4 h5 hkl => ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hm : ((k : ℝ) + l) / 5 ≤ k * l / (k + l) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h4) (sub_nonneg.mpr h5)]
  have hsub : {w : RingWord k l | ¬ WordNear ε w} ⊆ P161.badWords k l u := by
    intro w hw
    by_contra hn
    refine hw (wordNear_of hk hl (fun hb => hn ?_) hε)
    obtain ⟨i, hi⟩ := hb
    exact ⟨i, lt_of_le_of_lt (min_le_left _ _) hi⟩
  refine (measure_mono hsub).trans ((P161.badWords_bound hk hl (ε := u) (t := u / 10) (by positivity) (by linarith)).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (hN (k + l) hkl)
  push_cast
  gcongr
  have h6 := mul_le_mul_of_nonneg_left hm (show 0 ≤ u / 10 * u by positivity)
  rw [hc]
  nlinarith

end CriticalFK.P494
