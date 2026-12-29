import CriticalFK.P105Bessel
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! P105: uniqueness and scale invariance of the squared Bessel law; fair signs under a random change of labels. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace CriticalFK.P105
open CriticalFK.S05
open MoT (POIA.nexp)

/-! ### Uniqueness -/

/-- The path as a function with values in `[0,∞]`. -/
def pos (w : RadialPath) (t : ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal (w t)

theorem meas_pos : Measurable pos := measurable_pi_iff.2 fun t => (meas_eval t).ennreal_ofReal

theorem tests_prod (w : RadialPath) : ∀ L : List (ℝ × ℝ≥0), tests L w = (L.map fun p => et p.1 p.2 w).prod
  | [] => rfl
  | p :: L => by simp only [tests, List.map_cons, List.prod_cons, tests_prod w L, mul_comm]

theorem nexp_term {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : POIA.nexp (k * ENNReal.ofReal x) = ENNReal.ofReal (Real.exp (-(k : ℝ) * x)) := by
  have h : (k : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal (k * x) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast]
  rw [h]
  unfold POIA.nexp
  rw [ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)]
  congr 2
  ring

theorem nexp_tests {w : RadialPath} (hw : ∀ t, 0 ≤ w t) (F : Finset ℝ≥0) (k : ℝ≥0 → ℕ) :
    POIA.nexp (∑ i ∈ F, k i * pos w i) = tests ((F.sort (· ≥ ·)).map fun t => ((k t : ℝ), t)) w := by
  rw [MoT.POIA.nexp_sum, tests_prod, List.map_map, ← Finset.prod_map_toList F]
  have e : ∀ t : ℝ≥0, POIA.nexp (k t * pos w t) = et (k t) t w := fun t => nexp_term (hw t) (k t)
  simp only [Function.comp_def, e]
  refine List.Perm.prod_eq (List.Perm.map _ ?_)
  rw [← Multiset.coe_eq_coe, Finset.coe_toList, Finset.sort_eq]

theorem comap_eval : (inferInstance : MeasurableSpace RadialPath) ≤ MeasurableSpace.comap (fun (w : RadialPath) (t : ℝ≥0) => w t) MeasurableSpace.pi := by
  rw [show (inferInstance : MeasurableSpace RadialPath) = borel _ from BorelSpace.measurable_eq, ContinuousMap.borel_eq_iSup_comap_eval]
  refine iSup_le fun t => ?_
  rintro _ ⟨B, hB, rfl⟩
  exact ⟨(fun f => f t) ⁻¹' B, measurable_pi_apply t hB, rfl⟩

/-- **The Laplace semigroup determines the law.** -/
theorem bessel_unique {δ : ℝ} {P P' : Measure RadialPath} (h : IsSquaredBessel δ P) (h' : IsSquaredBessel δ P') : P = P' := by
  have := h.1
  have := h'.1
  have i1 : IsFiniteMeasure (P.map pos) := Measure.isFiniteMeasure_map _ _
  have i2 : IsFiniteMeasure (P'.map pos) := Measure.isFiniteMeasure_map _ _
  have k1 : P.map pos = P'.map pos := by
    refine MoT.POIA.ext_of_nexp (φ := fun (t : ℝ≥0) (e : ℝ≥0 → ℝ≥0∞) => e t) (fun t => measurable_pi_apply t)
      (fun s hs => ⟨s, hs, rfl⟩) fun F k => ?_
    have hm : Measurable fun e : ℝ≥0 → ℝ≥0∞ => POIA.nexp (∑ i ∈ F, k i * e i) :=
      MoT.POIA.measurable_nexp.comp (Finset.measurable_fun_sum _ fun i _ => (measurable_pi_apply i).const_mul _)
    rw [lintegral_map hm meas_pos, lintegral_map hm meas_pos,
      lintegral_congr_ae (h.2.1.mono fun w hw => nexp_tests hw.2 F k), lintegral_congr_ae (h'.2.1.mono fun w hw => nexp_tests hw.2 F k)]
    refine tests_law h h' _ _ rfl ?_ ?_
    · rw [List.pairwise_map]
      exact Finset.pairwise_sort F (· ≥ ·)
    · intro p hp
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hp
      exact Nat.cast_nonneg _
  have mr : Measurable fun (e : ℝ≥0 → ℝ≥0∞) (t : ℝ≥0) => (e t).toReal := measurable_pi_iff.2 fun t => (measurable_pi_apply t).ennreal_toReal
  have me : Measurable fun (w : RadialPath) (t : ℝ≥0) => w t := measurable_pi_iff.2 meas_eval
  have k2 : ∀ Q : Measure RadialPath, IsSquaredBessel δ Q → Q.map (fun w t => w t) = (Q.map pos).map fun e t => (e t).toReal := fun Q hQ => by
    rw [Measure.map_map mr meas_pos]
    refine Measure.map_congr (hQ.2.1.mono fun w hw => funext fun t => ?_)
    exact (ENNReal.toReal_ofReal (hw.2 t)).symm
  refine Measure.ext fun A hA => ?_
  obtain ⟨B, hB, rfl⟩ := comap_eval A hA
  rw [← Measure.map_apply me hB, ← Measure.map_apply me hB, k2 P h, k2 P' h', k1]

/-! ### Scale invariance -/

/-- Space and time multiplied by `ρ`. -/
def scaleP (ρ : ℝ≥0) (w : RadialPath) : RadialPath := ⟨fun t => ρ * w (t / ρ), by fun_prop⟩

theorem scaleP_apply (ρ : ℝ≥0) (w : RadialPath) (t : ℝ≥0) : scaleP ρ w t = ρ * w (t / ρ) := rfl

theorem meas_scaleP (ρ : ℝ≥0) : Measurable (scaleP ρ) :=
  ContinuousMap.measurable_iff_eval.2 fun t => (meas_eval (t / ρ)).const_mul _

theorem scaleP_law {δ : ℝ} {P : Measure RadialPath} (h : IsSquaredBessel δ P) {ρ : ℝ≥0} (hρ : 0 < ρ) : IsSquaredBessel δ (P.map (scaleP ρ)) := by
  have := h.1
  have hρ' : (0 : ℝ) < ρ := hρ
  have hm := meas_scaleP ρ
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 h.1, ?_, fun s t hst A hA q hq => ?_⟩
  · have e : {w : RadialPath | w 0 = 0 ∧ ∀ t, 0 ≤ w t} = {w | w 0 = 0} ∩ ⋂ t : {t : ℝ≥0 // t ∈ TopologicalSpace.denseSeq ℝ≥0 '' univ}, {w | 0 ≤ w t} := by
      ext w
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
      refine and_congr_right fun _ => ⟨fun h t => h t, fun h t => ?_⟩
      have hd : Dense (TopologicalSpace.denseSeq ℝ≥0 '' univ) := by rw [image_univ]; exact TopologicalSpace.denseRange_denseSeq _
      have hc : IsClosed {t : ℝ≥0 | 0 ≤ w t} := isClosed_le continuous_const w.continuous
      exact (hc.closure_subset_iff.2 fun t ht => h ⟨t, ht⟩) (hd t)
    have : Countable {t : ℝ≥0 // t ∈ TopologicalSpace.denseSeq ℝ≥0 '' univ} := (countable_univ.image _).to_subtype
    refine (ae_map_iff hm.aemeasurable ?_).2 (h.2.1.mono fun w hw => ⟨?_, fun t => ?_⟩)
    · rw [e]
      exact (measurableSet_eq_fun (meas_eval 0) measurable_const).inter
        (MeasurableSet.iInter fun t => measurableSet_le measurable_const (meas_eval t))
    · rw [scaleP_apply, zero_div, hw.1, mul_zero]
    · exact mul_nonneg ρ.2 (hw.2 _)
  · have hA' : MeasurableSet A := past_le s A hA
    have hB : MeasurableSet[radialPast (s / ρ)] (scaleP ρ ⁻¹' A) := by
      obtain ⟨B, hB, rfl⟩ := hA
      refine ⟨(fun f : ℝ≥0 → ℝ => fun u => (ρ : ℝ) * f (u / ρ)) ⁻¹' B, ?_, ?_⟩
      · exact (measurable_pi_iff.2 fun u => (measurable_pi_apply (u / ρ)).const_mul _) hB
      · ext w
        have hmin : ∀ u : ℝ≥0, min (u / ρ) (s / ρ) = min u s / ρ := fun u => by
          rcases le_total u s with h | h
          · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h zero_le)]
          · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h zero_le)]
        simp only [mem_preimage, hmin, scaleP_apply]
    have m1 : Measurable fun w : RadialPath => Real.exp (-q * w t) := ((meas_eval t).const_mul _).exp
    have m2 : Measurable fun w : RadialPath => (1 + 2 * q * ((t : ℝ) - s)) ^ (-δ / 2) * Real.exp (-q * w s / (1 + 2 * q * ((t : ℝ) - s))) :=
      ((((meas_eval s).const_mul _).div_const _).exp).const_mul _
    rw [setIntegral_map hA' m1.aestronglyMeasurable hm.aemeasurable, setIntegral_map hA' m2.aestronglyMeasurable hm.aemeasurable]
    have key := h.2.2 (s / ρ) (t / ρ) (div_le_div_of_nonneg_right hst zero_le) _ hB (q * ρ) (by positivity)
    have e1 : ∀ w : RadialPath, Real.exp (-q * scaleP ρ w t) = Real.exp (-(q * ρ) * w (t / ρ)) := fun w => by
      rw [scaleP_apply]; congr 1; ring
    have e0 : 1 + 2 * (q * ρ) * (((t / ρ : ℝ≥0) : ℝ) - (s / ρ : ℝ≥0)) = 1 + 2 * q * ((t : ℝ) - s) := by
      push_cast; field_simp
    have e2 : ∀ w : RadialPath, -(q * ρ) * w (s / ρ) = -q * scaleP ρ w s := fun w => by rw [scaleP_apply]; ring
    simp_rw [e0, e2] at key
    simp_rw [e1]
    exact key

/-- **Scale invariance of the squared Bessel law.** -/
theorem bessel_scale {δ : ℝ} (h : IsSquaredBessel δ (squaredBessel δ)) {ρ : ℝ≥0} (hρ : 0 < ρ) :
    (squaredBessel δ).map (scaleP ρ) = squaredBessel δ := bessel_unique (scaleP_law h hρ) h

/-! ### Fair signs -/

/-- The signs read through labels `f` on `I`, and fresh signs elsewhere. -/
def relabel (I : Set ℕ) (f : ℕ → ℕ) (p : (ℕ → Bool) × (ℕ → Bool)) (n : ℕ) : Bool :=
  open Classical in if n ∈ I then p.1 (f n) else p.2 n

/-- One fair sign. -/
def coin : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true

instance : IsProbabilityMeasure coin := ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

theorem fair_eq : fairSigns = Measure.infinitePi fun _ : ℕ => coin := rfl

instance : IsProbabilityMeasure fairSigns := by rw [fair_eq]; infer_instance

theorem meas_relabel (I : Set ℕ) (f : ℕ → ℕ) : Measurable (relabel I f) := by
  classical
  refine measurable_pi_iff.2 fun n => ?_
  unfold relabel
  split_ifs
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd

theorem fair_pi (F : Finset ℕ) (A : ℕ → Set Bool) : fairSigns ((F : Set ℕ).pi A) = ∏ n ∈ F, coin (A n) := by
  rw [fair_eq]
  exact Measure.infinitePi_pi (fun _ : ℕ => coin) fun n _ => MeasurableSet.of_discrete

/-- What is asked of the first signs. -/
def ask (a : Finset ℕ) (f : ℕ → ℕ) (t : ℕ → Set Bool) (m : ℕ) : Set Bool := {b | ∀ n ∈ a, f n = m → b ∈ t n}

theorem relabel_pre (I : Set ℕ) (f : ℕ → ℕ) (s a b : Finset ℕ) (ha : ∀ n, n ∈ a ↔ n ∈ s ∧ n ∈ I) (hb : ∀ n, n ∈ b ↔ n ∈ s ∧ n ∉ I)
    (c : Finset ℕ) (hc : ∀ m, m ∈ c ↔ ∃ n ∈ a, f n = m) (t : ℕ → Set Bool) :
    relabel I f ⁻¹' ((s : Set ℕ).pi t) = (c : Set ℕ).pi (ask a f t) ×ˢ (b : Set ℕ).pi t := by
  ext p
  constructor
  · intro h
    refine ⟨fun m _ n hn hm => ?_, fun n hn => ?_⟩
    · obtain ⟨h1, h2⟩ := (ha n).1 hn
      have h3 : relabel I f p n ∈ t n := h n h1
      unfold relabel at h3
      rw [ite_eq_left h2, hm] at h3
      exact h3
    · obtain ⟨h1, h2⟩ := (hb n).1 hn
      have h3 : relabel I f p n ∈ t n := h n h1
      unfold relabel at h3
      rwa [ite_eq_right h2] at h3
  · rintro ⟨h1, h2⟩ n hn
    show relabel I f p n ∈ t n
    unfold relabel
    by_cases hI : n ∈ I
    · rw [ite_eq_left hI]
      have h3 := (ha n).2 ⟨hn, hI⟩
      exact h1 (f n) ((hc _).2 ⟨n, h3, rfl⟩) n h3 rfl
    · rw [ite_eq_right hI]
      exact h2 n ((hb n).2 ⟨hn, hI⟩)

theorem relabel_law {I : Set ℕ} {f : ℕ → ℕ} (hf : InjOn f I) : (fairSigns.prod fairSigns).map (relabel I f) = fairSigns := by
  classical
  have key : ∀ (s : Finset ℕ) (t : ℕ → Set Bool),
      (fairSigns.prod fairSigns).map (relabel I f) ((s : Set ℕ).pi t) = ∏ n ∈ s, coin (t n) := fun s t => by
    have hs : MeasurableSet ((s : Set ℕ).pi t) := MeasurableSet.pi s.countable_toSet fun i _ => MeasurableSet.of_discrete
    have ha : ∀ n, n ∈ s.filter (· ∈ I) ↔ n ∈ s ∧ n ∈ I := fun n => Finset.mem_filter
    have hb : ∀ n, n ∈ s.filter (· ∉ I) ↔ n ∈ s ∧ n ∉ I := fun n => Finset.mem_filter
    have hinj : ∀ x ∈ s.filter (· ∈ I), ∀ y ∈ s.filter (· ∈ I), f x = f y → x = y := fun x hx y hy h =>
      hf ((ha x).1 hx).2 ((ha y).1 hy).2 h
    rw [Measure.map_apply (meas_relabel I f) hs,
      relabel_pre I f s _ _ ha hb ((s.filter (· ∈ I)).image f) (fun m => Finset.mem_image) t, Measure.prod_prod, fair_pi, fair_pi,
      Finset.prod_image hinj, ← Finset.prod_filter_mul_prod_filter_not s (· ∈ I) fun n => coin (t n)]
    congr 1
    refine Finset.prod_congr rfl fun n hn => congrArg coin (Set.ext fun b => ⟨fun h => h n hn rfl, fun h k hk hkn => ?_⟩)
    rwa [hinj k hk n hn hkn]
  conv_rhs => rw [fair_eq]
  exact Measure.eq_infinitePi (fun _ : ℕ => coin) fun s t _ => key s t

end CriticalFK.P105
