import CriticalFK.P574Typical
import CriticalFK.P574Marginal
import CriticalFK.P397Laws

/-! The facts on the biased lift which are used hold without hypotheses: a deterministic
grid interval has at most `3 e^{(b-1)N}` candidates. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical
namespace CriticalFK.P574
open I01 S08

lemma card_multiples (S : Finset ℕ) {g : ℕ} (hg : 0 < g) {lo W : ℝ} (hW : 0 ≤ W)
    (h : ∀ t ∈ S, t % g = 0 ∧ lo ≤ t ∧ (t : ℝ) < lo + W) : (S.card : ℝ) ≤ W / g + 1 := by
  have hg' : (0:ℝ) < g := by exact_mod_cast hg
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, Nat.cast_zero]; positivity
  set a := S.min' hne with ha
  have haS := S.min'_mem hne
  have hsub : S ⊆ (Finset.Icc (a/g) (a/g + ⌊W/g⌋₊)).image (fun q => g*q) := by
    intro t ht
    have h1 : g * (t/g) = t := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (h t ht).1)
    have h2 : g * (a/g) = a := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (h a haS).1)
    have hat : a ≤ t := S.min'_le t ht
    have hle : a/g ≤ t/g := Nat.div_le_div_right hat
    refine Finset.mem_image.mpr ⟨t/g, Finset.mem_Icc.mpr ⟨hle,?_⟩, h1⟩
    have h3 : t/g - a/g ≤ ⌊W/g⌋₊ := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ hg', Nat.cast_sub hle]
      have h1' : (g:ℝ) * ((t/g : ℕ) : ℝ) = t := by exact_mod_cast h1
      have h2' : (g:ℝ) * ((a/g : ℕ) : ℝ) = a := by exact_mod_cast h2
      have := (h t ht).2.2; have := (h a haS).2.1
      nlinarith
    omega
  have h4 := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Nat.card_Icc] at h4
  have h5 : S.card ≤ ⌊W/g⌋₊ + 1 := by omega
  have h6 : ((⌊W/g⌋₊ : ℕ) : ℝ) ≤ W/g := Nat.floor_le (by positivity)
  have h7 : (S.card : ℝ) ≤ ⌊W/g⌋₊ + 1 := by exact_mod_cast h5
  linarith

lemma candidates_card (c : S20.ScaleParameters) (s : S20.LargeParameters) (interval : ℕ)
    (hb : 1 ≤ c.exponents.b) (hT : 0 < s.T) :
    ((mainCandidates c s interval).card : ℝ) ≤ 3 * Real.exp ((c.exponents.b - 1) * s.N) := by
  set g := S19.gridSpacing s.T c.exponents.b s.N with hg
  have hg1 : 0 < g := lt_of_lt_of_le one_pos (le_max_left _ _)
  set x := s.T * Real.exp (-(c.exponents.b * s.N)) with hx
  have hx0 : 0 < x := mul_pos hT (Real.exp_pos _)
  have hgx : x / 2 ≤ g := by
    have h1 : (1:ℝ) ≤ g := by exact_mod_cast hg1
    have h2 : ((⌊x⌋₊ : ℕ) : ℝ) ≤ g := by exact_mod_cast le_max_right 1 ⌊x⌋₊
    have h3 := Nat.lt_floor_add_one x
    linarith
  have hW0 : 0 ≤ S19.timeWidth s.T s.N := mul_nonneg hT.le (Real.exp_pos _).le
  unfold mainCandidates
  refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
  refine (card_multiples _ hg1 (lo := interval * S19.timeWidth s.T s.N) hW0 ?_).trans ?_
  · intro t ht
    obtain ⟨-,h1,-,-,h2,h3⟩ := Finset.mem_filter.mp ht
    exact ⟨h1,h2,by linarith⟩
  · have h1 : S19.timeWidth s.T s.N / g ≤ S19.timeWidth s.T s.N / (x/2) :=
      div_le_div_of_nonneg_left hW0 (by positivity) hgx
    have h2 : S19.timeWidth s.T s.N / (x/2) = 2 * Real.exp ((c.exponents.b - 1) * s.N) := by
      rw [div_eq_iff (by positivity), hx]
      unfold S19.timeWidth
      have : Real.exp (-(s.N:ℝ)) = Real.exp ((c.exponents.b - 1) * s.N) *
          Real.exp (-(c.exponents.b * s.N)) := by rw [← Real.exp_add]; congr 1; ring
      rw [this]; ring
    have h3 : 1 ≤ Real.exp ((c.exponents.b - 1) * s.N) :=
      Real.one_le_exp (mul_nonneg (by linarith) (Nat.cast_nonneg _))
    linarith

lemma measurable_finite (p : ℕ) : Measurable
    (fun z : (S03.Disk p × (ℕ → Bool)) × (Fin (F14.segmentBudget p) → RawMove) =>
      (⟨p, (z.1.1, List.ofFn (fun i : Fin (S03.diskLoops z.1.1) => z.1.2 i)),
        List.ofFn z.2⟩ : FiniteBalancedSample)) := by
  refine (measurable_from_prod_countable_left fun w => ?_)
  refine measurable_from_prod_countable_right fun D => ?_
  exact (measurable_of_countable (fun b : Fin (S03.diskLoops D) → Bool =>
    (⟨p,(D,List.ofFn b),List.ofFn w⟩ : FiniteBalancedSample))).comp
      (Measurable.of_eval fun i => measurable_pi_apply i.val)

instance direction_probability : IsProbabilityMeasure directionLaw := by
  change IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => I01.coinLaw)
  infer_instance

instance finite_probability (p : ℕ) : IsProbabilityMeasure (finiteBalancedLaw p) := by
  have := P397.disk_probability p
  have : IsProbabilityMeasure (diskLaw p) := by unfold diskLaw; infer_instance
  unfold finiteBalancedLaw
  exact (Measure.isProbabilityMeasure_map_iff (measurable_finite p).aemeasurable).2 inferInstance

theorem liftFacts (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval : ℕ → ℕ) (hs : S20.AdmissibleSequence c s)
    (hf : PersistentFailure c buffers s interval) : LiftFacts c buffers s interval := by
  have hv := P398.valid_facts hs.1
  refine ⟨3, by norm_num, ?_⟩
  filter_upwards [P398.units hs 0] with n hn
  have hT : 0 < (s n).T := (hn 0 le_rfl (by
    have : 0 ≤ c.exponents.b * (s n).N := mul_nonneg (by linarith [hv.2.1]) (Nat.cast_nonneg _)
    linarith)).1
  refine ⟨inferInstance, fun x => mainBad_candidates _ _ _ _ _,
    candidates_card c (s n) (interval n) hv.2.1.le hT, ?_⟩
  refine (hf n).trans (le_of_eq ?_)
  rw [← helper_marginal c.moment (s n).p, Measure.map_apply (measurable_of_countable _) .of_discrete]
  rfl

end CriticalFK.P574
