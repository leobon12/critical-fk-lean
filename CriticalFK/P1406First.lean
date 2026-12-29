import CriticalFK.P1406Walk
import CriticalFK.P1430First

/-! The first stage of a reference block: endpoints of the retained sweeps, outer counts and
discrepancies of the retained chunks are of order P, up to small probability. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1406
open I01 P1430

variable {s t : ℕ}

theorem mass_split (P : ℝ) (a : S13.RawReferenceStage StepDecoration s t) :
    S13.rawReferenceMass stepDecorationMass P a =
      (∏ i, S13.positiveCountMass (F05.peelingTime P) (a.1.1 i) * ∏ k, stepW (a.1.2 i k)) *
        ∏ j, S13.positiveCountMass P (a.2.1 j) * S13.chunkMass (a.2.1 j) (a.2.2 j) := rfl

/-- Words of one sweep whose length and endpoint satisfy E. -/
theorem words_event (m : ℕ) (E : Set (ℤ × ℤ)) :
    (∑' w : Fin m → S08.RawMove × StepDecoration,
      if S12.integerEndpoint (fun k => (w k).1) ∈ E then ∏ k, stepW (w k) else 0) =
      S12.endpointLaw m E := by
  rw [← Measure.tsum_indicator_apply_singleton (S12.endpointLaw m) E
    (Set.to_countable _).measurableSet]
  simp_rw [← words_endpoint P1298.raw_law, Set.indicator_apply]
  have : ∀ z : ℤ × ℤ, (if z ∈ E then ∑' w : Fin m → S08.RawMove × StepDecoration,
      (if S12.integerEndpoint (fun k => (w k).1) = z then ∏ k, stepW (w k) else 0) else 0) =
      ∑' w : Fin m → S08.RawMove × StepDecoration,
        if S12.integerEndpoint (fun k => (w k).1) = z then
          (if S12.integerEndpoint (fun k => (w k).1) ∈ E then ∏ k, stepW (w k) else 0) else 0 := by
    intro z
    by_cases hz : z ∈ E
    · rw [ite_eq_left hz]
      refine tsum_congr fun w => ?_
      by_cases h : S12.integerEndpoint (fun k => (w k).1) = z
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (h ▸ hz)]
      · rw [ite_eq_right h, ite_eq_right h]
    · rw [ite_eq_right hz]
      refine (ENNReal.tsum_eq_zero.2 fun w => ?_).symm
      by_cases h : S12.integerEndpoint (fun k => (w k).1) = z
      · rw [ite_eq_left h, ite_eq_right (h ▸ hz)]
      · rw [ite_eq_right h]
  simp_rw [this]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun w => ?_
  rw [tsum_ite_eq']

/-- Mass of the first stages in which the endpoint of sweep i lies in E. -/
theorem sweep_event (P : ℝ) (i : Fin s) (E : Set (ℤ × ℤ)) (κ : ℝ≥0∞)
    (h : ∑' n : ℕ, S13.positiveCountMass (F05.peelingTime P) n * S12.endpointLaw n E ≤
      κ * ∑' n : ℕ, S13.positiveCountMass (F05.peelingTime P) n) :
    ∑' a : S13.RawReferenceStage StepDecoration s t,
        (if rawEndpoint a i ∈ E then S13.rawReferenceMass stepDecorationMass P a else 0) ≤
      κ * ∑' a : S13.RawReferenceStage StepDecoration s t,
          S13.rawReferenceMass stepDecorationMass P a := by
  set T := F05.peelingTime P
  let g (D : Fin s → Set (ℤ × ℤ)) (a : Σ lengths : Fin s → ℕ,
      ∀ i, Fin (lengths i) → S08.RawMove × StepDecoration) (j : Fin s) : ℝ≥0∞ :=
    if S12.integerEndpoint (fun k => (a.2 j k).1) ∈ D j then
      S13.positiveCountMass T (a.1 j) * ∏ k, stepW (a.2 j k) else 0
  have hg : ∀ D, ∑' a, ∏ j, g D a j =
      ∏ j, ∑' n, S13.positiveCountMass T n * S12.endpointLaw n (D j) := by
    intro D
    rw [ENNReal.tsum_sigma', ← P309.tsum_fin_prod s fun j n =>
      S13.positiveCountMass T n * S12.endpointLaw n (D j)]
    refine tsum_congr fun l => ?_
    refine (P562.tsum_fin_dependent_prod fun j (w : Fin (l j) → S08.RawMove × StepDecoration) =>
      if S12.integerEndpoint (fun k => (w k).1) ∈ D j then
        S13.positiveCountMass T (l j) * ∏ k, stepW (w k) else 0).trans ?_
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← words_event, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun w => (mul_ite_zero _ _ _).symm
  let D : Fin s → Set (ℤ × ℤ) := fun j => if j = i then E else univ
  let cw (a : Σ _ : Fin t → ℕ, Fin t → List ℕ) : ℝ≥0∞ :=
    ∏ j, S13.positiveCountMass P (a.1 j) * S13.chunkMass (a.1 j) (a.2 j)
  have e1 : ∀ a : S13.RawReferenceStage StepDecoration s t,
      (if rawEndpoint a i ∈ E then S13.rawReferenceMass stepDecorationMass P a else 0) =
        (∏ j, g D a.1 j) * cw a.2 := by
    intro a
    rw [mass_split]
    split_ifs with hE
    · refine congrArg (· * cw a.2) (Finset.prod_congr rfl fun j _ => ?_)
      by_cases hj : j = i
      · subst hj
        exact (ite_eq_left (by simp only [D, ite_true]; exact hE)).symm
      · exact (ite_eq_left (by simp only [D, hj, ite_false]; exact mem_univ _)).symm
    · rw [Finset.prod_eq_zero (Finset.mem_univ i), zero_mul]
      exact ite_eq_right (by simp only [D, ite_true]; exact hE)
  have e2 : ∀ a : S13.RawReferenceStage StepDecoration s t,
      S13.rawReferenceMass stepDecorationMass P a = (∏ j, g (fun _ => univ) a.1 j) * cw a.2 := by
    intro a
    rw [mass_split]
    exact congrArg (· * cw a.2)
      (Finset.prod_congr rfl fun j _ => (ite_eq_left (mem_univ _)).symm)
  rw [tsum_congr e1, tsum_congr e2, ENNReal.tsum_prod', ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  rw [hg, hg, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  have h1 : ∀ n, S12.endpointLaw n univ = 1 := fun n => by
    have := P1302.endpoint_probability n
    exact measure_univ
  simp only [h1, mul_one]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun _ => ∑' n, S13.positiveCountMass T n) (Finset.mem_univ i),
    ← mul_assoc]
  refine mul_le_mul' (by simpa only [D, ite_true] using h)
    (le_of_eq (Finset.prod_congr rfl fun j hj => ?_))
  simp only [D, Finset.ne_of_mem_erase hj, ite_false, h1, mul_one]

/-- Mass of the first stages in which chunk i has more than x outer points. -/
theorem chunk_event (P x : ℝ) (i : Fin t) (κ : ℝ≥0∞)
    (h : ∑' n : ℕ, (if x < (n : ℝ) then S13.positiveCountMass P n else 0) ≤
      κ * ∑' n : ℕ, S13.positiveCountMass P n) :
    ∑' a : S13.RawReferenceStage StepDecoration s t,
        (if x < (a.2.1 i : ℝ) then S13.rawReferenceMass stepDecorationMass P a else 0) ≤
      κ * ∑' a : S13.RawReferenceStage StepDecoration s t,
          S13.rawReferenceMass stepDecorationMass P a := by
  let fw (a : Σ lengths : Fin s → ℕ,
      ∀ i, Fin (lengths i) → S08.RawMove × StepDecoration) : ℝ≥0∞ :=
    ∏ i, S13.positiveCountMass (F05.peelingTime P) (a.1 i) * ∏ k, stepW (a.2 i k)
  let u (j : Fin t) (n : ℕ) : ℝ≥0∞ :=
    if j = i then (if x < (n : ℝ) then S13.positiveCountMass P n else 0)
      else S13.positiveCountMass P n
  have hg : ∀ u : Fin t → ℕ → ℝ≥0∞, (∑' a : Σ _ : Fin t → ℕ, Fin t → List ℕ,
      ∏ j, u j (a.1 j) * S13.chunkMass (a.1 j) (a.2 j)) = ∏ j, ∑' n, u j n := by
    intro u
    rw [ENNReal.tsum_sigma', ← P309.tsum_fin_prod t u]
    refine tsum_congr fun l => ?_
    rw [P309.tsum_fin_prod t (fun j w => u j (l j) * S13.chunkMass (l j) w)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [ENNReal.tsum_mul_left, P309.D7_14_raw_of.1, mul_one]
  have e1 : ∀ a : S13.RawReferenceStage StepDecoration s t,
      (if x < (a.2.1 i : ℝ) then S13.rawReferenceMass stepDecorationMass P a else 0) =
        fw a.1 * ∏ j, u j (a.2.1 j) * S13.chunkMass (a.2.1 j) (a.2.2 j) := by
    intro a
    rw [mass_split]
    split_ifs with hx
    · refine congrArg (fw a.1 * ·) (Finset.prod_congr rfl fun j _ => ?_)
      by_cases hj : j = i
      · subst hj; simp only [u, hx, ite_true]
      · simp only [u, hj, ite_false]
    · rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [u, hx, ite_true, ite_false,
        zero_mul]), mul_zero]
  have e2 : ∀ a : S13.RawReferenceStage StepDecoration s t,
      S13.rawReferenceMass stepDecorationMass P a = fw a.1 *
        ∏ j, S13.positiveCountMass P (a.2.1 j) * S13.chunkMass (a.2.1 j) (a.2.2 j) := mass_split P
  rw [tsum_congr e1, tsum_congr e2, ENNReal.tsum_prod', ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  rw [hg, hg fun _ => S13.positiveCountMass P, mul_left_comm]
  refine mul_le_mul_right ?_ _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun _ => ∑' n, S13.positiveCountMass P n) (Finset.mem_univ i),
    ← mul_assoc]
  refine mul_le_mul' (by simpa only [u, ite_true] using h)
    (le_of_eq (Finset.prod_congr rfl fun j hj => ?_))
  simp only [u, Finset.ne_of_mem_erase hj, ite_false]

/-- From masses to the normalized first law. -/
theorem first_of_mass (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ) (hP : 1 < P)
    (S : Set (ReferenceRaw (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length))
    (κ : ℝ≥0∞)
    (hS : ∀ a a', a.1 = a'.1 → a.2.1 = a'.2.1 → a ∈ S → a' ∈ S)
    (h : ∑' a, (if a ∈ S then S13.rawReferenceMass stepDecorationMass P a else 0) ≤
      κ * ∑' a : ReferenceRaw (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length,
        S13.rawReferenceMass stepDecorationMass P a) :
    S13.firstLaw (chartReferenceRecipe c b) P S ≤ κ := by
  let mass := S13.rawReferenceMass (sweeps := (compiledLayout c b).sweeps.length)
    (chunks := (compiledLayout c b).chunks.length) stepDecorationMass P
  let M := S13.atomicLaw (P1402.blockMass (compiledLayout c b) P)
  have htop : M univ ≠ ∞ := (P562.block_total_lt_top P1298.raw_law _ P hP).ne
  have hsum : M univ = ∑' a, mass a := (P1402.block_total _ P).trans (P309.atomicLaw_univ _)
  have hbig : M S ≤ κ * M univ := by
    rw [hsum]
    refine le_trans (le_of_eq ?_) h
    refine (P1402.block_sees _ P S hS).trans ?_
    change S13.atomicLaw mass _ = _
    rw [S13.atomicLaw, Measure.sum_apply _ (Set.to_countable _).measurableSet]
    refine tsum_congr fun a => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
    by_cases ha : a ∈ S
    · rw [indicator_of_mem ha, ite_eq_left ha, Pi.one_apply, mul_one]
    · rw [indicator_of_notMem ha, ite_eq_right ha, mul_zero]
  have h0 : M univ ≠ 0 := P1298.block_mass_ne_zero c b P hP
  change S13.normalizeOr _ M _ ≤ _
  rw [S13.normalizeOr, ite_eq_right (not_or.2 ⟨h0, htop⟩), Measure.smul_apply, smul_eq_mul]
  calc _ ≤ (M univ)⁻¹ * (κ * M univ) := mul_le_mul_right hbig _
    _ = κ * ((M univ)⁻¹ * M univ) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel h0 htop, mul_one]

/-- First stages of order P. -/
def tame (c : FiniteChartCode) (b : Fin c.blocks) (B P : ℝ) :
    Set (ReferenceRaw (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length) :=
  {a | (∀ i, rawEndpoint a i ∉ farEnds (B * P)) ∧ (∀ i, (a.2.1 i : ℝ) ≤ B * P) ∧
    ∀ i, |(rawDiscrepancy a i : ℝ)| ≤ P}

theorem first_tame (c : FiniteChartCode) (b : Fin c.blocks) (ε : ℝ) (hε : 0 < ε) :
    ∃ B P₀ : ℝ, 1 ≤ B ∧ ∀ P ≥ P₀, 1 < P →
      S13.firstLaw (chartReferenceRecipe c b) P (tame c b B P)ᶜ ≤ ENNReal.ofReal ε := by
  let s := (compiledLayout c b).sweeps.length
  let t := (compiledLayout c b).chunks.length
  let η : ℝ := ε / (s + 2 * t + 1)
  have hη : 0 < η := by positivity
  obtain ⟨B₁, P₁, hB₁, h1⟩ := green_tail η hη
  let B := max B₁ (4 * Real.exp 5 / η)
  refine ⟨B, max P₁ (192 * Real.exp 5 / η), hB₁.trans (le_max_left _ _), fun P hP hP1 => ?_⟩
  have hP0 : 0 < P := by linarith
  have hB0 : 0 < B := by linarith [le_max_left B₁ (4 * Real.exp 5 / η)]
  set μ := S13.firstLaw (chartReferenceRecipe c b) P
  let E₁ (i : Fin s) : Set (ReferenceRaw s t) := {a | rawEndpoint a i ∈ farEnds (B * P)}
  let E₂ (i : Fin t) : Set (ReferenceRaw s t) := {a | B * P < (a.2.1 i : ℝ)}
  let E₃ (i : Fin t) : Set (ReferenceRaw s t) := {a | 1 ≤ |(rawDiscrepancy a i : ℝ)| / |P|}
  have m1 : ∀ i, μ (E₁ i) ≤ ENNReal.ofReal η := fun i => by
    refine first_of_mass c b P hP1 _ _ (fun a a' h _ ha => by
      have e : rawEndpoint a' i = rawEndpoint a i := by unfold rawEndpoint; rw [h]
      change rawEndpoint a' i ∈ farEnds (B * P); rw [e]; exact ha) (sweep_event P i (farEnds (B * P)) _ ?_)
    refine le_trans (ENNReal.tsum_le_tsum fun n => mul_le_mul_right (measure_mono ?_) _)
      (h1 P ((le_max_left _ _).trans hP) hP1)
    have hle : B₁ * P ≤ B * P := mul_le_mul_of_nonneg_right (le_max_left _ _) hP0.le
    exact fun z hz => hz.imp (hle.trans_lt ·) (hle.trans_lt ·)
  have m2 : ∀ i, μ (E₂ i) ≤ ENNReal.ofReal η := fun i => by
    refine first_of_mass c b P hP1 _ _ (fun a a' _ h ha => by
      change B * P < (a'.2.1 i : ℝ); rw [← h]; exact ha) (chunk_event P (B * P) i _ ?_)
    refine (count_tail P (B * P) hP1 (by positivity)).trans (mul_le_mul_left ?_ _)
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : 4 * Real.exp 5 ≤ B * η := (div_le_iff₀ hη).1 (le_max_right _ _)
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have m3 : ∀ i, μ (E₃ i) ≤ ENNReal.ofReal η := fun i => by
    refine (P1298.first_chebyshev c b P hP1 i 1 one_pos).trans (ENNReal.ofReal_le_ofReal ?_)
    have h2 : 192 * Real.exp 5 ≤ P * η := (div_le_iff₀ hη).1 ((le_max_right _ _).trans hP)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hsub : (tame c b B P)ᶜ ⊆ (⋃ i, E₁ i) ∪ ((⋃ i, E₂ i) ∪ ⋃ i, E₃ i) := by
    intro a ha
    by_contra hn
    simp only [mem_union, mem_iUnion, not_or, not_exists] at hn
    refine ha ⟨hn.1, fun i => not_lt.1 (hn.2.1 i), fun i => ?_⟩
    have h3 : ¬ 1 ≤ |(rawDiscrepancy a i : ℝ)| / |P| := hn.2.2 i
    have := not_le.1 h3
    rw [abs_of_pos hP0, div_lt_one hP0] at this
    exact this.le
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add (measure_iUnion_fintype_le _ _) ((measure_union_le _ _).trans
      (add_le_add (measure_iUnion_fintype_le _ _) (measure_iUnion_fintype_le _ _)))).trans ?_))
  refine (add_le_add (Finset.sum_le_sum fun i _ => m1 i) (add_le_add
    (Finset.sum_le_sum fun i _ => m2 i) (Finset.sum_le_sum fun i _ => m3 i))).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← add_mul, ← add_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [η]
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  have : (0:ℝ) ≤ ε := hε.le
  change ((s : ℝ) + (t + t)) * ε ≤ ε * (s + 2 * t + 1)
  nlinarith

end CriticalFK.P1406
