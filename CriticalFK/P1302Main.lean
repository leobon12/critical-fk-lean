import CriticalFK.P1302Atoms
import CriticalFK.P1302Numer
import CriticalFK.P1302Soft
import CriticalFK.P562Plan

/-! P1302: at one size the law of raw keys and private tapes of the good charts is dominated by
the reference, except on the keys whose nuisance normalizer is large. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1302
open I01 P562

/-- Reference mass of the blocks times the mass of the nuisance stage in its natural unit. -/
def unitMass (c : FiniteChartCode) (P : ℝ) (k : RawChartKey c) : ℝ≥0∞ :=
  (∏ b, referenceBlockLaw c b P {k.1 b}) *
    (nuisanceMass c P k.1 k.2 / ENNReal.ofReal (nuisanceScale c P))

theorem nuisanceScale_pos (c : FiniteChartCode) {P : ℝ} (hP : 1 < P) : 0 < nuisanceScale c P := by
  have := peelingTime_pos hP
  have : 0 < Real.sqrt P := Real.sqrt_pos.mpr (by linarith)
  have : 0 < P := by linarith
  unfold nuisanceScale
  positivity

theorem envScale_pos (c : FiniteChartCode) {P : ℝ} (hP : 1 < P) : 0 < envScale c P := by
  have := peelingTime_pos hP
  have : 0 < Real.sqrt P := Real.sqrt_pos.mpr (by linarith)
  have : 0 < P := by linarith
  unfold envScale
  positivity

theorem blockScale_pos (c : FiniteChartCode) (b : Fin c.blocks) {P : ℝ} (hP : 1 < P) :
    0 < blockScale c b P := by
  have := peelingTime_pos hP
  have : 0 < P := by linarith
  unfold blockScale
  positivity

/-- The constant which the Gaussian factors cost. -/
def gaussCost (c : FiniteChartCode) (K : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (floorFactor K) ^ (c.key.schema.chunks + c.firsts + c.key.schema.sweeps))⁻¹

theorem gaussCost_ne_top (c : FiniteChartCode) (K : ℝ) : gaussCost c K ≠ ∞ :=
  ENNReal.inv_ne_top.mpr (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (floorFactor_pos K)).ne')

/-- The envelope of a realized key in the tube is at most a constant times the unit mass. -/
theorem envelope_le {c : FiniteChartCode} {x : PalmSample} {P K : ℝ} {m : MosaicMarks}
    (hc : c.Separable) (hx : c.Realized x P m) (hP : 1 < P) (hK : 1 ≤ K)
    (hb : InBounds c K P x m) {a₄ : ℝ≥0∞}
    (h4 : ∀ b, ENNReal.ofReal (blockScale c b P) * blockWords (actualBlockAtom c b x P m) ≤
      a₄ * referenceBlockLaw c b P {actualBlockAtom c b x P m}) :
    envelope c P (rawChartKey c x P m) ≤
      a₄ ^ c.blocks * gaussCost c K * unitMass c P (rawChartKey c x P m) := by
  set k := rawChartKey c x P m with hk
  set s := ENNReal.ofReal (nuisanceScale c P) with hs
  have hs0 : s ≠ 0 := (ENNReal.ofReal_pos.mpr (nuisanceScale_pos c hP)).ne'
  have hst : s ≠ ∞ := ENNReal.ofReal_ne_top
  have h1 : ENNReal.ofReal (envScale c P) * s = ∏ b, ENNReal.ofReal (blockScale c b P) := by
    rw [hs, ← ENNReal.ofReal_mul (envScale_pos c hP).le, scale_split hP (sweeps_split hc hx),
      ENNReal.ofReal_prod_of_nonneg fun b _ => (blockScale_pos c b hP).le]
  have h2 : ∏ b, (ENNReal.ofReal (blockScale c b P) * blockWords (k.1 b)) ≤
      a₄ ^ c.blocks * ∏ b, referenceBlockLaw c b P {k.1 b} := by
    refine (Finset.prod_le_prod fun b _ => h4 b).trans (le_of_eq ?_)
    rw [Finset.prod_mul_distrib]
    simp [hk, rawChartKey]
  have h3 : nuisanceWords k.2 ≤ gaussCost c K * nuisanceMass c P k.1 k.2 := by
    have h := words_le_mass hc hx hP hK hb
    set q := ENNReal.ofReal (floorFactor K) ^ (c.key.schema.chunks + c.firsts + c.key.schema.sweeps)
      with hq
    have hq0 : q ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr (floorFactor_pos K)).ne'
    have hqt : q ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    calc nuisanceWords k.2 = q⁻¹ * (q * nuisanceWords k.2) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hq0 hqt, one_mul]
      _ ≤ _ := by unfold gaussCost; gcongr
  have h5 : envelope c P k * s ≤
      (a₄ ^ c.blocks * gaussCost c K * unitMass c P k) * s := by
    calc _ = (∏ b, (ENNReal.ofReal (blockScale c b P) * blockWords (k.1 b))) *
          nuisanceWords k.2 := by
          rw [Finset.prod_mul_distrib, ← h1, envelope]; ring
      _ ≤ (a₄ ^ c.blocks * ∏ b, referenceBlockLaw c b P {k.1 b}) *
          (gaussCost c K * nuisanceMass c P k.1 k.2) := mul_le_mul' h2 h3
      _ = _ := by
          rw [unitMass, ← hs]
          have : nuisanceMass c P k.1 k.2 = nuisanceMass c P k.1 k.2 / s * s :=
            (ENNReal.div_mul_cancel hs0 hst).symm
          conv_lhs => rw [this]
          ring
  exact (ENNReal.mul_le_mul_iff_left hs0 hst).mp h5

theorem mass_le_total (c : FiniteChartCode) (P : ℝ) (a : BlockAtoms c) (n : NuisanceStage c) :
    nuisanceMass c P a n ≤ nuisanceTotal c P a := by
  have he : S13.atomicLaw (nuisanceMass c P a) {n} = nuisanceMass c P a n :=
    Measure.sum_smul_dirac_singleton
  exact he ▸ measure_mono (subset_univ _)

/-- Where the normalizer is at most r units, the unit mass is at most r times the reference. -/
theorem unitMass_le (hE : S08.E5_1) (c : FiniteChartCode) {P : ℝ} (hP : 1 < P) (k : RawChartKey c)
    {r : ℝ} (hr : 0 ≤ r)
    (h : nuisanceTotal c P k.1 ≤ ENNReal.ofReal (r * nuisanceScale c P)) :
    unitMass c P k ≤ ENNReal.ofReal r * completedReferenceLaw c P {k} := by
  rw [completedReference_atom, unitMass]
  set s := ENNReal.ofReal (nuisanceScale c P)
  have hs0 : s ≠ 0 := (ENNReal.ofReal_pos.mpr (nuisanceScale_pos c hP)).ne'
  have hst : s ≠ ∞ := ENNReal.ofReal_ne_top
  have ht : nuisanceTotal c P k.1 ≠ ∞ := (nuisanceMass_total_lt_top hE c P hP _).ne
  have hm : nuisanceMass c P k.1 k.2 / s ≤ ENNReal.ofReal r * nuisanceLaw c P k.1 {k.2} := by
    by_cases h0 : nuisanceTotal c P k.1 = 0
    · have : nuisanceMass c P k.1 k.2 = 0 := le_antisymm (h0 ▸ mass_le_total c P _ _) zero_le
      simp [this]
    · have he : S13.atomicLaw (nuisanceMass c P k.1) {k.2} = nuisanceMass c P k.1 k.2 :=
        Measure.sum_smul_dirac_singleton
      have hl : nuisanceLaw c P k.1 {k.2} =
          (nuisanceTotal c P k.1)⁻¹ * nuisanceMass c P k.1 k.2 := by
        unfold nuisanceLaw S13.normalizeOr
        have hn : ¬ (S13.atomicLaw (nuisanceMass c P k.1) univ = 0 ∨
          S13.atomicLaw (nuisanceMass c P k.1) univ = ∞) := not_or.mpr ⟨h0, ht⟩
        rw [ite_eq_right hn, Measure.smul_apply, smul_eq_mul, he]
        rfl
      rw [ENNReal.ofReal_mul hr] at h
      rw [hl]
      rw [← mul_assoc, div_eq_mul_inv, mul_comm]
      refine mul_le_mul_left ?_ _
      rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl h0) (.inl ht), mul_comm,
        ← div_eq_mul_inv]
      exact ENNReal.div_le_of_le_mul h
  calc _ ≤ (∏ b, referenceBlockLaw c b P {k.1 b}) *
        (ENNReal.ofReal r * nuisanceLaw c P k.1 {k.2}) := by gcongr
    _ = _ := by ring

/-- Unit mass of the keys whose blocks lie in B. -/
theorem unitMass_sum (c : FiniteChartCode) (P : ℝ) (B : Set (BlockAtoms c)) :
    S13.atomicLaw (unitMass c P) {k | k.1 ∈ B} =
      ∫⁻ a in B, nuisanceTotal c P a / ENNReal.ofReal (nuisanceScale c P)
        ∂(Measure.pi fun b => referenceBlockLaw c b P) := by
  have : ∀ b, IsProbabilityMeasure (referenceBlockLaw c b P) :=
    fun b => I01.D7_14_actual_of S13.reference_probability c b P
  have hB : MeasurableSet B := B.to_countable.measurableSet
  have h1 : ∀ a, nuisanceTotal c P a = ∑' n, nuisanceMass c P a n := fun a => by
    simp [nuisanceTotal, S13.atomicLaw]
  rw [← lintegral_indicator hB, lintegral_countable', S13.atomicLaw,
    Measure.sum_apply _ ({k : RawChartKey c | k.1 ∈ B}.to_countable.measurableSet),
    ENNReal.tsum_prod']
  refine tsum_congr fun a => ?_
  rw [Measure.pi_singleton]
  by_cases ha : a ∈ B
  · rw [indicator_of_mem ha, h1, div_eq_mul_inv, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun n => ?_
    have : (a,n) ∈ {k : RawChartKey c | k.1 ∈ B} := ha
    simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply, indicator_of_mem this,
      Pi.one_apply, mul_one, unitMass, div_eq_mul_inv]
    ring
  · rw [indicator_of_notMem ha, zero_mul, ENNReal.tsum_eq_zero]
    intro n
    have : (a,n) ∉ {k : RawChartKey c | k.1 ∈ B} := ha
    simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply, indicator_of_notMem this,
      mul_zero]

/-- At one size: domination by the reference up to a small mass. -/
theorem good_bound (hE : S08.E5_1) {c : FiniteChartCode} (hc : c.Separable)
    (ht : P1118.TerminalsOnce c) (bound : ℕ) {K P r : ℝ} (hP : 1 < P) (hK : 1 ≤ K) (hr : 0 ≤ r)
    {w a₂ a₃ a₄ ε v : ℝ≥0∞}
    (h2 : ∀ k, ∑' s, ⨆ m : {m // MarksSeparate (mosaicRequests c.key.requests) m},
      ∑' l, pairLaw P (Shadow c K P m.1 k l s) ≤ a₂ * (w * envelope c P k))
    (h3 : ∀ s, mosaicMarkLaw (markCell c bound K P s) ≤ v) (hv : v * w ≤ a₃)
    (h4 : ∀ x m, c.Realized x P m → InBounds c K P x m → ∀ b,
      ENNReal.ofReal (blockScale c b P) * blockWords (actualBlockAtom c b x P m) ≤
        a₄ * referenceBlockLaw c b P {actualBlockAtom c b x P m})
    (h5 : ∫⁻ a in {a | ENNReal.ofReal (r * nuisanceScale c P) < nuisanceTotal c P a},
      nuisanceTotal c P a / ENNReal.ofReal (nuisanceScale c P)
        ∂(Measure.pi fun b => referenceBlockLaw c b P) ≤ ε)
    (V : Set (RawChartKey c × (Fin c.blocks → BlockSeeds))) (hV : MeasurableSet V) :
    ((pairLaw P).prod mosaicMarkLaw) (goodSet c bound K P ∩
      {z | (rawChartKey c z.1 P z.2, allSeeds c z.1 P z.2) ∈ V}) ≤
      a₂ * a₃ * (a₄ ^ c.blocks * gaussCost c K) * ε +
        a₂ * a₃ * (a₄ ^ c.blocks * gaussCost c K) * ENNReal.ofReal r *
          ((completedReferenceLaw c P).prod (allSeedsLaw c)) V := by
  have := blockSeedsLaw_probability
  set D := a₂ * a₃ * (a₄ ^ c.blocks * gaussCost c K)
  set B : Set (BlockAtoms c) :=
    {a | ENNReal.ofReal (r * nuisanceScale c P) < nuisanceTotal c P a}
  set ν := (pairLaw P).prod mosaicMarkLaw
  let hit : Set (RawChartKey c) := {k | ∃ x m, c.Realized x P m ∧ InBounds c K P x m ∧
    rawChartKey c x P m = k}
  let bd : RawChartKey c → ℝ≥0∞ := fun k => if k ∈ hit then a₂ * a₃ * envelope c P k else 0
  have hatom : ∀ k (S : Set (Fin c.blocks → BlockSeeds)), MeasurableSet S →
      ν (goodSet c bound K P ∩ {z | rawChartKey c z.1 P z.2 = k ∧ allSeeds c z.1 P z.2 ∈ S}) ≤
        bd k * allSeedsLaw c S := by
    intro k S hS
    by_cases hk : k ∈ hit
    · simp only [bd, hk, ite_true]
      exact atom_le hc ht bound (by linarith) k (h2 k) h3 hv S hS
    · refine le_of_eq_of_le ?_ zero_le
      convert measure_empty (μ := ν)
      refine eq_empty_of_forall_notMem ?_
      rintro z ⟨⟨-, g1, -, g2⟩, g3, -⟩
      exact hk ⟨z.1, z.2, g1, g2, g3⟩
  have hunit : ∀ k, bd k ≤ D * unitMass c P k := by
    intro k
    by_cases hk : k ∈ hit
    · simp only [bd, hk, ite_true]
      obtain ⟨x, m, g1, g2, rfl⟩ := hk
      calc _ ≤ a₂ * a₃ * (a₄ ^ c.blocks * gaussCost c K * unitMass c P (rawChartKey c x P m)) := by
            gcongr
            exact envelope_le hc g1 hP hK g2 (h4 x m g1 g2)
        _ = _ := by ring
    · simp only [bd, hk, ite_false]
      exact zero_le
  have hgood := through_atoms ν (completedReferenceLaw c P) (allSeedsLaw c)
    (fun z => rawChartKey c z.1 P z.2) (fun z => allSeeds c z.1 P z.2) (goodSet c bound K P) bd
    hatom (D * ENNReal.ofReal r) {k | k.1 ∉ B} (fun k hk => (hunit k).trans
      ((mul_le_mul' (le_refl D) (unitMass_le hE c hP k hr (not_lt.mp hk))).trans
        (le_of_eq (mul_assoc D _ _).symm))) V hV
  have hatomU : ∀ k, S13.atomicLaw (unitMass c P) {k} = unitMass c P k := fun k =>
    Measure.sum_smul_dirac_singleton
  have hbad := through_atoms ν (S13.atomicLaw (unitMass c P)) (allSeedsLaw c)
    (fun z => rawChartKey c z.1 P z.2) (fun z => allSeeds c z.1 P z.2) (goodSet c bound K P) bd
    hatom D {k | k.1 ∈ B} (fun k _ => (hatomU k).symm ▸ hunit k)
    ({k | k.1 ∈ B} ×ˢ univ) (((to_countable _).measurableSet).prod .univ)
  rw [Measure.prod_prod, measure_univ, mul_one, unitMass_sum] at hbad
  calc _ ≤ ν ((goodSet c bound K P ∩ {z | (rawChartKey c z.1 P z.2, allSeeds c z.1 P z.2) ∈
          {k : RawChartKey c | k.1 ∈ B} ×ˢ (univ : Set (Fin c.blocks → BlockSeeds)) ∧
            rawChartKey c z.1 P z.2 ∈ {k : RawChartKey c | k.1 ∈ B}}) ∪
        (goodSet c bound K P ∩ {z | (rawChartKey c z.1 P z.2, allSeeds c z.1 P z.2) ∈ V ∧
          rawChartKey c z.1 P z.2 ∈ {k : RawChartKey c | k.1 ∉ B}})) := by
        refine measure_mono ?_
        rintro z ⟨g, hz⟩
        by_cases hk : (rawChartKey c z.1 P z.2).1 ∈ B
        · exact .inl ⟨g, ⟨hk, mem_univ _⟩, hk⟩
        · exact .inr ⟨g, hz, hk⟩
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := add_le_add (hbad.trans (by gcongr)) hgood

end CriticalFK.P1302
