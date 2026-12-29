import CriticalFK.P578Reduce
import CriticalFK.P578Windows
import CriticalFK.P578Atom

/-! The common part of the three recipes: the four main offsets, and the comparison
from a lower bound for the preparation to the inequality of L10.15. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P578
open CriticalFK.I01

/-- Large times have large perimeter units. -/
theorem unit_large (K : ℝ) : ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ r ≥ r₀, K ≤ unitPerimeter r := by
  have h : Tendsto unitPerimeter atTop atTop := by
    unfold unitPerimeter
    exact (tendsto_id.const_mul_atTop (by positivity)).atTop_mul_atTop₀ Real.tendsto_log_atTop
  obtain ⟨a,ha⟩ := eventually_atTop.1 (h.eventually_ge_atTop K)
  exact ⟨max a 1, le_max_right _ _, fun r hr => ha r ((le_max_left _ _).trans hr)⟩

/-- The two central gaps have the full lattice order, uniformly in the record. -/
theorem gaps_mass (hO : OffsetMass) {e : PassageCase} {d : ℕ} (he : e.Valid d) :
    ∃ (c : ℝ≥0∞) (r₀ : ℝ), 0 < c ∧ ∀ r ≥ r₀, let P := unitPerimeter r
      0 < P → ∀ R, RegularRecord e r P R →
        c * ENNReal.ofReal (1/P^2) ^ 2 ≤
          massOf (fun G => G.length = innerCut e r ∧ (∀ a, wsum G a = -R.mainOffsets 0 a) ∧
            Stays G ((e.regime.v : ℝ) / 20 * P)) *
          massOf (fun G => G.length = innerCut e r ∧ (∀ a, wsum G a = R.mainOffsets 1 a) ∧
            Stays G ((e.regime.v : ℝ) / 20 * P)) := by
  obtain ⟨⟨h1,h2,h3,h4,hv,-⟩,-⟩ := he
  have hv' : (0 : ℝ) < e.regime.v := by exact_mod_cast hv
  have h1' : (0 : ℝ) < e.regime.eta := by exact_mod_cast h1
  obtain ⟨c,r₀,hc,h⟩ := hO e.regime.eta (e.regime.v/1000) (e.regime.v/20) h1' (by positivity)
    (by linarith)
  refine ⟨ENNReal.ofReal c ^ 2, max r₀ 0, ENNReal.pow_pos (ENNReal.ofReal_pos.2 hc) 2, ?_⟩
  intro r hr P hP R hR
  have hr0 : r₀ ≤ r := (le_max_left _ _).trans hr
  have hr1 : 0 ≤ r := (le_max_right _ _).trans hr
  have hn : |((innerCut e r : ℕ) : ℝ) - e.regime.eta * r| ≤ 1 := by
    have a1 := Nat.floor_le (show 0 ≤ (e.regime.eta : ℝ) * r by positivity)
    have a2 := Nat.lt_floor_add_one ((e.regime.eta : ℝ) * r)
    unfold innerCut
    rw [abs_le]; constructor <;> linarith
  have hoff := hR.2.2.2.2.2.2.1
  have a0 := h r hr0 (innerCut e r) hn (fun a => -R.mainOffsets 0 a) (fun a => by
    push_cast; rw [abs_neg]; exact (hoff 0 a).le)
  have a1 := h r hr0 (innerCut e r) hn (fun a => R.mainOffsets 1 a) (fun a => (hoff 1 a).le)
  have e1 : ENNReal.ofReal c ^ 2 * ENNReal.ofReal (1/P^2) ^ 2 =
      ENNReal.ofReal (c/P^2) * ENNReal.ofReal (c/P^2) := by
    rw [div_eq_mul_one_div c, ENNReal.ofReal_mul hc.le]; ring
  rw [e1]
  exact mul_le_mul' (a0.trans (le_of_eq (tsum_congr fun w => by congr)))
    (a1.trans (le_of_eq (tsum_congr fun w => by congr)))

theorem measure_le_atoms {A : Type*} [MeasurableSpace A] [Countable A]
    [DiscreteMeasurableSpace A] {μ ν : Measure A} (h : ∀ x, μ {x} ≤ ν {x}) : μ ≤ ν := by
  refine Measure.le_iff.2 fun s _ => ?_
  rw [← Measure.tsum_indicator_apply_singleton μ s MeasurableSet.of_discrete,
    ← Measure.tsum_indicator_apply_singleton ν s MeasurableSet.of_discrete]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ s <;> simp [hx, h x]

theorem bind_probability {A B : Type*} [MeasurableSpace A] [Countable A]
    [DiscreteMeasurableSpace A] [MeasurableSpace B] {μ : Measure A} [IsProbabilityMeasure μ]
    {K : A → Measure B} (h : ∀ a, IsProbabilityMeasure (K a)) :
    IsProbabilityMeasure (μ.bind K) := by
  constructor
  rw [Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]
  simp

theorem design_nonempty {e : PassageCase} {d : ℕ} (he : e.Valid d) {P : ℝ} (hP : 1 ≤ P) :
    (Finset.Icc ⌈((design e).lower : ℝ)*P⌉₊ ⌊((design e).upper : ℝ)*P⌋₊).Nonempty := by
  have hj := jump_pos he
  rw [Finset.nonempty_Icc, Nat.ceil_le]
  have h := Nat.lt_floor_add_one (((design e).upper : ℝ)*P)
  have e1 : ((design e).lower : ℝ) = 100 * jump e := by simp [design]
  have e2 : ((design e).upper : ℝ) = 101 * jump e := by simp [design]
  rw [e2] at h
  rw [e1, e2]
  nlinarith

theorem law_probability {e : PassageCase} {d : ℕ} (he : e.Valid d) {r P : ℝ} (hP : 1 ≤ P) :
    IsProbabilityMeasure (targetedLaw e (design e) r P) := by
  have h1 := uniform_probability (design_nonempty he hP)
  have h2 : IsProbabilityMeasure (targetedMain (design e) r P) :=
    bind_probability fun p => bind_probability fun D => by
      constructor
      rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, preimage_univ,
        measure_univ]
  exact bind_probability fun y => inner_probability e r y

/-- From one recipe to the inequality on all regular records. `prep R` is the total mass
of the preparation and the tail, weighted with the success of the offspring disk. -/
theorem recipe (hL : PrefixLaw) (hO : OffsetMass) {e : PassageCase} {d : ℕ} (he : e.Valid d)
    (hrec : ∃ (c : ℝ≥0∞) (r₀ : ℝ), 0 < c ∧ ∀ r ≥ r₀, let P := unitPerimeter r
      ∀ R, RegularRecord e r P R → PlainRecord R →
        ∃ Ψ : List Move → List Move → ℝ≥0∞,
          (∀ A Gm Gp Z, Windows e r P R A Gm Gp Z → Ψ A Z ≠ 0 →
            Wide e P (mainWord R A Gm Gp Z) ∧ ∀ y, MainSeen e r P y (mainWord R A Gm Gp Z) →
              Ψ A Z ≤ targetedInner e r y {y | Shows e r P R y}) ∧
          c * (helperPart R * seamPart R * ENNReal.ofReal (1/P^2) ^
              (if e.hasHelper = true then 1 else 0)) ≤
            ∑' A : List Move, ∑' Z : List Move,
              (if A.length = leadLength e r then wordMass A else 0) *
                (if Z.length = tailLength r then wordMass Z else 0) * Ψ A Z) :
    ∃ δ : TargetedDesign, δ.Valid ∧ ∃ (κ : ℝ≥0∞) (r₀ : ℝ), 0 < κ ∧ κ < ∞ ∧ ∀ r ≥ r₀,
      IsProbabilityMeasure (targetedLaw e δ r (unitPerimeter r)) ∧
      κ • (referenceRecord e r (unitPerimeter r)).restrict
          {R | RegularRecord e r (unitPerimeter r) R} ≤
        targetedRecords e δ r (unitPerimeter r) := by
  have hb : (0 : ℝ) < e.bound := by exact_mod_cast he.2.1
  obtain ⟨c₁,hc₁,-,hmain⟩ := main_lower hL
  obtain ⟨c₂,r₂,hc₂,hgap⟩ := gaps_mass hO he
  obtain ⟨c₃,r₃,hc₃,hrec⟩ := hrec
  obtain ⟨r₁,-,hr₁⟩ := unit_large 1
  set B := ENNReal.ofReal (1/e.bound)
  have hB0 : B ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  set k := if e.hasHelper = true then 6 else 4
  have hBk : B ^ k ≠ 0 := pow_ne_zero _ hB0
  have hBk' : B ^ k ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  refine ⟨design e, ?_, min 1 (c₁*c₂*c₃/B^k), max r₁ (max r₂ r₃), ?_, ?_, ?_⟩
  · have hj : (20 : ℚ) ≤ jump e := by exact_mod_cast jump_pos he
    have ho : 0 < e.regime.outerBefore := he.1.1.trans (he.1.2.1.trans_le (min_le_left _ _))
    refine ⟨?_, ?_, ?_⟩ <;> simp only [design] <;> linarith
  · exact lt_min one_pos (ENNReal.div_pos (mul_ne_zero (mul_ne_zero hc₁.ne' hc₂.ne') hc₃.ne') hBk')
  · exact (min_le_left _ _).trans_lt ENNReal.one_lt_top
  intro r hr
  set P := unitPerimeter r with hPdef
  have hP : 1 ≤ P := hr₁ r ((le_max_left _ _).trans hr)
  have hP0 : 0 < P := by linarith
  have hr2 : r₂ ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have hr3 : r₃ ≤ r := (le_max_right _ _).trans ((le_max_right _ _).trans hr)
  refine ⟨law_probability he hP, measure_le_atoms fun R => ?_⟩
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.of_discrete]
  by_cases hR : RegularRecord e r P R
  swap
  · rw [show ({R} : Set PassageRecord) ∩ {R | RegularRecord e r P R} = ∅ by
      ext x; simp only [mem_inter_iff, mem_singleton_iff, mem_ofPred_eq, mem_empty_iff_false,
        iff_false]; rintro ⟨rfl,h⟩; exact hR h]
    simp
  refine (mul_le_mul_right ((measure_mono inter_subset_left).trans (reference_le he hP0 hR)) _).trans ?_
  by_cases hpl : PlainRecord R
  swap
  · rw [ite_eq_right hpl]; simp
  rw [ite_eq_left hpl]
  obtain ⟨Ψ,hΨ,hprep⟩ := hrec r hr3 R hR hpl
  set Φ : List Move → ℝ≥0∞ := fun W => ⨆ (A : List Move) (Gm : List Move) (Gp : List Move)
    (Z : List Move) (_ : W = mainWord R A Gm Gp Z ∧ Windows e r P R A Gm Gp Z), Ψ A Z with hΦd
  have hg := hgap r hr2 hP0 R hR
  set q := ENNReal.ofReal (1/P^2)
  have hsq : ENNReal.ofReal (1/(e.bound*P)) ^ 2 = B ^ 2 * q := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  have hpow : ENNReal.ofReal (1/(e.bound*P)) ^ k =
      B ^ k * (q ^ 2 * q ^ (if e.hasHelper = true then 1 else 0)) := by
    simp only [k]
    split_ifs
    · rw [show 6 = 2*3 by norm_num, pow_mul, hsq, pow_mul]; ring
    · rw [show 4 = 2*2 by norm_num, pow_mul, hsq, pow_mul]; ring
  have hsum := words_lower (e := e) (r := r) (P := P) (R := R) rfl Φ Ψ
    (fun A Gm Gp Z hw h0 => ⟨le_iSup_of_le A (le_iSup_of_le Gm (le_iSup_of_le Gp
      (le_iSup_of_le Z (le_iSup_of_le ⟨rfl,hw⟩ le_rfl)))), (hΨ A Gm Gp Z hw h0).1⟩)
  have hint := hmain e d he r P hP (leadLength e r + ((blockWord R.before).length +
    (innerCut e r + (innerCut e r + ((blockWord R.after).length + tailLength r)))))
    (fun y => targetedInner e r y {y | Shows e r P R y}) Φ (fun W y _ _ h2 => by
      refine iSup_le fun A => iSup_le fun Gm => iSup_le fun Gp => iSup_le fun Z => iSup_le ?_
      rintro ⟨rfl,hw⟩
      by_cases h0 : Ψ A Z = 0
      · rw [h0]; exact zero_le
      · exact (hΨ A Gm Gp Z hw h0).2 y h2)
  rw [records_eq]
  set bb := wordMass (blockWord R.before) * wordMass (blockWord R.after)
  set hh := helperPart R
  set ss := seamPart R
  set u := q ^ (if e.hasHelper = true then 1 else 0)
  calc min 1 (c₁*c₂*c₃/B^k) * (bb * hh * ENNReal.ofReal (1/(e.bound*P)) ^ k * ss)
      ≤ (c₁*c₂*c₃/B^k) * (bb * hh * (B ^ k * (q ^ 2 * u)) * ss) := by
        rw [hpow]; gcongr; exact min_le_right _ _
    _ = (c₁*c₂*c₃/B^k * B^k) * (bb * hh * (q ^ 2 * u) * ss) := by ring
    _ = c₁ * (bb * (c₂ * q ^ 2) * (c₃ * (hh * ss * u))) := by
        rw [ENNReal.div_mul_cancel hBk hBk']; ring
    _ ≤ _ := by
        refine (mul_le_mul_right (mul_le_mul' (mul_le_mul_right hg _) hprep) _).trans ?_
        exact ((mul_le_mul_right hsum _).trans hint)

end CriticalFK.P578
