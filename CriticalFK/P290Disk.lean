import CriticalFK.P290Fun
import CriticalFK.P290Weld
import CriticalFK.P290Inten

/-! P290, 12: good beads in the chains with a prescribed length; positive windows. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P290
open CriticalFK.S41
open MoT.S13V (sumOf)

/-- **Good sets of full measure** inside any invariant property. -/
theorem exists_NSet (h1 : Q3_lengths) {γ : ℝ} (hγ : Near γ) {p : HField → Prop} (hp : ∀ a : ℝ, 0 < a → ∀ h, p (dil γ a h) ↔ p h)
    (hp' : ∀ᵐ h ∂Bd γ, p h) : ∃ M : NSet γ, (∀ h ∈ M.N, p h) ∧ ∀ᵐ h ∂Bd γ, h ∈ M.N := by
  obtain ⟨N, a, b, c, d⟩ := exists_reg h1 (W := beadWeight) (Or.inr rfl) hγ hp hp'
  exact ⟨⟨N, a, d, fun h hh => (b h hh).1, hγ.2⟩, fun h hh => (b h hh).2, c⟩

variable {γ : ℝ} {M : NSet γ}

theorem measurableSet_allIn (M : NSet γ) : MeasurableSet {r | AllIn M r} := P285.measurableSet_beads M.meas

theorem ae_upTo (hL : Q3_lengths) (hγ : Near γ) (hM : ∀ᵐ h ∂Bd γ, h ∈ M.N) : ∀ᵐ r ∂chainUpTo γ (chainWeight γ), AllIn M r := by
  have hu : Measurable fun p : ℝ × RawChain HField => upTo p.1 p.2 := P287.measurable_upTo
  unfold chainUpTo
  refine (ae_map_iff hu.aemeasurable (measurableSet_allIn M)).2 ?_
  refine (Measure.quasiMeasurePreserving_snd.ae (P285.ae_beads hL hγ hM)).mono fun q hq n p hp => ?_
  unfold upTo at hp
  split_ifs at hp with h
  exact hq n p hp

theorem ae_by (hL : Q3_lengths) (hC : Q3_chain) (hγ : Near γ) (hM : ∀ᵐ h ∂Bd γ, h ∈ M.N) (s : Side) :
    ∀ᵐ T ∂volume.restrict (Ioi (0 : ℝ)), ∀ᵐ r ∂chainBy γ (chainWeight γ) s T, AllIn M r := by
  let F : Chain (Bead γ) → ℝ≥0∞ := {C | sumOf (badB M) C = 0}ᶜ.indicator 1
  have mS : MeasurableSet {C : Chain (Bead γ) | sumOf (badB M) C = 0} := S13V.meas_sumOf (measurable_badB M) (measurableSet_singleton 0)
  have mF : Measurable F := measurable_one.indicator mS.compl
  have e : ∀ r, F (plainBeads γ r) = {r | AllIn M r}ᶜ.indicator 1 r := fun r => by
    by_cases h : AllIn M r
    · have h1 : plainBeads γ r ∉ {C : Chain (Bead γ) | sumOf (badB M) C = 0}ᶜ := fun k => k ((allIn_iff r).1 h)
      have h2 : r ∉ {r | AllIn M r}ᶜ := fun k => k h
      rw [indicator_of_notMem h2]; exact indicator_of_notMem h1 _
    · have h1 : plainBeads γ r ∈ {C : Chain (Bead γ) | sumOf (badB M) C = 0}ᶜ := fun k => h ((allIn_iff r).2 k)
      have h2 : r ∈ {r | AllIn M r}ᶜ := h
      rw [indicator_of_mem h2]; exact indicator_of_mem h1 _
  have h1 := (hC γ hγ).2.2.2.1 s F mF
  have h0 : ∫⁻ r, F (plainBeads γ r) ∂chainUpTo γ (chainWeight γ) = 0 := by
    simp only [e]
    rw [lintegral_indicator_one (measurableSet_allIn M).compl]; exact ae_upTo hL hγ hM
  rw [h0] at h1
  have h2 := (lintegral_eq_zero_iff (measurable_by hγ s (mF.comp (measurable_plainBeads γ)))).1 h1.symm
  filter_upwards [h2] with T hT
  have hT : ∫⁻ r, F (plainBeads γ r) ∂chainBy γ (chainWeight γ) s T = 0 := hT
  simp only [e] at hT
  rw [lintegral_indicator_one (measurableSet_allIn M).compl] at hT
  exact hT

/-- The integral over the chain with all lengths of a function of the surfaces, with the trunk length. -/
theorem lint_upTo (hL : Q3_lengths) (hC : Q3_chain) (hγ : Near γ) (hM : ∀ᵐ h ∂Bd γ, h ∈ M.N) (s : Side) {F : ℝ≥0∞ × Chain (Bead γ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ r, F (chainLen γ s r, plainBeads γ r) ∂chainUpTo γ (chainWeight γ) =
      ∫⁻ T in Ioi 0, ∫⁻ r, F (ENNReal.ofReal T, plainBeads γ r) ∂chainBy γ (chainWeight γ) s T := by
  have mG : Measurable fun C : Chain (Bead γ) => F (sumOf (lenB M s) C, C) := hF.comp ((S13V.meas_sumOf (measurable_lenB M s)).prodMk measurable_id)
  have h1 := (hC γ hγ).2.2.2.1 s _ mG
  have e1 : ∫⁻ r, F (chainLen γ s r, plainBeads γ r) ∂chainUpTo γ (chainWeight γ) = ∫⁻ r, F (sumOf (lenB M s) (plainBeads γ r), plainBeads γ r) ∂chainUpTo γ (chainWeight γ) :=
    lintegral_congr_ae ((ae_upTo hL hγ hM).mono fun r hr => by simp only [sum_len hr])
  rw [e1, h1]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_by hL hC hγ hM s, ae_restrict_mem measurableSet_Ioi] with T hT h0
  refine lintegral_congr_ae ?_
  filter_upwards [hT, ((hC γ hγ).2.2.1 s T h0).2.2] with r a b
  simp only [sum_len a, b.2]

theorem opp_opp (s : Side) : s.opp.opp = s := by cases s <;> rfl

/-- For almost every trunk length a window of the other bank has positive mass. -/
theorem win_pos (hL : Q3_lengths) (hC : Q3_chain) (hγ : Near γ) (s : Side) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᵐ T ∂volume.restrict (Ioi (0 : ℝ)), 0 < chainBy γ (chainWeight γ) s T {r | (chainLen γ s.opp r).toReal ∈ Ioo a b} := by
  obtain ⟨M, -, hM⟩ := exists_NSet hL hγ (p := fun _ => True) (fun _ _ _ => Iff.rfl) (ae_of_all _ fun _ => trivial)
  have mS : MeasurableSet {r : RawChain HField | (chainLen γ s.opp r).toReal ∈ Ioo a b} := (P287.measurable_tot (P287.measurable_len γ s.opp)).ennreal_toReal measurableSet_Ioo
  have mg : Measurable fun T : ℝ => chainBy γ (chainWeight γ) s T {r | (chainLen γ s.opp r).toReal ∈ Ioo a b} := by
    have := measurable_by hγ s (measurable_one.indicator mS)
    simpa only [lintegral_indicator_one mS] using this
  set A : Set ℝ := {T | chainBy γ (chainWeight γ) s T {r | (chainLen γ s.opp r).toReal ∈ Ioo a b} = 0} with hA
  have mA : MeasurableSet A := mg (measurableSet_singleton 0)
  let F : ℝ≥0∞ × Chain (Bead γ) → ℝ≥0∞ := fun q => {x : ℝ≥0∞ | x.toReal ∈ A}.indicator 1 q.1 * {x : ℝ≥0∞ | x.toReal ∈ Ioo a b}.indicator 1 (sumOf (lenB M s.opp) q.2)
  have mF : Measurable F := ((measurable_one.indicator (ENNReal.measurable_toReal mA)).comp measurable_fst).mul
    ((measurable_one.indicator (ENNReal.measurable_toReal measurableSet_Ioo)).comp ((S13V.meas_sumOf (measurable_lenB M s.opp)).comp measurable_snd))
  have h1 := lint_upTo hL hC hγ hM s mF
  have h2 : ∫⁻ T in Ioi (0 : ℝ), ∫⁻ r, F (ENNReal.ofReal T, plainBeads γ r) ∂chainBy γ (chainWeight γ) s T = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_by hL hC hγ hM s, ae_restrict_mem measurableSet_Ioi] with T hT h0
    have h0 : (0 : ℝ) < T := h0
    by_cases hTA : T ∈ A
    · have : ∫⁻ r, F (ENNReal.ofReal T, plainBeads γ r) ∂chainBy γ (chainWeight γ) s T ≤ ∫⁻ r, {r | (chainLen γ s.opp r).toReal ∈ Ioo a b}.indicator 1 r ∂chainBy γ (chainWeight γ) s T := by
        refine lintegral_mono_ae (hT.mono fun r hr => ?_)
        show _ * _ ≤ _
        rw [sum_len hr]
        exact (mul_le_mul' (indicator_le_self' (fun _ _ => zero_le) _) le_rfl).trans (one_mul _).le
      rw [lintegral_indicator_one mS] at this
      exact le_antisymm (this.trans (le_of_eq hTA)) zero_le
    · have e : ∀ r, F (ENNReal.ofReal T, plainBeads γ r) = 0 := fun r => by
        show _ * _ = _
        rw [indicator_of_notMem, zero_mul]
        show (ENNReal.ofReal T).toReal ∉ A
        rwa [ENNReal.toReal_ofReal h0.le]
      simp only [e, lintegral_zero]
  rw [h2] at h1
  -- the density of the two lengths is positive
  let B : Set (ℝ × ℝ) := {p | P285.pr s p ∈ A ∧ P285.pr s.opp p ∈ Ioo a b}
  have mB : MeasurableSet B := ((P285.continuous_pr s).measurable mA).inter ((P285.continuous_pr s.opp).measurable measurableSet_Ioo)
  have pl : ∀ (t : Side) (r : RawChain HField), P285.pr t (chainLens γ r) = (chainLen γ t r).toReal := fun t r => by cases t <;> rfl
  have ml : Measurable (chainLens γ) := (P287.measurable_tot (P287.measurable_len γ .left)).ennreal_toReal.prodMk (P287.measurable_tot (P287.measurable_len γ .right)).ennreal_toReal
  have h3 : (chainUpTo γ (chainWeight γ)).map (chainLens γ) B = 0 := by
    rw [Measure.map_apply ml mB, ← lintegral_indicator_one (ml mB), ← nonpos_iff_eq_zero, ← h1]
    refine lintegral_mono_ae ((ae_upTo hL hγ hM).mono fun r hr => ?_)
    by_cases h : r ∈ chainLens γ ⁻¹' B
    · have h' : P285.pr s (chainLens γ r) ∈ A ∧ P285.pr s.opp (chainLens γ r) ∈ Ioo a b := h
      rw [pl, pl] at h'
      rw [indicator_of_mem h]
      show _ ≤ _ * _
      rw [sum_len hr, indicator_of_mem (show chainLen γ s r ∈ {x : ℝ≥0∞ | x.toReal ∈ A} from h'.1), indicator_of_mem (show chainLen γ s.opp r ∈ {x : ℝ≥0∞ | x.toReal ∈ Ioo a b} from h'.2)]
      simp
    · rw [indicator_of_notMem h]; exact zero_le
  rw [(hC γ hγ).2.2.2.2.1, withDensity_apply _ mB, setLIntegral_eq_zero_iff mB (show Measurable (chainDensity γ (chainWeight γ)) from Measure.measurable_rnDeriv _ _)] at h3
  have h4 : ∀ᵐ p ∂volume.restrict quadrant, p ∉ B := by
    filter_upwards [h3, (hC γ hγ).2.2.2.2.2.1] with p a b hp
    exact b.1.ne' (a hp)
  have mQ : MeasurableSet quadrant := measurableSet_Ioi.prod measurableSet_Ioi
  have h5 : volume (B ∩ quadrant) = 0 := by
    rw [ae_iff] at h4
    simp only [not_not] at h4
    exact (Measure.restrict_apply mB).symm.trans h4
  have h6 : volume (A ∩ Ioi 0) = 0 := by
    have key : (volume : Measure (ℝ × ℝ)) (B ∩ quadrant) = volume (A ∩ Ioi 0) * volume (Ioo a b) := by
      cases s
      · have e : B ∩ quadrant = (A ∩ Ioi 0) ×ˢ Ioo a b := by
          ext p; constructor
          · rintro ⟨⟨x, y⟩, z, w⟩; exact ⟨⟨x, z⟩, y⟩
          · rintro ⟨⟨x, z⟩, y⟩; exact ⟨⟨x, y⟩, z, ha.trans y.1⟩
        rw [e, Measure.volume_eq_prod, Measure.prod_prod]
      · have e : B ∩ quadrant = Ioo a b ×ˢ (A ∩ Ioi 0) := by
          ext p; constructor
          · rintro ⟨⟨x, y⟩, z, w⟩; exact ⟨y, x, w⟩
          · rintro ⟨y, x, z⟩; exact ⟨⟨x, y⟩, ha.trans y.1, z⟩
        rw [e, Measure.volume_eq_prod, Measure.prod_prod, mul_comm]
    rw [h5] at key
    rcases mul_eq_zero.1 key.symm with h | h
    · exact h
    · rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h; linarith
  have h7 : ∀ᵐ T ∂volume.restrict (Ioi (0 : ℝ)), T ∉ A := by
    rw [ae_iff]; simp only [not_not]
    exact (Measure.restrict_apply mA).trans h6
  filter_upwards [h7] with T hT using pos_iff_ne_zero.2 hT

/-- The welding integral of two windows is positive. -/
theorem Wd_pos (hL : Q3_lengths) (hC : Q3_chain) {φ χ : Window1} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (h : ∀ x ∈ Ioo a b, 0 < φ.fn x ∧ 0 < χ.fn x) (g g' : BeadTest) : 0 < Wd 2 φ.fn χ.fn g g' := by
  have key : ∀ (s : Side) (ψ : Window1) (g : BeadTest), (∀ x ∈ Ioo a b, 0 < ψ.fn x) → ∀ᵐ T ∂volume.restrict (Ioi (0 : ℝ)), 0 < Aw 2 s ψ.fn g T := by
    intro s ψ g hψ
    filter_upwards [win_pos hL hC P285.near_two s ha hab] with T hT
    have mI : Measurable fun r => ENNReal.ofReal (ψ.fn (chainLen 2 s.opp r).toReal * P285.lapl 2 s g r) :=
      ((ψ.cont.measurable.comp (P285.measurable_chainLen 2 _).ennreal_toReal).mul (P285.measurable_lapl 2 s g)).ennreal_ofReal
    rw [Aw_lapl hL P285.near_two, lintegral_pos_iff_support mI]
    refine hT.trans_le (measure_mono fun r hr => ?_)
    exact (ENNReal.ofReal_pos.2 (mul_pos (hψ _ hr) (Real.exp_pos _))).ne'
  unfold Wd
  rw [pos_iff_ne_zero, Ne, lintegral_eq_zero_iff (f := fun T => Aw 2 .right φ.fn g T * Aw 2 .left χ.fn g' T) ((Aw_meas hL P285.near_two .right φ.cont g).mul (Aw_meas hL P285.near_two .left χ.cont g'))]
  intro h0
  have h1 : ∀ᵐ T ∂volume.restrict (Ioi (0 : ℝ)), False := by
    filter_upwards [h0, key .right φ g fun x hx => (h x hx).1, key .left χ g' fun x hx => (h x hx).2] with T a b c
    exact (ENNReal.mul_pos b.ne' c.ne').ne' a
  rw [ae_iff] at h1
  simp at h1

end CriticalFK.P290
