import CriticalFK.P1816Defs
import CriticalFK.P1758Laws

/-! P1816: the exact law of the pair gives the chances of the central loop and the fair colour. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1816
open CriticalFK.I01 CriticalFK.P701 CriticalFK.P1758
open ST3 (Loop LoopCollection Occurrence occurrenceLoop)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

theorem dens_measurable : Measurable fun X : Place => ENNReal.ofReal (Real.exp (-4 * X.2)) := by fun_prop

/-- The whole weight of the loops of a place, in the set B. -/
def part (g : Shape) (ℓ : ST2.State × Loop → ℝ) (B : Set (Place × Loop)) (X : Place) : ℝ≥0∞ :=
  ∫⁻ l, B.indicator (fun q => loopWeight g ℓ q.1 q.2) (X,l) ∂S08.loopCounting X.1.2

theorem part_measurable (g : Shape) {ℓ : ST2.State × Loop → ℝ} (hℓ : Measurable ℓ) {B : Set (Place × Loop)} (hB : MeasurableSet B) :
    Measurable (part g ℓ B) :=
  ((loopWeight_measurable g hℓ).indicator hB).lintegral_kernel_prod_right' (κ := loopsOf)

/-- Two versions of the length give the same weights. -/
theorem part_same (g : Shape) {ℓ ℓ' : ST2.State × Loop → ℝ} (h : IsLength ℓ) (h' : IsLength ℓ') {B : Set (Place × Loop)}
    (hB : MeasurableSet B) : ∀ᵐ X ∂(sphereLoops.prod volume), part g ℓ B X = part g ℓ' B X := by
  have h1 : ∀ᵐ X : Place ∂sphereLoops.prod volume, ∀ i : Occurrence X.1.2, ℓ (X.1.1,occurrenceLoop i) = ℓ' (X.1.1,occurrenceLoop i) :=
    Measure.quasiMeasurePreserving_fst.ae ((h.eq.and h'.eq).mono fun T hT i => (hT.1 i).trans (hT.2 i).symm)
  refine h1.mono fun X hX => ?_
  have m := fun {ℓ : ST2.State × Loop → ℝ} (hℓ : Measurable ℓ) =>
    ((loopWeight_measurable g hℓ).indicator hB).comp (measurable_prodMk_left (x := X))
  unfold part
  rw [counting_int (ψ := fun l => B.indicator (fun q => loopWeight g ℓ q.1 q.2) (X,l)) (m h.borel),
    counting_int (ψ := fun l => B.indicator (fun q => loopWeight g ℓ' q.1 q.2) (X,l)) (m h'.borel)]
  refine tsum_congr fun i => ?_
  simp only [indicator, loopWeight, hX i]

/-- The law of sphere, loops, height and central loop, with the colour. -/
theorem pair_law (hx : IsSurface .free x) {ℓ : ST2.State × Loop → ℝ} (hℓ : IsLength ℓ) (h : MixedPair (inputLaw x)) :
    ∃ c : ℝ≥0∞, ∀ (B : Set (Place × Loop)) (C : Set Bool), MeasurableSet B →
      x.primary.law {ω | centred x ω ∈ B ∧ decide (markBlue (x.sphere ω)) ∈ C} =
        c * S08.fairSide C * ∫⁻ X, ENNReal.ofReal (Real.exp (-4 * X.2)) * part shape ℓ B X ∂sphereLoops.prod volume := by
  obtain ⟨ℓ', hℓ', c, hc⟩ := h
  refine ⟨c, fun B C hB => ?_⟩
  let S : Set MarkedTarget := {w | ((w.1,w.2.2),w.2.1.1) ∈ B ∧ w.2.1.2 ∈ C}
  have hS : MeasurableSet S := ((by fun_prop : Measurable fun w : MarkedTarget => (((w.1,w.2.2),w.2.1.1) : Place × Loop)) hB).inter
    ((by fun_prop : Measurable fun w : MarkedTarget => w.2.1.2) (Set.to_countable C).measurableSet)
  have hin : AEMeasurable (surfaceInput x) x.primary.law := (P589.SurfaceInputMeasurable_of .free Ω x hx).2
  have hm : Measurable fun v : SurfaceInput => markedTarget v.2.1.1 v.2.1.2 :=
    P705.markedTarget_measurable.comp (by fun_prop : Measurable fun v : SurfaceInput => (v.2.1.1,v.2.1.2))
  have e1 : x.primary.law {ω | centred x ω ∈ B ∧ decide (markBlue (x.sphere ω)) ∈ C} =
      inputLaw x {v | markedTarget v.2.1.1 v.2.1.2 ∈ S} := (Measure.map_apply_of_aemeasurable hin (hm hS)).symm
  rw [e1, hc S hS, mul_assoc]
  congr 1
  have mp : Measurable fun X : Place => ENNReal.ofReal (Real.exp (-4 * X.2)) * part shape ℓ B X :=
    dens_measurable.mul (part_measurable shape hℓ.borel hB)
  rw [← lintegral_const_mul _ mp]
  refine lintegral_congr_ae ((part_same shape hℓ hℓ' hB).mono fun X hX => ?_)
  have e2 : ∫⁻ l, loopWeight shape ℓ' X l * ∫⁻ b, S.indicator 1 (X.1,(l,b),X.2) ∂S08.fairSide ∂S08.loopCounting X.1.2 =
      S08.fairSide C * part shape ℓ' B X := by
    unfold part
    have ml : Measurable fun l => B.indicator (fun q => loopWeight shape ℓ' q.1 q.2) (X,l) :=
      ((loopWeight_measurable shape hℓ'.borel).indicator hB).comp (measurable_prodMk_left (x := X))
    rw [← lintegral_const_mul _ ml]
    refine lintegral_congr fun l => ?_
    by_cases hl : (X,l) ∈ B
    · have e3 : ∀ b, S.indicator (1 : MarkedTarget → ℝ≥0∞) (X.1,(l,b),X.2) = C.indicator 1 b := fun b => by
        have : ((X.1,(l,b),X.2) : MarkedTarget) ∈ S ↔ b ∈ C := ⟨fun k => k.2, fun k => ⟨hl, k⟩⟩
        simp only [indicator, this]; rfl
      simp only [e3, lintegral_indicator_one (Set.to_countable C).measurableSet]
      rw [show B.indicator (fun q => loopWeight shape ℓ' q.1 q.2) (X,l) = loopWeight shape ℓ' X l from indicator_of_mem hl _, mul_comm]
    · have e3 : ∀ b, S.indicator (1 : MarkedTarget → ℝ≥0∞) (X.1,(l,b),X.2) = 0 := fun b => indicator_of_notMem (fun k => hl k.1) _
      simp only [e3, lintegral_zero, mul_zero]
      rw [show B.indicator (fun q => loopWeight shape ℓ' q.1 q.2) (X,l) = 0 from indicator_of_notMem hl _, mul_zero]
  change _ * _ = _
  rw [e2]
  change _ = S08.fairSide C * (_ * part shape ℓ B X)
  rw [hX, mul_left_comm]

theorem fair_univ : S08.fairSide univ = 1 := by simpa [S08.fairSide] using ENNReal.add_halves (1 : ℝ≥0∞)
theorem fair_true : S08.fairSide {true} = 2⁻¹ := by simp [S08.fairSide]

/-- **The chances of the central loop**, repaired text of `P1758.CentralChance`. -/
theorem CentralChance_of : CentralChance := by
  intro ℓ hℓ Ω _ x hx h
  obtain ⟨c, hc⟩ := pair_law hx hℓ h
  have hP := placeLaw_prob hx
  have hm := centred_measurable hx
  let μ : Measure Place := sphereLoops.prod volume
  let d : Place → ℝ≥0∞ := fun X => ENNReal.ofReal (Real.exp (-4 * X.2))
  let N := part shape ℓ univ
  have mN : Measurable N := part_measurable shape hℓ.borel .univ
  have md : Measurable d := dens_measurable
  have hB : ∀ B, MeasurableSet B → x.primary.law {ω | centred x ω ∈ B} = c * ∫⁻ X, d X * part shape ℓ B X ∂μ := fun B hB => by
    have := hc B univ hB
    rw [fair_univ, mul_one] at this
    rw [← this]; congr 1; ext ω; exact (and_iff_left (mem_univ _)).symm
  have hf : c * ∫⁻ X, d X * N X ∂μ = 1 := by
    rw [← hB univ .univ]
    have := law_prob hx
    simp
  -- law of the place
  have hp : placeLaw x = μ.withDensity fun X => c * (d X * N X) := by
    refine Measure.ext fun A hA => ?_
    have hA' : MeasurableSet (Prod.fst ⁻¹' A : Set (Place × Loop)) := measurable_fst hA
    rw [placeLaw, Measure.map_apply (μ := x.primary.law) (f := targetHeight x) hm.fst hA, withDensity_apply _ hA, ← lintegral_indicator hA]
    refine (hB _ hA').trans ?_
    have mq : Measurable fun X => d X * part shape ℓ (Prod.fst ⁻¹' A) X := md.mul (part_measurable shape hℓ.borel hA')
    rw [← lintegral_const_mul _ mq]
    refine lintegral_congr fun X => ?_
    by_cases hX : X ∈ A
    · rw [indicator_of_mem hX]
      have : part shape ℓ (Prod.fst ⁻¹' A) X = N X := by
        refine lintegral_congr fun l => ?_
        rw [indicator_of_mem (show (X,l) ∈ Prod.fst ⁻¹' A from hX), indicator_of_mem (mem_univ _)]
      rw [this]
    · rw [indicator_of_notMem hX]
      have : part shape ℓ (Prod.fst ⁻¹' A) X = 0 := by
        refine (lintegral_congr fun l => ?_).trans lintegral_zero
        exact indicator_of_notMem (show (X,l) ∉ Prod.fst ⁻¹' A from hX) _
      rw [this, mul_zero, mul_zero]
  have mdN : Measurable fun X => d X * N X := md.mul mN
  have hdens : Measurable fun X => c * (d X * N X) := (md.mul mN).const_mul c
  have hfin : ∀ᵐ X ∂μ, c * (d X * N X) < ∞ := by
    refine ae_lt_top hdens ?_
    rw [lintegral_const_mul _ mdN, hf]; exact ENNReal.one_ne_top
  refine ⟨shape, fun X => (N X)⁻¹, mN.inv, fun B hBm => ?_⟩
  have mp := part_measurable shape hℓ.borel hBm
  have mq : Measurable fun X => d X * part shape ℓ B X := md.mul mp
  have mr : Measurable fun X => (N X)⁻¹ * part shape ℓ B X := mN.inv.mul mp
  have e : ∫⁻ X, (N X)⁻¹ * part shape ℓ B X ∂placeLaw x = c * ∫⁻ X, d X * part shape ℓ B X ∂μ := by
    rw [hp, lintegral_withDensity_eq_lintegral_mul _ hdens mr, ← lintegral_const_mul _ mq]
    refine lintegral_congr_ae (hfin.mono fun X hX => ?_)
    have hle : part shape ℓ B X ≤ N X := lintegral_mono fun l => indicator_le_indicator_of_subset (subset_univ _) (fun _ => bot_le) _
    change c * (d X * N X) * ((N X)⁻¹ * part shape ℓ B X) = c * (d X * part shape ℓ B X)
    by_cases h0 : N X = 0
    · have : part shape ℓ B X = 0 := le_antisymm (h0 ▸ hle) bot_le
      rw [this]; simp
    · have hd0 : d X ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
      have hc0 : c ≠ 0 := fun h => by rw [h, zero_mul] at hf; exact zero_ne_one hf
      have ht : N X ≠ ∞ := fun h => by
        rw [h, ENNReal.mul_top hd0, ENNReal.mul_top hc0] at hX; exact lt_irrefl _ hX
      calc _ = c * d X * (N X * (N X)⁻¹) * part shape ℓ B X := by ring
        _ = _ := by rw [ENNReal.mul_inv_cancel h0 ht]; ring
  exact (hB B hBm).trans e.symm

/-- **The fair colour**, repaired text of `P1758.FairColour`. -/
theorem FairColour_of (hℓ : ∃ ℓ, IsLength ℓ) : FairColour := by
  intro Ω _ x hx h B hB
  obtain ⟨ℓ, hℓ⟩ := hℓ
  obtain ⟨c, hc⟩ := pair_law hx hℓ h
  have h1 := hc B {true} hB
  have h2 := hc B univ hB
  rw [fair_true] at h1
  rw [fair_univ, mul_one] at h2
  have e1 : {ω | centred x ω ∈ B ∧ markBlue (x.sphere ω)} = {ω | centred x ω ∈ B ∧ decide (markBlue (x.sphere ω)) ∈ ({true} : Set Bool)} := by
    ext ω; simp
  have e2 : {ω | centred x ω ∈ B} = {ω | centred x ω ∈ B ∧ decide (markBlue (x.sphere ω)) ∈ (univ : Set Bool)} := by
    ext ω; exact (and_iff_left (mem_univ _)).symm
  rw [e1, e2, h1, h2, mul_comm c, mul_assoc]

end CriticalFK.P1816
#print axioms CriticalFK.P1816.CentralChance_of
#print axioms CriticalFK.P1816.FairColour_of
