import CriticalFK.P1816Kernel
import CriticalFK.P1816Chance
import CriticalFK.P1699Law
import CriticalFK.P1637Plan

/-! P1816: the clause `MixedPair` holds for the embedded sphere of P1699. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical ProbabilityTheory
namespace CriticalFK.P1816
open ST3 S08 S48 P495 I01 P1637 P1699 P701 P1758

/-! `mixedInt`: `K14Shown`. -/

/-- The weight of a palm point at the height h. -/
def heavy (ℓ : ST2.State × Loop → ℝ) (f : MarkedTarget → ℝ≥0∞) (h : ℝ) (d : DecoratedPalmPoint) : ℝ≥0∞ :=
  ENNReal.ofReal (shape.weight (Real.exp h * ℓ (d.1,d.2.2.1))) * f (toTarget d h)

section
variable {ℓ : ST2.State × Loop → ℝ} (hℓ : Measurable ℓ) {f : MarkedTarget → ℝ≥0∞} (hf : Measurable f)
include hℓ hf

theorem heavy_measurable (h : ℝ) : Measurable (heavy ℓ f h) := by
  have m1 : Measurable fun d : DecoratedPalmPoint => ℓ (d.1,d.2.2.1) := hℓ.comp (by fun_prop)
  have m2 : Measurable fun d : DecoratedPalmPoint => toTarget d h := by unfold toTarget; fun_prop
  have m3 : Measurable fun d : DecoratedPalmPoint => shape.weight (Real.exp h * ℓ (d.1,d.2.2.1)) :=
    (weight_measurable shape).comp (m1.const_mul _)
  exact m3.ennreal_ofReal.mul (hf.comp m2)

/-- All loops and both colours over one place. -/
def inner (ℓ : ST2.State × Loop → ℝ) (f : MarkedTarget → ℝ≥0∞) (X : Place) : ℝ≥0∞ :=
  ∫⁻ l, loopWeight shape ℓ X l * ∫⁻ b, f (X.1,(l,b),X.2) ∂fairSide ∂loopCounting X.1.2

theorem inner_measurable : Measurable (inner ℓ f) := by
  have m2 : ∀ b : Bool, Measurable fun q : Place × Loop => f (q.1.1,(q.2,b),q.1.2) := fun b => hf.comp (by fun_prop)
  have m1 : Measurable fun q : Place × Loop => loopWeight shape ℓ q.1 q.2 * ∫⁻ b, f (q.1.1,(q.2,b),q.1.2) ∂fairSide := by
    refine (loopWeight_measurable shape hℓ).mul ?_
    simp only [P170.fairSide_lintegral]
    exact ((m2 false).const_mul _).add ((m2 true).const_mul _)
  exact m1.lintegral_kernel_prod_right' (κ := loopsOf)

omit hℓ hf in
theorem heavy_flag (h : ℝ) (s : ST2.State) (Γ : LoopCollection) (L : Loop) : ∫⁻ b, heavy ℓ f h (s,Γ,L,b) ∂fairSide =
    loopWeight shape ℓ ((s,Γ),h) L * ∫⁻ b, f ((s,Γ),(L,b),h) ∂fairSide := by
  have h0 : loopWeight shape ℓ ((s,Γ),h) L ≠ ∞ := ENNReal.ofReal_ne_top
  rw [← lintegral_const_mul' _ _ h0]
  exact lintegral_congr fun b => rfl

theorem heavy_palm (h : ℝ) : ∫⁻ d, heavy ℓ f h d ∂criticalDecoratedPalm = ∫⁻ T, inner ℓ f (T,h) ∂sphereLoops := by
  have mh : Measurable fun T : Target => inner ℓ f (T,h) := (inner_measurable hℓ hf).comp measurable_prodMk_right
  have mh' : Measurable (heavy ℓ f h) := heavy_measurable hℓ hf h
  have e1 := P170.decorated_lintegral (ST2.Pcrit : Measure ST2.State) (cle4Law : Measure LoopCollection) mh'
  simp only [heavy_flag] at e1
  have e2 : ∫⁻ T, inner ℓ f (T,h) ∂sphereLoops =
      ∫⁻ s, ∫⁻ Γ, inner ℓ f ((s,Γ),h) ∂(cle4Law : Measure LoopCollection) ∂(ST2.Pcrit : Measure ST2.State) := by
    unfold sphereLoops
    exact lintegral_prod _ mh.aemeasurable
  rw [e2]
  exact e1

/-- Integral over the height of the Palm integral. -/
theorem mixedInt_palm : ∫⁻ h : ℝ, ENNReal.ofReal (Real.exp (-4 * h)) * ∫⁻ d, heavy ℓ f h d ∂criticalDecoratedPalm = mixedInt ℓ f := by
  have mN := inner_measurable hℓ hf
  have mP : Measurable fun X : Place => ENNReal.ofReal (Real.exp (-4 * X.2)) * inner ℓ f X := dens_measurable.mul mN
  simp only [heavy_palm hℓ hf]
  change _ = ∫⁻ X, ENNReal.ofReal (Real.exp (-4 * X.2)) * inner ℓ f X ∂sphereLoops.prod volume
  rw [lintegral_prod_symm _ mP.aemeasurable]
  exact lintegral_congr fun h => (lintegral_const_mul _ (mN.comp measurable_prodMk_right)).symm
end

/-- A Borel length is the length of almost every counted loop. -/
theorem length_palm {ℓ : ST2.State × Loop → ℝ} (hℓ : IsLength ℓ) :
    ∀ᵐ d ∂criticalDecoratedPalm, ℓ (d.1,d.2.2.1) = S09.intrinsicLength d.1 d.2.2.1 := by
  filter_upwards [palm_base (P := (ST2.Pcrit : Measure ST2.State)) (ν := (cle4Law : Measure LoopCollection)) hℓ.eq,
    P495.palm_is_loop (P := (ST2.Pcrit : Measure ST2.State)) (ν := (cle4Law : Measure LoopCollection))] with d h ⟨i,hi⟩
  rw [← hi]; exact h i

/-- The reading of one record at the height h. -/
def readAt (f : MarkedTarget → ℝ≥0∞) (v : CutRecord × ℝ) : ℝ≥0∞ := ∫⁻ n, f (toTarget (frameOf 0 v.1.1 n) v.2) ∂P782.palmMarks v.1.1

def weighed (f : MarkedTarget → ℝ≥0∞) (v : CutRecord × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-4 * v.2)) * ENNReal.ofReal (shape.weight (Real.exp v.2 * v.1.2.1.1.1)) * readAt f v

section
variable {f : MarkedTarget → ℝ≥0∞} (hf : Measurable f)
include hf

theorem readAt_measurable : Measurable (readAt f) := by
  have m1 : Measurable fun w : (CutRecord × ℝ) × Marks => f (toTarget (frameOf 0 w.1.1.1 w.2) w.1.2) :=
    hf.comp (toTarget_measurable.comp (((frameOf_measurable 0).comp (by fun_prop : Measurable fun w : (CutRecord × ℝ) × Marks =>
      (w.1.1.1, w.2))).prodMk measurable_fst.snd))
  exact m1.lintegral_kernel_prod_right' (κ := P782.palmMarks.comap (fun v : CutRecord × ℝ => v.1.1) (by fun_prop))

theorem weighed_measurable : Measurable (weighed f) := by
  have a1 : Measurable fun v : CutRecord × ℝ => Real.exp v.2 * v.1.2.1.1.1 := by fun_prop
  exact ((by fun_prop : Measurable fun v : CutRecord × ℝ => ENNReal.ofReal (Real.exp (-4 * v.2))).mul
    ((weight_measurable shape).comp a1).ennreal_ofReal).mul (readAt_measurable hf)

/-- The density goes to the records. -/
theorem record_swap {J : Measure CutRecord} [SigmaFinite J] :
    ∫⁻ u, ∫⁻ x, reading f (u, x) ∂((J.prod P494.unif).withDensity dens) ∂mixedLength =
      ∫⁻ x, dens x * ∫⁻ u, reading f (u,x) ∂mixedLength ∂(J.prod P494.unif) := by
  have h2 := P1361.mixedLength_prob
  have mR := reading_measurable hf
  rw [lintegral_lintegral_swap (f := fun u x => reading f (u,x)) mR.aemeasurable]
  exact lintegral_withDensity_eq_lintegral_mul _ dens_measurable' mR.lintegral_prod_left'

/-- The common length becomes the height. -/
theorem record_height {J : Measure CutRecord} [SigmaFinite J] (hv : ∀ᵐ r ∂J, 0 < r.2.1.1.1) :
    ∫⁻ x, dens x * ∫⁻ u, reading f (u,x) ∂mixedLength ∂(J.prod P494.unif) =
      lengthMass * ENNReal.ofReal factor * ∫⁻ h : ℝ, ∫⁻ r, weighed f (r,h) ∂J := by
  have h2 := P1361.mixedLength_prob
  have pu : IsProbabilityMeasure P494.unif := inferInstance
  have mW := weighed_measurable hf
  have mU : Measurable fun x : CutRecord × ℝ => dens x * ∫⁻ u, reading f (u,x) ∂mixedLength :=
    dens_measurable'.mul (reading_measurable hf).lintegral_prod_left'
  have mWr : Measurable fun r => ∫⁻ h : ℝ, weighed f (r,h) := mW.lintegral_prod_right'
  have e2 : ∫⁻ x, dens x * ∫⁻ u, reading f (u,x) ∂mixedLength ∂(J.prod P494.unif) =
      ∫⁻ r, lengthMass * ENNReal.ofReal factor * (∫⁻ h : ℝ, weighed f (r,h)) ∂J := by
    rw [lintegral_prod _ mU.aemeasurable]
    refine lintegral_congr_ae (hv.mono fun r hp => ?_)
    have k : ∀ t : ℝ, dens (r,t) * ∫⁻ u, reading f (u,(r,t)) ∂mixedLength = lengthMass * ENNReal.ofReal factor * ∫⁻ h : ℝ, weighed f (r,h) :=
      fun t => height_law (s := r.2.1.1.1) hp factor_pos.le (φ := fun h => readAt f (r,h)) ((readAt_measurable hf).comp measurable_prodMk_left)
    simp only [k, lintegral_const, measure_univ, mul_one]
  rw [e2, lintegral_const_mul _ mWr, lintegral_lintegral_swap (f := fun r h => weighed f (r,h)) mW.aemeasurable]

omit hf in
theorem heavy_frame (ℓ : ST2.State × Loop → ℝ) (f : MarkedTarget → ℝ≥0∞) (h : ℝ) (d : DecoratedPalmPoint) (n : Marks) {t : ℝ}
    (hn : ℓ ((P623.movedPalm d n).1,(P623.movedPalm d n).2.2.1) = t) :
    heavy ℓ f h (frameOf 0 d n) = ENNReal.ofReal (shape.weight (Real.exp h * t)) * f (toTarget (frameOf 0 d n) h) := by
  have e : ∀ d' : DecoratedPalmPoint, heavy ℓ f h d' = ENNReal.ofReal (shape.weight (Real.exp h * ℓ (d'.1,d'.2.2.1))) * f (toTarget d' h) :=
    fun _ => rfl
  have e1 : (frameOf 0 d n).1 = (P623.movedPalm d n).1 := rfl
  have e2 : (frameOf 0 d n).2.2.1 = (P623.movedPalm d n).2.2.1 := rfl
  rw [e, e1, e2, hn]

/-- One height: the free marks and the length in the new frame. -/
theorem record_palm (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) {J : Measure CutRecord} [SigmaFinite J] (j₁ : J.map Prod.fst = criticalDecoratedPalm)
    (hJ : (J ⊗ₘ freeMarks).map (fun x => P623.movedPalm x.1.1 x.2) = criticalDecoratedPalm)
    (hr : ∀ᵐ x ∂J ⊗ₘ freeMarks, RecordGood (P782.moveRecord x)) {ℓ : ST2.State × Loop → ℝ} (hℓ : IsLength ℓ) (h : ℝ) :
    ∫⁻ d, heavy ℓ f h d ∂criticalDecoratedPalm = ∫⁻ r, ENNReal.ofReal (shape.weight (Real.exp h * r.2.1.1.1)) * readAt f (r,h) ∂J := by
  have mH : Measurable (heavy ℓ f h) := heavy_measurable hℓ.borel hf h
  have mv : Measurable fun x : CutRecord × Marks => P623.movedPalm x.1.1 x.2 :=
    P782.measurable_movedPalm.comp (measurable_fst.fst.prodMk measurable_snd)
  have hlen : ∀ᵐ x ∂J ⊗ₘ freeMarks, ℓ ((P623.movedPalm x.1.1 x.2).1,(P623.movedPalm x.1.1 x.2).2.2.1) = x.1.2.1.1.1 := by
    have a1 := length_palm hℓ
    rw [← hJ] at a1
    filter_upwards [ae_of_ae_map mv.aemeasurable a1, hr] with x b1 b2 using b1.trans b2.length
  have hlen' := Measure.ae_ae_of_ae_compProd hlen
  have mF : Measurable fun q : DecoratedPalmPoint × Marks => heavy ℓ f h (frameOf 0 q.1 q.2) := mH.comp (frameOf_measurable 0)
  have mG : Measurable fun d => ∫⁻ n, heavy ℓ f h (frameOf 0 d n) ∂P782.palmMarks d := mF.lintegral_kernel_prod_right'
  rw [← colour_law hC h9 mH, ← j₁, lintegral_map mG measurable_fst]
  refine lintegral_congr_ae (hlen'.mono fun r hl => ?_)
  change ∫⁻ n, heavy ℓ f h (frameOf 0 r.1 n) ∂P782.palmMarks r.1 = _
  unfold readAt
  change _ = ENNReal.ofReal (shape.weight (Real.exp h * r.2.1.1.1)) * ∫⁻ n, f (toTarget (frameOf 0 r.1 n) h) ∂P782.palmMarks r.1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae (hl.mono fun n hn => ?_)
  exact heavy_frame ℓ f h r.1 n hn

/-- **The records with common length**, read from free marks. -/
theorem record_int (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) {J : Measure CutRecord} [SigmaFinite J] (j₁ : J.map Prod.fst = criticalDecoratedPalm)
    (hv : ∀ᵐ r ∂J, 0 < r.2.1.1.1)
    (hJ : (J ⊗ₘ freeMarks).map (fun x => P623.movedPalm x.1.1 x.2) = criticalDecoratedPalm)
    (hr : ∀ᵐ x ∂J ⊗ₘ freeMarks, RecordGood (P782.moveRecord x)) {ℓ : ST2.State × Loop → ℝ} (hℓ : IsLength ℓ) :
    ∫⁻ u, ∫⁻ x, reading f (u, x) ∂((J.prod P494.unif).withDensity dens) ∂mixedLength =
      lengthMass * ENNReal.ofReal factor * mixedInt ℓ f := by
  rw [record_swap hf, record_height hf hv, ← mixedInt_palm hℓ.borel hf]
  refine congrArg _ (lintegral_congr fun h => ?_)
  rw [record_palm hf hC h9 j₁ hJ hr hℓ h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun r => mul_assoc _ _ _
end

/-! `MixedShown`, `mixedPair_iff`, `mixedPair_of`: `K14Shown`. -/

/-- **`P1637.Gap2` with the exact law**: an embedding of the pair of fans whose sphere, central loop, colour and height have the law of
the clause. -/
theorem embedding_mixed (h9 : S08.P5_9) (hL : S48.LengthAgreement) (hC : S02.CLE4SphereLaw) (Ω Z : Type) [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω) (Φ : FanSpace T Z) (h : IsFan Φ) (h0 : Φ.start = none) :
    ∃ K : Kernel (Core Z) EmbeddedPart, IsEmbedding Φ K ∧ MixedShown ((coreLaw Φ ⊗ₘ K).map Prod.snd) := by
  obtain ⟨J, sJ, j₁, j₂, hgood, hJ, hr⟩ := records h9 hL hC
  have hv : ∀ᵐ r ∂J, 0 < r.2.1.1.1 := hgood.mono fun r hr => hr.2.valid.1.1
  obtain ⟨pρ, hρ, a1, a2⟩ := P1816.reweighted j₂ hv
  let ρ := (J.prod P494.unif).withDensity dens
  have := P189.record_standard
  have hne : Nonempty (CutRecord × ℝ) := ρ.nonempty_of_neZero
  let κ : Kernel (LoopDisk × LoopDisk) (CutRecord × ℝ) := condDistrib id diskPair ρ
  have hκ : twoDisks ⊗ₘ κ = ρ.map fun x => (diskPair x, x) := by
    rw [← hρ]; exact compProd_map_condDistrib diskPair_measurable.aemeasurable aemeasurable_id
  have hg : ∀ᵐ r ∂J, PalmGood r.1 := hgood.mono fun r hr => hr.1
  have pu : IsProbabilityMeasure P494.unif := inferInstance
  have hg' : ∀ᵐ x ∂ρ, PalmGood x.1.1 := a1.ae_le (Measure.quasiMeasurePreserving_fst.ae hg)
  refine ⟨embedK κ h h0, ⟨inferInstance, embedK_glued hκ hg a1 h h0 hr, ?_, ?_, ae_of_all _ fun q => embedK_marks κ h h0 q,
    embedK_even hκ hg a1 h h0⟩, ?_⟩
  · exact Measure.AbsolutelyContinuous.mk fun N hN h3 => (embedK_class hκ hg a1 a2 hJ h h0 hN).2 h3
  · exact Measure.AbsolutelyContinuous.mk fun N hN h3 => (embedK_class hκ hg a1 a2 hJ h h0 hN).1 h3
  · obtain ⟨ℓ, hℓ, -⟩ := exists_length (P189.length_core h9.1 P192.intrinsic_version_closed)
    refine ⟨ℓ, hℓ, lengthMass * ENNReal.ofReal factor, fun B hB => ?_⟩
    have mf : Measurable (B.indicator (1 : MarkedTarget → ℝ≥0∞)) := measurable_one.indicator hB
    have mE : MeasurableSet {s : Core Z × EmbeddedPart | shown s.2 ∈ B} := (shown_measurable.comp measurable_snd) hB
    have mS : MeasurableSet {E | shown E ∈ B} := shown_measurable hB
    rw [Measure.map_apply measurable_snd mS, ← record_int mf hC h9 j₁ hv hJ hr hℓ, ← core_shown hκ hg' h h0 mf]
    exact (lintegral_indicator_one mE).symm

end CriticalFK.P1816
#print axioms CriticalFK.P1816.embedding_mixed
#print axioms CriticalFK.P1816.mixedPair_of
