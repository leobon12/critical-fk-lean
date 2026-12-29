import CriticalFK.P1307Slice
import CriticalFK.P1307Seen

/-! P1307: the counted identity of locality, for countably many tests, at almost every wall. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint LQGMetric
open scoped Classical ENNReal Distributions
namespace CriticalFK.P1307
open S10 P801 P202 P1171
open IGBlueprint.Root80_5 (block exists_block Disc)

/-- One set of finite mass: the hypothesis of `slice`. -/
theorem counted {Λ : Measure Marked} {t : Side} {D : Window} {N : Marked → PlaneField}
    (hN : Measurable N) {E : Marked → Window} (hadm : ZBAdmissible D)
    (hbel : MeasurableSet (below D E)) {G : S10.Wall × (PlaneTest → ℝ) → Fld D} (hG : Measurable G)
    {g : Marked → Fld D} (hgG : ∀ y : Marked, y.2.Valid → mn t D N G y = g y)
    (hc : ∀ A, MeasurableSet[sideExt t D N ⊔ MeasurableSpace.generateFrom {below D E}] A →
      (∀ y ∈ A, closure (points D) ⊆ points (sideWindow y.2 t)) → Λ A < ∞ → ∀ φ : Test D,
        (∫ y in A, cis (restrictField D (N y) φ) ∂Λ) =
          ∫ y in A, charGaussian (g y φ) (greenCov (points D) φ φ) ∂Λ)
    {B' : Set S10.Wall} (hBm : MeasurableSet B')
    (hBv : ∀ V ∈ B', V.Valid ∧ closure (points D) ⊆ points (sideWindow V t))
    (hfin : Λ (Prod.snd ⁻¹' B') < ∞) {C : Set ((offT D → ℝ) × Prop)} (hC : MeasurableSet C)
    {l : List Disc} (hl : (block l : Set ℂ) ⊆ points D) (p : BT l) :
    ∫ y in Prod.snd ⁻¹' B' ∩ crec D (sw t) N E ⁻¹' C, dif t D N G hl p y ∂Λ = 0 := by
  have hρ : Measurable (crec D (sw t) N E) :=
    measurable_crec (measurable_seen D (measurable_sw t) hN) hbel
  have hAe : Prod.snd ⁻¹' B' ∩ crec D (sw t) N E ⁻¹' C =
      Prod.snd ⁻¹' B' ∩ crec D (fun V => sideWindow V t) N E ⁻¹' C := by
    ext y
    refine and_congr_right fun hy => ?_
    have h1 : crec D (sw t) N E y = crec D (fun V => sideWindow V t) N E y := by
      simp only [crec, sw_eq (hBv _ hy).1]
    exact Iff.of_eq (congrArg (· ∈ C) h1)
  have hAs : MeasurableSet[sideExt t D N ⊔ MeasurableSpace.generateFrom {below D E}]
      (Prod.snd ⁻¹' B' ∩ crec D (sw t) N E ⁻¹' C) := by
    rw [hAe]
    have hs : sideExt t D N ≤ sideExt t D N ⊔ MeasurableSpace.generateFrom {below D E} :=
      le_sup_left
    have hg : MeasurableSpace.generateFrom {below D E} ≤
      sideExt t D N ⊔ MeasurableSpace.generateFrom {below D E} := le_sup_right
    have hr := measurable_crec (m := sideExt t D N ⊔ MeasurableSpace.generateFrom {below D E})
      (s := fun V => sideWindow V t) (fun φ => (sideExt_seen t D N φ).mono hs le_rfl)
      (hg _ (MeasurableSpace.measurableSet_generateFrom rfl))
    exact @MeasurableSet.inter _ (sideExt t D N ⊔ MeasurableSpace.generateFrom {below D E}) _ _
      (((sideExt_snd t D N).mono hs le_rfl) hBm) (hr hC)
  generalize hAdef : Prod.snd ⁻¹' B' ∩ crec D (sw t) N E ⁻¹' C = A at *
  have hAm : MeasurableSet A := hAdef ▸ (measurable_snd hBm).inter (hρ hC)
  have hAB : ∀ y ∈ A, y.2 ∈ B' := fun y hy => by
    rw [← hAdef] at hy; exact hy.1
  have hlt : Λ A < ∞ := (measure_mono hAB).trans_lt hfin
  have : IsFiniteMeasure (Λ.restrict A) := ⟨by simpa using hlt⟩
  refine (split_int ((measurable_distOn_apply (pl p)).comp hN)
    ((measurable_distOn_apply (inB hl p)).comp (measurable_mn t hN hG)) measurable_const
    (ae_of_all _ fun _ => green_nonneg_pl hadm hl p)).2 ?_
  have h1 := hc A hAs (fun y hy => (hBv _ (hAB y hy)).2) hlt (inB hl p)
  refine Eq.trans ?_ (h1.trans (setIntegral_congr_fun hAm fun y hy => ?_))
  · exact integral_congr_ae (ae_of_all _ fun y =>
      congrArg cis (restrict_eq D (N y) (inB hl p) (pl p) fun _ => rfl).symm)
  · simp only [Function.comp_apply, hgG y (hBv _ (hAB y hy)).1]
    rfl

end CriticalFK.P1307
