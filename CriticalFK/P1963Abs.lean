import CriticalFK.P1966Kernel
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! P1963, part 4: **a reading which is known through an injective code is a Borel function.** No geometry. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical
namespace CriticalFK.P1963

variable {X V R J : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V]
  [MeasurableSpace R] [StandardBorelSpace R] [MeasurableSpace J]

/-- v is drawn from h, w from the kernel κ over x. The code r of w has the law of the code r' of v, for almost every x; and v is determined by x and its code.
Then v can be read from x and w. -/
theorem exists_reading {ν : Measure X} [SFinite ν] {h : Measure V} [IsProbabilityMeasure h] {κ : Kernel X J} [IsMarkovKernel κ] {r' : X × V → R} {r : X × J → R}
    (mr' : Measurable r') (mr : Measurable r) (law : ∀ᵐ x ∂ν, (κ x).map (fun w => r (x,w)) = h.map fun v => r' (x,v)) {P : X × V → Prop}
    (hP : ∀ᵐ p ∂ν.prod h, P p) (inj : ∀ x v v', P (x,v) → P (x,v') → r' (x,v) = r' (x,v') → v = v') :
    ∃ F : X × J → V, Measurable F ∧ (ν ⊗ₘ κ).map (fun y => (y.1,F y)) = ν.prod h ∧ ∀ᵐ y ∂ν ⊗ₘ κ, P (y.1,F y) ∧ r' (y.1,F y) = r y := by
  obtain ⟨N, hN, mN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 hP)
  have hE : ∀ p, p ∉ N → P p := fun p hp => by by_contra hc; exact hp (hN hc)
  let m : X × V → X × R := fun p => (p.1,r' p)
  have mm : Measurable m := measurable_fst.prodMk mr'
  have : StandardBorelSpace (Nᶜ : Set (X × V)) := mN.compl.standardBorel
  have hi : MeasurableEmbedding fun p : (Nᶜ : Set (X × V)) => m p.1 := by
    refine (mm.comp measurable_subtype_coe).measurableEmbedding ?_
    rintro ⟨⟨x, v⟩, hp⟩ ⟨⟨x', v'⟩, hp'⟩ e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    change x = x' at e1
    subst e1
    have := inj x v v' (hE _ hp) (hE _ hp') e2
    subst this; rfl
  obtain ⟨G, mG, hG⟩ := hi.exists_measurable_extend (g := fun p : (Nᶜ : Set (X × V)) => p.1.2) measurable_subtype_coe.snd fun _ => inferInstance
  have hG : ∀ p, p ∉ N → G (m p) = p.2 := fun p hp => congrFun hG ⟨p, hp⟩
  have mx : Measurable fun y : X × J => (y.1,r y) := measurable_fst.prodMk mr
  have E : (ν ⊗ₘ κ).map (fun y => (y.1,r y)) = (ν.prod h).map m := by
    ext s hs
    rw [Measure.map_apply mx hs, Measure.map_apply mm hs, Measure.compProd_apply (mx hs), Measure.prod_apply (mm hs)]
    refine lintegral_congr_ae (law.mono fun x hx => ?_)
    have k := congrArg (fun M : Measure R => M (Prod.mk x ⁻¹' s)) hx
    rw [Measure.map_apply (show Measurable fun w => r (x,w) from mr.comp measurable_prodMk_left) (measurable_prodMk_left hs),
      Measure.map_apply (show Measurable fun v => r' (x,v) from mr'.comp measurable_prodMk_left) (measurable_prodMk_left hs)] at k
    exact k
  have hn : ∀ᵐ p ∂ν.prod h, p ∉ N := measure_eq_zero_iff_ae_notMem.1 h0
  have mq : Measurable fun z : X × R => (z.1,G z) := measurable_fst.prodMk mG
  refine ⟨fun y => G (y.1,r y), mG.comp mx, ?_, ?_⟩
  · have e1 : (ν ⊗ₘ κ).map (fun y => (y.1,G (y.1,r y))) = ((ν ⊗ₘ κ).map fun y => (y.1,r y)).map fun z => (z.1,G z) := (Measure.map_map mq mx).symm
    rw [e1, E, Measure.map_map mq mm]
    conv_rhs => rw [← Measure.map_id (μ := ν.prod h)]
    refine Measure.map_congr (hn.mono fun p hp => ?_)
    show (p.1,G (m p)) = p
    rw [hG p hp]
  · have mS : MeasurableSet {z : X × R | (z.1,G z) ∉ N ∧ r' (z.1,G z) = z.2} :=
      (mq mN).compl.inter (measurableSet_eq_fun (mr'.comp mq) measurable_snd)
    have h1 : ∀ᵐ z ∂(ν.prod h).map m, (z.1,G z) ∉ N ∧ r' (z.1,G z) = z.2 := (ae_map_iff mm.aemeasurable mS).2 (hn.mono fun p hp => by
      have e : ((m p).1,G (m p)) = p := by rw [hG p hp]
      rw [e]; exact ⟨hp, rfl⟩)
    rw [← E] at h1
    exact (ae_of_ae_map mx.aemeasurable h1).mono fun y hy => ⟨hE _ hy.1, hy.2⟩

/-- A law on X × Bool which the flip of the bit preserves is a law of X with a fair coin. -/
theorem fair_split {ν : Measure (X × Bool)} [SFinite ν] (hν : ν.map (fun p => (p.1,!p.2)) = ν) {c : Measure Bool}
    (hc : c = (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true) : ν = (ν.map Prod.fst).prod c := by
  have mf : Measurable fun p : X × Bool => (p.1,!p.2) := measurable_fst.prodMk ((measurable_of_countable _).comp measurable_snd)
  have : SFinite c := by rw [hc]; infer_instance
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have h1 : ∫⁻ p, f p ∂ν = ∫⁻ p, f (p.1,!p.2) ∂ν := by conv_lhs => rw [← hν, lintegral_map hf mf]
  have g : ∀ b, Measurable fun x : X => f (x,b) := fun b => hf.comp measurable_prodMk_right
  have gs : Measurable fun x : X => f (x,false) + f (x,true) := (g _).add (g _)
  have h2 : ∫⁻ p, f p ∂ν + ∫⁻ p, f p ∂ν = ∫⁻ x, (f (x,false) + f (x,true)) ∂ν.map Prod.fst := by
    rw [lintegral_map gs measurable_fst]
    conv_lhs => rw [h1]; rhs; rw [← h1]
    rw [← lintegral_add_left (show Measurable fun p : X × Bool => f (p.1,!p.2) from hf.comp mf)]
    refine lintegral_congr fun p => ?_
    obtain ⟨x, b⟩ := p
    cases b
    · exact add_comm _ _
    · rfl
  rw [lintegral_prod _ hf.aemeasurable]
  have h3 : ∀ x, ∫⁻ b, f (x,b) ∂c = (1 / 2 : ℝ≥0∞) * (f (x,false) + f (x,true)) := fun x => by
    rw [hc, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac, mul_add]; rfl
  simp only [h3]
  rw [lintegral_const_mul _ gs, ← h2, ← two_mul, ← mul_assoc]
  rw [one_div, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

end CriticalFK.P1963
#print axioms CriticalFK.P1963.exists_reading
