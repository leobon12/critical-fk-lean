import CriticalFK.P1963Abs
import CriticalFK.P1966Kernel
import CriticalFK.P1966Law

/-! P1963, part 6, general facts on kernels: a kernel which is constant on the fibres of a map comes from a kernel below (`descend`); a fair coin
goes along (`coin_split`); product measures over two indices. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical
namespace CriticalFK.P1963

variable {W Z Y : Type} [MeasurableSpace W] [MeasurableSpace Z] [MeasurableSpace Y]

/-- **A kernel constant on the fibres of g comes from below.** -/
theorem descend [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Z] {μ : Measure W} [SFinite μ] {g : W → Z} (hg : Measurable g) (hs : SigmaFinite (μ.map g))
    {κ : Kernel W Y} [IsMarkovKernel κ] {G : Z → Measure Y} (h : ∀ᵐ w ∂μ, κ w = G (g w)) :
    ∃ (η : Kernel Z Y) (_ : IsMarkovKernel η), (∀ᵐ z ∂μ.map g, η z = G z) ∧ (μ ⊗ₘ κ).map (fun y => (g y.1,y.2)) = μ.map g ⊗ₘ η := by
  obtain ⟨τ, iτ, hτ⟩ := P206.exists_record_kernel μ g id hg aemeasurable_id
  have mg : Measurable fun w : W => (g w,id w) := hg.prodMk measurable_id
  have h1 : ∀ᵐ y ∂μ.map g ⊗ₘ τ, g y.2 = y.1 ∧ κ y.2 = G (g y.2) := by
    obtain ⟨N, hN, mN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
    have k : ∀ᵐ y ∂μ.map g ⊗ₘ τ, g y.2 = y.1 ∧ y.2 ∉ N := by
      rw [← hτ]
      refine (ae_map_iff mg.aemeasurable ((measurableSet_eq_fun (hg.comp measurable_snd) measurable_fst).inter (measurable_snd mN.compl))).2 ?_
      exact (measure_eq_zero_iff_ae_notMem.1 h0).mono fun w hw => ⟨rfl, hw⟩
    refine k.mono fun y hy => ⟨hy.1, ?_⟩
    by_contra hc; exact hy.2 (hN hc)
  have h2 := Measure.ae_ae_of_ae_compProd h1
  refine ⟨κ ∘ₖ τ, inferInstance, h2.mono fun z hz => ?_, ?_⟩
  · refine Measure.ext fun s hs' => ?_
    rw [Kernel.comp_apply' _ _ _ hs', lintegral_congr_ae (hz.mono fun w hw => show κ w s = G z s by rw [hw.2, hw.1]), lintegral_const, measure_univ, mul_one]
  · refine Measure.ext_of_lintegral _ fun f hf => ?_
    have m1 : Measurable fun y : W × Y => (g y.1,y.2) := (hg.comp measurable_fst).prodMk measurable_snd
    have m2 : Measurable fun q : Z × W => ∫⁻ y, f (q.1,y) ∂κ q.2 :=
      Measurable.lintegral_kernel_prod_right (κ := κ.comap Prod.snd measurable_snd) (f := fun (q : Z × W) y => f (q.1,y)) (by fun_prop)
    rw [lintegral_map hf m1, Measure.lintegral_compProd (f := fun y : W × Y => f (g y.1,y.2)) (hf.comp m1), Measure.lintegral_compProd hf]
    have e1 : ∫⁻ w, ∫⁻ y, f (g w,y) ∂κ w ∂μ = ∫⁻ q, ∫⁻ y, f (q.1,y) ∂κ q.2 ∂μ.map (fun w => (g w,id w)) := (lintegral_map m2 mg).symm
    refine e1.trans ?_
    rw [hτ, Measure.lintegral_compProd m2]
    exact lintegral_congr fun z => (Kernel.lintegral_comp _ _ _ (hf.comp measurable_prodMk_left)).symm

/-- What holds at g w for almost every w holds for almost every value, without measurability. -/
theorem ae_down [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Z] {μ : Measure W} {g : W → Z} (hg : Measurable g)
    (hs : SigmaFinite (μ.map g)) {P : Z → Prop} (h : ∀ᵐ w ∂μ, P (g w)) : ∀ᵐ z ∂μ.map g, P z := by
  obtain ⟨τ, iτ, hτ⟩ := P206.exists_record_kernel μ g id hg aemeasurable_id
  obtain ⟨N, hN, mN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have k : ∀ᵐ y ∂μ.map g ⊗ₘ τ, g y.2 = y.1 ∧ y.2 ∉ N := by
    rw [← hτ]
    refine (ae_map_iff (hg.prodMk measurable_id).aemeasurable ((measurableSet_eq_fun (hg.comp measurable_snd) measurable_fst).inter (measurable_snd mN.compl))).2 ?_
    exact (measure_eq_zero_iff_ae_notMem.1 h0).mono fun w hw => ⟨rfl, hw⟩
  refine (Measure.ae_ae_of_ae_compProd k).mono fun z hz => ?_
  obtain ⟨w, h1, h2⟩ := hz.exists
  rw [← show g w = z from h1]
  by_contra hc; exact h2 (hN hc)

/-- Law of a pair over two indices. -/
theorem pi_bool {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A] {M : Measure Ω} {μ : Bool → Measure A} [∀ b, SigmaFinite (μ b)] {f : Ω → Bool → A}
    (hf : Measurable f) (h : M.map (fun x => (f x false,f x true)) = (μ false).prod (μ true)) : M.map f = Measure.pi μ := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  have m : Measurable fun x => (f x false,f x true) := ((measurable_pi_apply _).comp hf).prodMk ((measurable_pi_apply _).comp hf)
  have e := congrArg (fun ν : Measure (A × A) => ν (s false ×ˢ s true)) h
  rw [Measure.map_apply m ((hs _).prod (hs _)), Measure.prod_prod] at e
  rw [Measure.map_apply hf (MeasurableSet.univ_pi hs), Fintype.prod_bool, mul_comm, ← e]
  congr 1; ext x
  simp only [mem_preimage, Set.mem_pi, mem_univ, true_imp_iff, Bool.forall_bool, mem_prod]

/-- The two indices may be exchanged. -/
theorem pi_swap {A : Type} [MeasurableSpace A] (μ : Bool → Measure A) [∀ b, SigmaFinite (μ b)] (c : Bool) :
    (Measure.pi μ).map (fun (x : Bool → A) b => x (xor c b)) = Measure.pi fun b => μ (xor c b) := by
  have m : Measurable fun (x : Bool → A) (b : Bool) => x (xor c b) := measurable_pi_iff.2 fun b => measurable_pi_apply _
  refine (Measure.pi_eq fun s hs => ?_).symm
  have e : (fun (x : Bool → A) b => x (xor c b)) ⁻¹' univ.pi s = univ.pi fun b => s (xor c b) := by
    ext x; cases c <;> simp [and_comm]
  rw [Measure.map_apply m (MeasurableSet.univ_pi hs), e, Measure.pi_pi]
  cases c <;> simp [mul_comm]

/-- **Loop and bit, then a field which reads the loop only**: if the bit is fair, it is independent of both. -/
theorem coin_split [StandardBorelSpace Z] {ζ : Measure (Z × Bool)} [SFinite ζ] {c : Measure Bool} [IsProbabilityMeasure c]
    (hc : c = (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true) (hν : ζ.map (fun p => (p.1,!p.2)) = ζ)
    (η : Kernel Z Y) [IsMarkovKernel η] {f : (Z × Bool) × Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂ζ ⊗ₘ η.comap Prod.fst measurable_fst = ∫⁻ z, ∫⁻ b, ∫⁻ y, f ((z,b),y) ∂η z ∂c ∂ζ.map Prod.fst := by
  have m : Measurable fun q : Z × Bool => ∫⁻ y, f (q,y) ∂η q.1 :=
    Measurable.lintegral_kernel_prod_right (κ := η.comap Prod.fst measurable_fst) (f := fun (q : Z × Bool) y => f (q,y)) hf
  rw [Measure.lintegral_compProd hf]
  show ∫⁻ q, ∫⁻ y, f (q,y) ∂η q.1 ∂ζ = _
  conv_lhs => rw [fair_split hν hc]
  exact lintegral_prod _ m.aemeasurable

end CriticalFK.P1963
#print axioms CriticalFK.P1963.descend
#print axioms CriticalFK.P1963.coin_split
