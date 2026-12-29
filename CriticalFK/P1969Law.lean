import CriticalFK.P599Kernel
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.CompProdEqIff

/-! P1969: conditional drawing, without geometry. On a space Y a pair (A,V) is seen, V independent of A. A core q shows a part `d q` which is a function δ
of A, and V = `h q`. Draw q over Y from its conditional law given (d q,h q). Then a variable X which is a function of A and of `l V`, and which knows
`(δ A,l V)`, is drawn, given q, by the conditional law of X given `(δ A,l V)`. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ProbabilityTheory
namespace CriticalFK.P1969

/-- A Borel map which is injective on a Borel set has a Borel inverse there. -/
theorem exists_inverse {X W : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MeasurableSpace W] [StandardBorelSpace W]
    {f : X → W} (mf : Measurable f) {S : Set X} (hS : MeasurableSet S) (h : InjOn f S) : ∃ R : W → X, Measurable R ∧ ∀ x ∈ S, R (f x) = x := by
  have := hS.standardBorel
  have k : MeasurableEmbedding fun x : S => f x := (mf.comp measurable_subtype_coe).measurableEmbedding (injOn_iff_injective.1 h)
  obtain ⟨R,mR,hR⟩ := k.exists_measurable_extend (g := fun x : S => (x : X)) measurable_subtype_coe fun _ => inferInstance
  exact ⟨R,mR,fun x hx => congrFun hR ⟨x,hx⟩⟩

variable {Q D H A L X Y T : Type*} [MeasurableSpace Q] [StandardBorelSpace Q] [MeasurableSpace D] [StandardBorelSpace D] [MeasurableSpace H]
  [StandardBorelSpace H] [MeasurableSpace A] [StandardBorelSpace A] [MeasurableSpace L] [StandardBorelSpace L] [MeasurableSpace X]
  [StandardBorelSpace X] [MeasurableSpace Y] [MeasurableSpace T]

/-- The data. -/
structure Drawing (lam : Measure Q) (d : Q → D) (h : Q → H) (μ : Measure Y) (δ : Y → D) (V : Y → H) (γ : Kernel (D × H) Q) : Prop where
  core : IsProbabilityMeasure lam
  base : IsProbabilityMeasure μ
  markov : IsMarkovKernel γ
  md : Measurable d
  mh : Measurable h
  mδ : Measurable δ
  mV : Measurable V
  same : μ.map (fun y => (δ y,V y)) = lam.map fun q => (d q,h q)
  cond : lam.map (fun q => (d q,h q)) ⊗ₘ γ = lam.map fun q => ((d q,h q),q)

namespace Drawing
variable {lam : Measure Q} {d : Q → D} {h : Q → H} {μ : Measure Y} {δ : Y → D} {V : Y → H} {γ : Kernel (D × H) Q}

/-- The core is drawn over Y. -/
def joint (μ : Measure Y) (γ : Kernel (D × H) Q) {δ : Y → D} {V : Y → H} (mδ : Measurable δ) (mV : Measurable V) : Measure (Y × Q) :=
  μ ⊗ₘ γ.comap (fun y => (δ y,V y)) (mδ.prodMk mV)

variable (w : Drawing lam d h μ δ V γ)
include w

theorem joint_prob : IsProbabilityMeasure (joint μ γ w.mδ w.mV) := by
  have := w.base; have := w.markov
  unfold joint; infer_instance

theorem joint_fst : (joint μ γ w.mδ w.mV).map Prod.fst = μ := by
  have := w.base; have := w.markov
  exact Measure.fst_compProd _ _

theorem joint_lintegral {f : Y × Q → ℝ≥0∞} (hf : Measurable f) : ∫⁻ o, f o ∂joint μ γ w.mδ w.mV = ∫⁻ y, ∫⁻ q, f (y,q) ∂γ (δ y,V y) ∂μ := by
  have := w.base; have := w.markov
  exact Measure.lintegral_compProd hf

/-- Parts and core. -/
theorem joint_core : (joint μ γ w.mδ w.mV).map (fun o => ((δ o.1,V o.1),o.2)) = lam.map fun q => ((d q,h q),q) := by
  have := w.base; have := w.markov
  have k := P599.map_compProd_pull μ (γ.comap (fun y => (δ y,V y)) (w.mδ.prodMk w.mV)) γ (w.mδ.prodMk w.mV).aemeasurable (ae_of_all _ fun _ => rfl)
  exact k.trans (by rw [w.same, w.cond])

/-- **The core shows what is seen over Y.** -/
theorem joint_shows : ∀ᵐ o ∂joint μ γ w.mδ w.mV, d o.2 = δ o.1 ∧ h o.2 = V o.1 := by
  have m : Measurable fun o : Y × Q => ((δ o.1,V o.1),o.2) :=
    ((w.mδ.comp measurable_fst).prodMk (w.mV.comp measurable_fst)).prodMk measurable_snd
  have mS : MeasurableSet {v : (D × H) × Q | v.1 = (d v.2,h v.2)} :=
    measurableSet_eq_fun measurable_fst ((w.md.comp measurable_snd).prodMk (w.mh.comp measurable_snd))
  have k : ∀ᵐ v ∂(joint μ γ w.mδ w.mV).map (fun o => ((δ o.1,V o.1),o.2)), v.1 = (d v.2,h v.2) := by
    rw [w.joint_core]
    exact (ae_map_iff ((w.md.prodMk w.mh).prodMk measurable_id).aemeasurable mS).2 (ae_of_all _ fun _ => rfl)
  exact (ae_of_ae_map m.aemeasurable k).mono fun o ho => ⟨(congrArg Prod.fst ho).symm,(congrArg Prod.snd ho).symm⟩

/-- The core has its law. -/
theorem joint_snd : (joint μ γ w.mδ w.mV).map Prod.snd = lam := by
  have m : Measurable fun o : Y × Q => ((δ o.1,V o.1),o.2) :=
    ((w.mδ.comp measurable_fst).prodMk (w.mV.comp measurable_fst)).prodMk measurable_snd
  have k := congrArg (Measure.map Prod.snd) w.joint_core
  rw [Measure.map_map measurable_snd m] at k
  exact k.trans ((Measure.map_map measurable_snd ((w.md.prodMk w.mh).prodMk measurable_id)).trans Measure.map_id)

/-- **A part of the core which is independent of the shown one is independent of Y.** -/
theorem joint_free {t : Q → T} (mt : Measurable t) {τ : Measure T} [IsProbabilityMeasure τ]
    (ht : lam.map (fun q => ((d q,h q),t q)) = (lam.map fun q => (d q,h q)).prod τ) :
    (joint μ γ w.mδ w.mV).map (fun o => (o.1,t o.2)) = μ.prod τ := by
  have := w.base; have := w.markov; have := w.core
  have mp : Measurable fun q => (d q,h q) := w.md.prodMk w.mh
  have pp : IsProbabilityMeasure (lam.map fun q => (d q,h q)) := (Measure.isProbabilityMeasure_map_iff mp.aemeasurable).2 inferInstance
  have := w.joint_prob
  have mo : Measurable fun o : Y × Q => (o.1,t o.2) := measurable_fst.prodMk (mt.comp measurable_snd)
  have po : IsProbabilityMeasure ((joint μ γ w.mδ w.mV).map fun o => (o.1,t o.2)) := (Measure.isProbabilityMeasure_map_iff mo.aemeasurable).2 inferInstance
  refine Measure.ext_prod fun {B C} hB hC => ?_
  have mC : Measurable fun x => γ x (t ⁻¹' C) := Kernel.measurable_coe γ (mt hC)
  -- the conditional chance of t is constant
  have key : (fun x => γ x (t ⁻¹' C)) =ᵐ[lam.map fun q => (d q,h q)] fun _ => τ C := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite mC measurable_const fun S hS _ => ?_
    rw [setLIntegral_const, mul_comm, ← Measure.prod_prod, ← ht, Measure.map_apply (mp.prodMk mt) (hS.prod hC)]
    have e := congrArg (fun ν : Measure ((D × H) × Q) => ν (S ×ˢ (t ⁻¹' C))) w.cond
    change (_ ⊗ₘ γ) _ = Measure.map _ _ _ at e
    have mi : Measurable fun q => ((d q,h q),q) := mp.prodMk measurable_id
    rw [Measure.compProd_apply_prod hS (mt hC), Measure.map_apply mi (hS.prod (mt hC))] at e
    exact e
  rw [← w.same] at key
  have k2 := ae_of_ae_map (w.mδ.prodMk w.mV).aemeasurable key
  rw [Measure.map_apply mo (hB.prod hC), Measure.prod_prod]
  have e : (fun o : Y × Q => (o.1,t o.2)) ⁻¹' (B ×ˢ C) = B ×ˢ (t ⁻¹' C) := rfl
  rw [e]
  unfold joint
  rw [Measure.compProd_apply_prod hB (mt hC)]
  refine (lintegral_congr_ae (ae_restrict_of_ae k2)).trans ?_
  rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]

/-- **Given the core, A is drawn from the shown part `d q`.** -/
theorem joint_draw [Nonempty A] {a : Y → A} [IsFiniteMeasure (μ.map a)] (ma : Measurable a) {δ' : A → D} (mδ' : Measurable δ') (hδ : ∀ y, δ y = δ' (a y)) {ν : Measure H} [IsProbabilityMeasure ν]
    (hi : μ.map (fun y => (a y,V y)) = (μ.map a).prod ν) (hj : lam.map (fun q => (d q,h q)) = (lam.map d).prod ν) :
    (joint μ γ w.mδ w.mV).map (fun o => (o.2,a o.1)) = lam ⊗ₘ (condDistrib id δ' (μ.map a)).comap d w.md := by
  have := w.base; have := w.markov; have := w.core
  have pa : IsProbabilityMeasure (μ.map a) := (Measure.isProbabilityMeasure_map_iff ma.aemeasurable).2 inferInstance
  have pd : IsProbabilityMeasure (lam.map d) := (Measure.isProbabilityMeasure_map_iff w.md.aemeasurable).2 inferInstance
  let κ := condDistrib id δ' (μ.map a)
  have eD : (μ.map a).map δ' = lam.map d := by
    have k := congrArg (Measure.map Prod.fst) w.same
    rw [Measure.map_map measurable_fst (w.mδ.prodMk w.mV), Measure.map_map measurable_fst (w.md.prodMk w.mh)] at k
    rw [Measure.map_map mδ' ma]
    exact (congrArg (fun f => μ.map f) (funext fun y => (hδ y).symm)).trans k
  have hκ : lam.map d ⊗ₘ κ = (μ.map a).map fun x => (δ' x,x) := by
    rw [← eD]; exact compProd_map_condDistrib mδ'.aemeasurable aemeasurable_id
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have m0 : Measurable fun o : Y × Q => (o.2,a o.1) := measurable_snd.prodMk (ma.comp measurable_fst)
  have m0' : Measurable fun o : Y × Q => f (o.2,a o.1) := hf.comp m0
  rw [lintegral_map hf m0, w.joint_lintegral m0', Measure.lintegral_compProd hf]
  -- left side: integrals over A, V, q
  have g0 : Measurable fun p : (A × H) × Q => f (p.2,p.1.1) := by fun_prop
  have g1 : Measurable fun p : A × H => ∫⁻ q, f (q,p.1) ∂γ (δ' p.1,p.2) :=
    g0.lintegral_kernel_prod_right' (κ := γ.comap (fun p : A × H => (δ' p.1,p.2)) (by fun_prop))
  have g2 : Measurable fun p : (D × A) × H => ∫⁻ q, f (q,p.1.2) ∂γ (p.1.1,p.2) :=
    (by fun_prop : Measurable fun p : ((D × A) × H) × Q => f (p.2,p.1.1.2)).lintegral_kernel_prod_right'
      (κ := γ.comap (fun p : (D × A) × H => (p.1.1,p.2)) (by fun_prop))
  have g3 : Measurable fun p : D × A => ∫⁻ v, ∫⁻ q, f (q,p.2) ∂γ (p.1,v) ∂ν := g2.lintegral_prod_right'
  have e1 : ∫⁻ y, ∫⁻ q, f (q,a y) ∂γ (δ y,V y) ∂μ = ∫⁻ x, ∫⁻ v, ∫⁻ q, f (q,x) ∂γ (δ' x,v) ∂ν ∂μ.map a := by
    have k := lintegral_map (μ := μ) g1 (ma.prodMk w.mV)
    rw [hi, lintegral_prod _ g1.aemeasurable] at k
    simp only [hδ]
    exact k.symm
  have e2 : ∫⁻ x, ∫⁻ v, ∫⁻ q, f (q,x) ∂γ (δ' x,v) ∂ν ∂μ.map a = ∫⁻ x, ∫⁻ b, ∫⁻ v, ∫⁻ q, f (q,b) ∂γ (x,v) ∂ν ∂κ x ∂lam.map d := by
    have k := lintegral_map (μ := μ.map a) g3 (mδ'.prodMk measurable_id)
    rw [show (μ.map a).map (fun x => (δ' x,id x)) = _ from hκ.symm, Measure.lintegral_compProd g3] at k
    exact k.symm
  -- exchange
  have r1 : Measurable fun p : D × Q => ∫⁻ b, f (p.2,b) ∂κ p.1 :=
    (by fun_prop : Measurable fun p : (D × Q) × A => f (p.1.2,p.2)).lintegral_kernel_prod_right' (κ := κ.comap Prod.fst measurable_fst)
  have r2 : Measurable fun p : (D × H) × Q => ∫⁻ b, f (p.2,b) ∂κ p.1.1 := r1.comp (by fun_prop : Measurable fun p : (D × H) × Q => (p.1.1,p.2))
  have r3 : Measurable fun p : D × H => ∫⁻ q, ∫⁻ b, f (q,b) ∂κ p.1 ∂γ p := r2.lintegral_kernel_prod_right'
  have e3 : ∀ x, ∫⁻ b, ∫⁻ v, ∫⁻ q, f (q,b) ∂γ (x,v) ∂ν ∂κ x = ∫⁻ v, ∫⁻ q, ∫⁻ b, f (q,b) ∂κ x ∂γ (x,v) ∂ν := fun x => by
    rw [lintegral_lintegral_swap (f := fun b v => ∫⁻ q, f (q,b) ∂γ (x,v))
      (g2.comp (by fun_prop : Measurable fun p : A × H => ((x,p.1),p.2))).aemeasurable]
    exact lintegral_congr fun v => lintegral_lintegral_swap (f := fun b q => f (q,b)) (by fun_prop)
  have e4 : ∫⁻ x, ∫⁻ v, ∫⁻ q, ∫⁻ b, f (q,b) ∂κ x ∂γ (x,v) ∂ν ∂lam.map d = ∫⁻ q, ∫⁻ b, f (q,b) ∂κ (d q) ∂lam := by
    have k := lintegral_map (μ := lam) r2 ((w.md.prodMk w.mh).prodMk measurable_id)
    rw [show lam.map (fun q => ((d q,h q),id q)) = _ from w.cond.symm, Measure.lintegral_compProd r2, hj, lintegral_prod _ r3.aemeasurable] at k
    exact k
  change ∫⁻ y, ∫⁻ q, f (q,a y) ∂γ (δ y,V y) ∂μ = _
  rw [e1, e2, lintegral_congr e3, e4]
  rfl

/-- **The law of core and X.** -/
theorem joint_law [Nonempty A] [Nonempty X] {a : Y → A} (ma : Measurable a) {δ' : A → D} (mδ' : Measurable δ') (hδ : ∀ y, δ y = δ' (a y))
    {ν : Measure H} [IsProbabilityMeasure ν] (hi : μ.map (fun y => (a y,V y)) = (μ.map a).prod ν)
    (hj : lam.map (fun q => (d q,h q)) = (lam.map d).prod ν) {l : H → L} (ml : Measurable l) {x : Y → X} (mx : Measurable x)
    {R : A × L → X} (mR : Measurable R) (hR : ∀ᵐ y ∂μ, x y = R (a y,l (V y))) {pr : X → D × L} (mp : Measurable pr)
    (hp : ∀ᵐ y ∂μ, pr (x y) = (δ y,l (V y))) {κ : Kernel (D × L) X} [IsMarkovKernel κ]
    (hκ : (μ.map fun y => (δ y,l (V y))) ⊗ₘ κ = (μ.map x).map fun v => (pr v,v)) :
    (joint μ γ w.mδ w.mV).map (fun o => (o.2,x o.1)) = lam ⊗ₘ κ.comap (fun q => (d q,l (h q))) (w.md.prodMk (ml.comp w.mh)) := by
  have := w.base; have := w.markov; have := w.core; have := w.joint_prob
  have pa : IsProbabilityMeasure (μ.map a) := (Measure.isProbabilityMeasure_map_iff ma.aemeasurable).2 inferInstance
  let e : Q → D × L := fun q => (d q,l (h q))
  have me : Measurable e := w.md.prodMk (ml.comp w.mh)
  let η : Kernel (D × L) X := (Kernel.id ×ₖ (condDistrib id δ' (μ.map a)).comap Prod.fst measurable_fst).map fun p : (D × L) × A => R (p.2,p.1.2)
  have mg : Measurable fun p : (D × L) × A => R (p.2,p.1.2) := mR.comp (by fun_prop)
  have hη : IsMarkovKernel η := Kernel.IsMarkovKernel.map _ mg
  have eη : ∀ q, η (e q) = (condDistrib id δ' (μ.map a) (d q)).map fun b => R (b,l (h q)) := fun q => by
    change ((Kernel.id ×ₖ (condDistrib id δ' (μ.map a)).comap Prod.fst measurable_fst).map _) (e q) = _
    rw [Kernel.map_apply _ mg, Kernel.prod_apply, Kernel.id_apply, Kernel.comap_apply, Measure.dirac_prod, Measure.map_map mg measurable_prodMk_left]
    rfl
  have mU : Measurable fun o : Y × Q => (o.2,x o.1) := measurable_snd.prodMk (mx.comp measurable_fst)
  have mb : Measurable fun o : Y × Q => (o.2,a o.1) := measurable_snd.prodMk (ma.comp measurable_fst)
  have mG : Measurable fun v : Q × A => (v.1,R (v.2,l (h v.1))) :=
    measurable_fst.prodMk (mR.comp (measurable_snd.prodMk (ml.comp (w.mh.comp measurable_fst))))
  have afst : ∀ {p : Y → Prop}, (∀ᵐ y ∂μ, p y) → ∀ᵐ o ∂joint μ γ w.mδ w.mV, p o.1 := fun k => by
    rw [← w.joint_fst] at k; exact ae_of_ae_map measurable_fst.aemeasurable k
  have hs := w.joint_shows
  have s1 : (joint μ γ w.mδ w.mV).map (fun o => (o.2,x o.1)) = lam ⊗ₘ η.comap e me := by
    have k1 : (joint μ γ w.mδ w.mV).map (fun o => (o.2,x o.1)) =
        ((joint μ γ w.mδ w.mV).map fun o => (o.2,a o.1)).map fun v => (v.1,R (v.2,l (h v.1))) := by
      rw [Measure.map_map mG mb]
      refine Measure.map_congr ?_
      filter_upwards [hs, afst hR] with o h1 h2
      simp only [Function.comp, h2, h1.2]
    rw [k1, w.joint_draw ma mδ' hδ hi hj]
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have mG' : Measurable fun v : Q × A => f (v.1,R (v.2,l (h v.1))) := hf.comp mG
    rw [lintegral_map hf mG, Measure.lintegral_compProd mG', Measure.lintegral_compProd hf]
    refine lintegral_congr fun q => ?_
    have n1 : Measurable fun v : X => f (q,v) := hf.comp measurable_prodMk_left
    have n2 : Measurable fun b : A => R (b,l (h q)) := mR.comp measurable_prodMk_right
    rw [Kernel.comap_apply, Kernel.comap_apply, eη]
    exact (lintegral_map n1 n2).symm
  -- two disintegrations of one law
  have el : lam.map e = μ.map fun y => (δ y,l (V y)) := by
    have m2 : Measurable fun v : D × H => (v.1,l v.2) := measurable_fst.prodMk (ml.comp measurable_snd)
    have k := congrArg (Measure.map fun v : D × H => (v.1,l v.2)) w.same
    rw [Measure.map_map m2 (w.mδ.prodMk w.mV), Measure.map_map m2 (w.md.prodMk w.mh)] at k
    exact k.symm
  have pe : IsProbabilityMeasure (lam.map e) := (Measure.isProbabilityMeasure_map_iff me.aemeasurable).2 inferInstance
  have s2 : lam.map e ⊗ₘ η = lam.map e ⊗ₘ κ := by
    have k1 : (lam ⊗ₘ η.comap e me).map (fun s => (e s.1,s.2)) = lam.map e ⊗ₘ η :=
      P599.map_compProd_pull lam (η.comap e me) η me.aemeasurable (ae_of_all _ fun _ => rfl)
    have m3 : Measurable fun s : Q × X => (e s.1,s.2) := (me.comp measurable_fst).prodMk measurable_snd
    have mi : Measurable fun v : X => (pr v,v) := mp.prodMk measurable_id
    rw [← k1, ← s1, Measure.map_map m3 mU, el, hκ, Measure.map_map mi mx]
    have k2 : (joint μ γ w.mδ w.mV).map (fun o => (pr (x o.1),x o.1)) = μ.map fun y => (pr (x y),x y) := by
      conv_rhs => rw [← w.joint_fst]
      exact (Measure.map_map ((mp.comp mx).prodMk mx) measurable_fst).symm
    refine Eq.trans ?_ k2
    refine Measure.map_congr ?_
    filter_upwards [hs, afst hp] with o h1 h2
    simp only [Function.comp, h2, e, h1.1, h1.2]
  have s3 : η =ᵐ[lam.map e] κ := Kernel.ae_eq_of_compProd_eq s2
  have s4 : ∀ᵐ q ∂lam, η (e q) = κ (e q) := ae_of_ae_map me.aemeasurable s3
  rw [s1]
  exact Measure.compProd_congr s4

end Drawing
end CriticalFK.P1969
#print axioms CriticalFK.P1969.Drawing.joint_law
#print axioms CriticalFK.P1969.Drawing.joint_free
