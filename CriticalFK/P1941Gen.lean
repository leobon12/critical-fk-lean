import CriticalFK.P485Noise
import CriticalFK.P191Couple
import CriticalFK.P1854Relabel
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! P1941, general lemmas on families of independent draws: `family` (one generation: every member asks a question to the past, draws its own noise, and gives a
known part and a fresh part), `fibre_law` (the hypothesis of `family` for almost every question), `family_cond` (the noise given a function of it). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical unitInterval
namespace CriticalFK.P1941.Gen

/-- Two families, read as one family of pairs; the first one has different laws. -/
theorem zip_law {ι A B : Type} [MeasurableSpace A] [MeasurableSpace B] (α : ι → Measure A) (β : Measure B) [∀ i, IsProbabilityMeasure (α i)]
    [IsProbabilityMeasure β] : MeasurePreserving (fun z : (ι → A) × (ι → B) => fun n => (z.1 n, z.2 n))
      ((Measure.infinitePi α).prod (Measure.infinitePi fun _ : ι => β)) (Measure.infinitePi fun n => (α n).prod β) := by
  have hm : Measurable fun z : (ι → A) × (ι → B) => fun n => (z.1 n, z.2 n) := by fun_prop
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  have mbox : MeasurableSet (Set.pi (s : Set ι) t) := MeasurableSet.pi (Finset.countable_toSet s) fun l _ => ht l
  rw [Measure.map_apply hm mbox, Measure.prod_apply (hm mbox)]
  have mb : ∀ n, Measurable fun a : A => β (Prod.mk a ⁻¹' t n) := fun n => measurable_measure_prodMk_left (ht n)
  have e : ∀ x : ι → A, (Measure.infinitePi fun _ : ι => β)
      (Prod.mk x ⁻¹' ((fun z : (ι → A) × (ι → B) => fun n => (z.1 n, z.2 n)) ⁻¹' Set.pi (s : Set ι) t)) =
      ∏ n ∈ s, β (Prod.mk (x n) ⁻¹' t n) := fun x =>
    Measure.infinitePi_pi (μ := fun _ : ι => β) (t := fun n => Prod.mk (x n) ⁻¹' t n)
      fun n _ => measurable_prodMk_left (ht n)
  simp_rw [e]
  have hi : iIndepFun (fun (n : ι) (x : ι → A) => β (Prod.mk (x n) ⁻¹' t n)) (Measure.infinitePi α) :=
    iIndepFun_infinitePi (P := α) (X := fun n a => β (Prod.mk a ⁻¹' t n)) fun n => mb n
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun s _ hi fun n => (mb n).comp (measurable_pi_apply n)]
  refine Finset.prod_congr rfl fun n _ => ?_
  rw [Measure.prod_apply (ht n)]
  have h2 := lintegral_map (μ := Measure.infinitePi α) (mb n) (measurable_pi_apply n)
  rw [Measure.infinitePi_map_eval] at h2
  exact h2.symm

/-- Independent draws, each with a fresh part. -/
theorem pairs_law {ι N Y Z : Type} [MeasurableSpace N] [MeasurableSpace Y] [MeasurableSpace Z] {ν : Measure N} [IsProbabilityMeasure ν]
    {π : Measure Z} [IsProbabilityMeasure π] {A : ι → N → Y} {B : ι → N → Z} (mA : ∀ a, Measurable (A a)) (mB : ∀ a, Measurable (B a))
    (h : ∀ a, ν.map (fun n => (A a n, B a n)) = (ν.map (A a)).prod π) :
    (Measure.infinitePi fun _ : ι => ν).map (fun n => (fun a => A a (n a), fun a => B a (n a))) =
      ((Measure.infinitePi fun _ : ι => ν).map fun n a => A a (n a)).prod (Measure.infinitePi fun _ : ι => π) := by
  have pA : ∀ a, IsProbabilityMeasure (ν.map (A a)) := fun a => (Measure.isProbabilityMeasure_map_iff (mA a).aemeasurable).2 inferInstance
  have h1 := Measure.infinitePi_map_pi (μ := fun _ : ι => ν) (f := fun a n => (A a n, B a n)) fun a => (mA a).prodMk (mB a)
  have h2 := Measure.infinitePi_map_pi (μ := fun _ : ι => ν) (f := A) mA
  have hz := zip_law (fun a => ν.map (A a)) π
  have hc : (fun a => ν.map fun n => (A a n, B a n)) = fun a => (ν.map (A a)).prod π := funext h
  rw [hc, ← hz.map_eq] at h1
  have mu : Measurable fun z : ι → Y × Z => ((fun a => (z a).1, fun a => (z a).2) : (ι → Y) × (ι → Z)) := by fun_prop
  have mP : Measurable fun (n : ι → N) (a : ι) => (A a (n a), B a (n a)) :=
    measurable_pi_iff.2 fun a => ((mA a).prodMk (mB a)).comp (measurable_pi_apply a)
  have h3 := congrArg (Measure.map fun z : ι → Y × Z => ((fun a => (z a).1, fun a => (z a).2) : (ι → Y) × (ι → Z))) h1
  rw [Measure.map_map mu mP, Measure.map_map mu hz.measurable] at h3
  rw [h2]
  exact h3.trans Measure.map_id

/-- **One generation.** -/
theorem family {ι R Q N Y Z : Type} [Countable ι] [MeasurableSpace R] [MeasurableSpace Q] [MeasurableSpace N] [MeasurableSpace Y] [MeasurableSpace Z]
    {ρ : Measure R} [IsProbabilityMeasure ρ] {ν : Measure N} [IsProbabilityMeasure ν] {π : Measure Z} [IsProbabilityMeasure π]
    {X : ι → R → Q} (mX : ∀ a, Measurable (X a)) {A : Q × N → Y} {B : Q × N → Z} (mA : Measurable A) (mB : Measurable B)
    (h : ∀ a, ∀ᵐ r ∂ρ, ν.map (fun n => (A (X a r, n), B (X a r, n))) = (ν.map fun n => A (X a r, n)).prod π) :
    (ρ.prod (Measure.infinitePi fun _ : ι => ν)).map (fun z => ((z.1, fun a => A (X a z.1, z.2 a)), fun a => B (X a z.1, z.2 a))) =
      ((ρ.prod (Measure.infinitePi fun _ : ι => ν)).map fun z => (z.1, fun a => A (X a z.1, z.2 a))).prod (Measure.infinitePi fun _ : ι => π) := by
  have mq : ∀ a, Measurable fun z : R × (ι → N) => (X a z.1, z.2 a) := fun a =>
    ((mX a).comp measurable_fst).prodMk ((measurable_pi_apply a).comp measurable_snd)
  have m1 : Measurable fun z : R × (ι → N) => (z.1, fun a => A (X a z.1, z.2 a)) :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun a => mA.comp (mq a))
  have m2 : Measurable fun z : R × (ι → N) => fun a => B (X a z.1, z.2 a) := measurable_pi_iff.2 fun a => mB.comp (mq a)
  symm
  refine Measure.prod_eq fun E D mE mD => ?_
  rw [Measure.map_apply (m1.prodMk m2) (mE.prod mD), Measure.map_apply m1 mE, Measure.prod_apply ((m1.prodMk m2) (mE.prod mD)), Measure.prod_apply (m1 mE),
    ← lintegral_mul_const _ (measurable_measure_prodMk_left (m1 mE))]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_all_iff.2 h] with r hr
  have k := pairs_law (ι := ι) (A := fun a n => A (X a r, n)) (B := fun a n => B (X a r, n)) (fun a => mA.comp measurable_prodMk_left)
    (fun a => mB.comp measurable_prodMk_left) hr
  have n1 : Measurable fun (n : ι → N) (a : ι) => A (X a r, n a) := measurable_pi_iff.2 fun a => (mA.comp measurable_prodMk_left).comp (measurable_pi_apply a)
  have n2 : Measurable fun (n : ι → N) (a : ι) => B (X a r, n a) := measurable_pi_iff.2 fun a => (mB.comp measurable_prodMk_left).comp (measurable_pi_apply a)
  have mEr : MeasurableSet (Prod.mk r ⁻¹' E) := measurable_prodMk_left mE
  have k2 := congrArg (fun m => m ((Prod.mk r ⁻¹' E) ×ˢ D)) k
  simp only at k2
  rw [Measure.map_apply (n1.prodMk n2) (mEr.prod mD), Measure.prod_prod, Measure.map_apply n1 mEr] at k2
  exact k2

/-- **A fresh part is fresh for almost every question.** -/
theorem fibre_law {Q N Y Z : Type} [MeasurableSpace Q] [MeasurableSpace N] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace.CountablyGenerated Y]
    [MeasurableSpace.CountablyGenerated Z] {m : Measure Q} [IsProbabilityMeasure m] {ν : Measure N} [IsProbabilityMeasure ν] {π : Measure Z}
    [IsProbabilityMeasure π] {A : Q × N → Y} {B : Q × N → Z} (mA : Measurable A) (mB : Measurable B)
    (h : (m.prod ν).map (fun z => ((z.1, A z), B z)) = ((m.prod ν).map fun z => (z.1, A z)).prod π) :
    ∀ᵐ q ∂m, ν.map (fun n => (A (q, n), B (q, n))) = (ν.map fun n => A (q, n)).prod π := by
  let κ0 : ∀ {W : Type} [MeasurableSpace W] (H : Q × N → W), Measurable H → Kernel Q W := fun H mH => ⟨fun q => ν.map fun n => H (q, n), by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have e : (fun q => (ν.map fun n => H (q, n)) s) = fun q => ν (Prod.mk q ⁻¹' (H ⁻¹' s)) :=
      funext fun q => Measure.map_apply (mH.comp measurable_prodMk_left) hs
    rw [e]; exact measurable_measure_prodMk_left (mH hs)⟩
  have p0 : ∀ {W : Type} [MeasurableSpace W] (H : Q × N → W) (mH : Measurable H), IsMarkovKernel (κ0 H mH) := fun H mH =>
    ⟨fun q => (Measure.isProbabilityMeasure_map_iff (mH.comp measurable_prodMk_left).aemeasurable).2 inferInstance⟩
  have mAB : Measurable fun z => (A z, B z) := mA.prodMk mB
  have i1 := p0 _ mAB
  have i2 := p0 _ mA
  let κ2 : Kernel Q (Y × Z) := (κ0 A mA) ×ₖ (Kernel.const Q π)
  have key : m ⊗ₘ (κ0 _ mAB) = m ⊗ₘ κ2 := by
    refine Measure.ext_prod₃ fun {s t u} hs ht hu => ?_
    rw [Measure.compProd_apply_prod hs (ht.prod hu), Measure.compProd_apply_prod hs (ht.prod hu)]
    have e1 : ∀ q, κ2 q (t ×ˢ u) = ν (Prod.mk q ⁻¹' (A ⁻¹' t)) * π u := fun q => by
      show ((κ0 A mA) ×ₖ (Kernel.const Q π)) q (t ×ˢ u) = _
      rw [Kernel.prod_apply, Measure.prod_prod, Kernel.const_apply]
      congr 1
      exact Measure.map_apply (mA.comp measurable_prodMk_left) ht
    have e2 : ∀ q, (κ0 _ mAB) q (t ×ˢ u) = ν (Prod.mk q ⁻¹' ((fun z => (A z, B z)) ⁻¹' (t ×ˢ u))) := fun q =>
      Measure.map_apply (mAB.comp measurable_prodMk_left) (ht.prod hu)
    simp only [e1, e2]
    have h1 := DFunLike.congr_fun h ((s ×ˢ t) ×ˢ u)
    rw [Measure.map_apply ((measurable_fst.prodMk mA).prodMk mB) ((hs.prod ht).prod hu), Measure.prod_prod,
      Measure.map_apply (measurable_fst.prodMk mA) (hs.prod ht)] at h1
    have g1 : (fun z : Q × N => ((z.1, A z), B z)) ⁻¹' ((s ×ˢ t) ×ˢ u) = (s ×ˢ univ) ∩ ((fun z => (A z, B z)) ⁻¹' (t ×ˢ u)) := by
      ext z; simp only [mem_preimage, mem_prod, mem_inter_iff, mem_univ, and_true, and_assoc]
    have g2 : (fun z : Q × N => (z.1, A z)) ⁻¹' (s ×ˢ t) = (s ×ˢ univ) ∩ (A ⁻¹' t) := by
      ext z; simp only [mem_preimage, mem_prod, mem_inter_iff, mem_univ, and_true]
    have g3 : ∀ W : Set (Q × N), MeasurableSet W → (m.prod ν) ((s ×ˢ univ) ∩ W) = ∫⁻ q in s, ν (Prod.mk q ⁻¹' W) ∂m := fun W hW => by
      rw [inter_comm, ← Measure.restrict_apply hW, ← Measure.prod_restrict, Measure.restrict_univ, Measure.prod_apply hW]
    rw [g1, g2, g3 _ (mAB (ht.prod hu)), g3 _ (mA ht)] at h1
    rw [h1, lintegral_mul_const _ (measurable_measure_prodMk_left (mA ht))]
  filter_upwards [Kernel.ae_eq_of_compProd_eq key] with q hq
  have h2 : κ2 q = (ν.map fun n => A (q, n)).prod π := by
    show ((κ0 A mA) ×ₖ (Kernel.const Q π)) q = _
    rw [Kernel.prod_apply, Kernel.const_apply]; rfl
  exact hq.trans h2

/-- A kernel which is drawn with a uniform variable. -/
theorem comp_noise {Q W : Type} [MeasurableSpace Q] [MeasurableSpace W] {m : Measure Q} [IsProbabilityMeasure m] {H : Q → I → W}
    (mH : Measurable (Function.uncurry H)) {κ : Kernel Q W} [IsMarkovKernel κ] (hκ : ∀ q, κ q = (volume : Measure I).map (H q)) :
    m ⊗ₘ κ = (m.prod (volume : Measure I)).map fun z => (z.1, H z.1 z.2) := by
  have mg : Measurable fun z : Q × I => (z.1, H z.1 z.2) := measurable_fst.prodMk mH
  ext s hs
  rw [Measure.map_apply mg hs, Measure.prod_apply (mg hs), Measure.compProd_apply hs]
  refine lintegral_congr fun y => ?_
  have my : Measurable (H y) := mH.comp measurable_prodMk_left
  rw [hκ, Measure.map_apply my (measurable_prodMk_left hs)]
  rfl

/-- g draws the noise again, given the value of L. -/
structure Redraws {N V : Type} [MeasurableSpace N] [MeasurableSpace V] (ν : Measure N) (L : N → V) (g : V → I → N) : Prop where
  read : Measurable L
  meas : Measurable (Function.uncurry g)
  law : ((ν.map L).prod (volume : Measure I)).map (fun z => (z.1, g z.1 z.2)) = ν.map fun n => (L n, n)

/-- **The noise of finitely many members, given the values of L at all members.** -/
theorem family_cond {ι N V : Type} [MeasurableSpace N] [MeasurableSpace V] {ν : Measure N} [IsProbabilityMeasure ν] {L : N → V} {g : V → I → N}
    (hg : Redraws ν L g) {G : (ι → V) → ℝ≥0∞} (mG : Measurable G) (S : Finset ι) {φ : ι → N → ℝ≥0∞} (mφ : ∀ a, Measurable (φ a)) :
    ∫⁻ n, G (fun a => L (n a)) * ∏ a ∈ S, φ a (n a) ∂(Measure.infinitePi fun _ : ι => ν) =
      ∫⁻ n, G (fun a => L (n a)) * ∏ a ∈ S, (∫⁻ u, φ a (g (L (n a)) u) ∂(volume : Measure I)) ∂(Measure.infinitePi fun _ : ι => ν) := by
  have mL := hg.read
  have pL : IsProbabilityMeasure (ν.map L) := (Measure.isProbabilityMeasure_map_iff mL.aemeasurable).2 inferInstance
  have mg' : Measurable fun z : V × I => (z.1, g z.1 z.2) := measurable_fst.prodMk hg.meas
  -- the law of values and noises
  have h1 : (Measure.infinitePi fun _ : ι => ν).map (fun n a => (L (n a), n a)) =
      ((Measure.infinitePi fun _ : ι => ν.map L).prod (Measure.infinitePi fun _ : ι => (volume : Measure I))).map
        fun z a => (z.1 a, g (z.1 a) (z.2 a)) := by
    have hz := zip_law (fun _ : ι => ν.map L) (volume : Measure I)
    have mw : Measurable fun (z : ι → V × I) a => ((z a).1, g (z a).1 (z a).2) := measurable_pi_iff.2 fun a => mg'.comp (measurable_pi_apply a)
    have e := Measure.infinitePi_map_pi (μ := fun _ : ι => (ν.map L).prod (volume : Measure I)) (f := fun _ z => (z.1, g z.1 z.2)) fun _ => mg'
    rw [hg.law, ← hz.map_eq, Measure.map_map mw hz.measurable] at e
    rw [Measure.infinitePi_map_pi (μ := fun _ : ι => ν) (f := fun _ n => (L n, n)) fun _ => mL.prodMk measurable_id]
    exact e.symm
  have h2 : (Measure.infinitePi fun _ : ι => ν).map (fun n a => L (n a)) = Measure.infinitePi fun _ : ι => ν.map L :=
    Measure.infinitePi_map_pi (μ := fun _ : ι => ν) (f := fun _ => L) fun _ => mL
  have mp : Measurable fun (n : ι → N) a => (L (n a), n a) := measurable_pi_iff.2 fun a => (mL.prodMk measurable_id).comp (measurable_pi_apply a)
  have mq : Measurable fun (z : (ι → V) × (ι → I)) (a : ι) => (z.1 a, g (z.1 a) (z.2 a)) :=
    measurable_pi_iff.2 fun a => by
      have h : Measurable fun z : (ι → V) × (ι → I) => ((z.1 a, z.2 a) : V × I) :=
        ((measurable_pi_apply a).comp measurable_fst).prodMk ((measurable_pi_apply a).comp measurable_snd)
      exact mg'.comp h
  have mF : Measurable fun x : ι → V × N => G (fun a => (x a).1) * ∏ a ∈ S, φ a (x a).2 :=
    (mG.comp (by fun_prop)).mul (Finset.measurable_fun_prod S fun a _ => (mφ a).comp (measurable_pi_apply a).snd)
  have mI : ∀ a, Measurable fun v : V => ∫⁻ u, φ a (g v u) ∂(volume : Measure I) := fun a => ((mφ a).comp hg.meas).lintegral_prod_right'
  have mH : Measurable fun v : ι → V => G v * ∏ a ∈ S, (∫⁻ u, φ a (g (v a) u) ∂(volume : Measure I)) :=
    mG.mul (Finset.measurable_fun_prod S fun a _ => (mI a).comp (measurable_pi_apply a))
  calc ∫⁻ n, G (fun a => L (n a)) * ∏ a ∈ S, φ a (n a) ∂(Measure.infinitePi fun _ : ι => ν)
      = ∫⁻ x, G (fun a => (x a).1) * ∏ a ∈ S, φ a (x a).2 ∂(Measure.infinitePi fun _ : ι => ν).map (fun n a => (L (n a), n a)) :=
        (lintegral_map mF mp).symm
    _ = ∫⁻ z, G z.1 * ∏ a ∈ S, φ a (g (z.1 a) (z.2 a)) ∂(Measure.infinitePi fun _ : ι => ν.map L).prod (Measure.infinitePi fun _ : ι => (volume : Measure I)) := by
        rw [h1, lintegral_map mF mq]
    _ = ∫⁻ v, G v * ∏ a ∈ S, (∫⁻ u, φ a (g (v a) u) ∂(volume : Measure I)) ∂Measure.infinitePi fun _ : ι => ν.map L := by
        have mz : AEMeasurable (fun z : (ι → V) × (ι → I) => G z.1 * ∏ a ∈ S, φ a (g (z.1 a) (z.2 a)))
            ((Measure.infinitePi fun _ : ι => ν.map L).prod (Measure.infinitePi fun _ : ι => (volume : Measure I))) := (mF.comp mq).aemeasurable
        rw [lintegral_prod _ mz]
        refine lintegral_congr fun v => ?_
        have mv : ∀ a, Measurable fun u => φ a (g (v a) u) := fun a => (mφ a).comp (hg.meas.comp measurable_prodMk_left)
        have hi : iIndepFun (fun (a : ι) (u : ι → I) => φ a (g (v a) (u a))) (Measure.infinitePi fun _ : ι => (volume : Measure I)) :=
          iIndepFun_infinitePi (P := fun _ : ι => (volume : Measure I)) (X := fun a u => φ a (g (v a) u)) mv
        have h4 : ∫⁻ u : ι → I, G v * ∏ a ∈ S, φ a (g (v a) (u a)) ∂(Measure.infinitePi fun _ : ι => (volume : Measure I)) =
            G v * ∏ a ∈ S, ∫⁻ u : ι → I, φ a (g (v a) (u a)) ∂(Measure.infinitePi fun _ : ι => (volume : Measure I)) :=
          (lintegral_const_mul (G v) (Finset.measurable_fun_prod S fun a _ => (mv a).comp (measurable_pi_apply a))).trans
            (congrArg (G v * ·) (lintegral_prod_eq_prod_lintegral_of_indepFun S _ hi fun a => (mv a).comp (measurable_pi_apply a)))
        refine h4.trans ?_
        congr 1
        refine Finset.prod_congr rfl fun a _ => ?_
        have h3 := lintegral_map (μ := Measure.infinitePi fun _ : ι => (volume : Measure I)) (mv a) (measurable_pi_apply a)
        rw [Measure.infinitePi_map_eval] at h3
        exact h3.symm
    _ = _ := by
        have ml : Measurable fun (n : ι → N) a => L (n a) := measurable_pi_iff.2 fun a => mL.comp (measurable_pi_apply a)
        rw [← h2, lintegral_map mH ml]

/-- Some of the coordinates. -/
theorem pull_law {ι κ M : Type} [MeasurableSpace M] (l : Measure M) [IsProbabilityMeasure l] {j : κ → ι} (hj : Function.Injective j) :
    MeasurePreserving (fun (z : ι → M) k => z (j k)) (Measure.infinitePi fun _ : ι => l) (Measure.infinitePi fun _ : κ => l) := by
  have hm : ∀ k, Measurable fun z : ι → M => z (j k) := fun k => measurable_pi_apply _
  refine ⟨measurable_pi_iff.2 hm, ?_⟩
  have h1 : iIndepFun (fun (i : ι) (z : ι → M) => z i) (Measure.infinitePi fun _ : ι => l) :=
    iIndepFun_infinitePi (P := fun _ : ι => l) (X := fun _ x => x) fun _ => measurable_id
  have h3 := (h1.precomp hj).map_fun_eq_infinitePi_map hm
  exact h3.trans (congrArg _ (funext fun k => (measurePreserving_eval_infinitePi (fun _ : ι => l) (j k)).map_eq))

/-- The addresses of length d. -/
abbrev Lv (d : ℕ) := {a : List ℕ // a.length = d}
/-- The shorter addresses. -/
abbrev Lo (d : ℕ) := {a : List ℕ // a.length < d}

/-- **What reads only shorter addresses is independent of the noises at the addresses of length d.** -/
theorem past_fresh {Y M W : Type} [MeasurableSpace Y] [MeasurableSpace M] [MeasurableSpace W] {ρ : Measure Y} [IsProbabilityMeasure ρ]
    {l : Measure M} [IsProbabilityMeasure l] {F : Y × (List ℕ → M) → W} (aF : AEMeasurable F (ρ.prod (Measure.infinitePi fun _ : List ℕ => l))) (d : ℕ)
    (hF : ∀ y T T', (∀ b : List ℕ, b.length < d → T b = T' b) → F (y, T) = F (y, T')) :
    (ρ.prod (Measure.infinitePi fun _ : List ℕ => l)).map (fun z => (F z, fun a : Lv d => z.2 a.1)) =
      ((ρ.prod (Measure.infinitePi fun _ : List ℕ => l)).map F).prod (Measure.infinitePi fun _ : Lv d => l) := by
  set L := Measure.infinitePi fun _ : List ℕ => l with hL
  obtain ⟨J, hJ⟩ : ∃ J : Set (List ℕ), ∀ b, b ∈ J ↔ b.length < d := ⟨{b | b.length < d}, fun _ => Iff.rfl⟩
  let mg : (List ℕ → M) × (List ℕ → M) → List ℕ → M := fun p b => if b ∈ J then p.1 b else p.2 b
  have mm : Measurable mg := by
    refine measurable_pi_iff.2 fun b => ?_
    by_cases h : b ∈ J
    · simp only [mg, h, ite_true]; fun_prop
    · simp only [mg, h, ite_false]; fun_prop
  have pm : MeasurePreserving mg (L.prod L) L := ⟨mm, P1854.Relabel.merge_law l J⟩
  have q : MeasurePreserving (fun z : (Y × (List ℕ → M)) × (List ℕ → M) => (z.1.1, mg (z.1.2, z.2))) ((ρ.prod L).prod L) (ρ.prod L) :=
    ((MeasurePreserving.id ρ).prod pm).comp (measurePreserving_prodAssoc ρ L L)
  have mr : Measurable fun z : Y × (List ℕ → M) => fun a : Lv d => z.2 a.1 := by fun_prop
  have a1 : AEMeasurable (fun z : Y × (List ℕ → M) => (F z, fun a : Lv d => z.2 a.1)) (ρ.prod L) := aF.prodMk mr.aemeasurable
  have a2 := a1
  rw [← q.map_eq] at a2
  have pr := pull_law l (Subtype.val_injective (p := fun a : List ℕ => a.length = d))
  have h2 := Measure.map_prod_map (ρ.prod L) L aF.measurable_mk pr.measurable
  rw [pr.map_eq] at h2
  rw [Measure.map_congr aF.ae_eq_mk, h2]
  conv_lhs => rw [← q.map_eq, AEMeasurable.map_map_of_aemeasurable a2 q.measurable.aemeasurable]
  refine Measure.map_congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae aF.ae_eq_mk] with z hz
  refine Prod.ext ?_ (funext fun a => ?_)
  · exact (hF z.1.1 _ z.1.2 fun b hb => ite_eq_left ((hJ b).2 hb)).trans hz
  · exact ite_eq_right fun h => absurd a.2 ((hJ _).1 h).ne

end CriticalFK.P1941.Gen
#print axioms CriticalFK.P1941.Gen.past_fresh
#print axioms CriticalFK.P1941.Gen.family
#print axioms CriticalFK.P1941.Gen.fibre_law
#print axioms CriticalFK.P1941.Gen.family_cond
