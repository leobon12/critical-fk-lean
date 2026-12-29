import CriticalFK.P1622Lift
import CriticalFK.P1622Rel
import CriticalFK.P1998Moves

/-! P1990, part 1: **a coupling over a coupling.** Θ couples two samples e, e'; given e the sample s is drawn by κ, given e' the sample s' by κ'. If for almost every pair
u = (e,e') the reading c u s, restricted to the event B, has a law which is absolutely continuous with respect to that of d u s', then there is ONE coupling of (e,s) and (e',s') over Θ with
equal readings, and it reaches almost every (e,s) in B together with almost every partner of its field (`coupling_over`). No measurable choice is needed: the reading is drawn once. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
namespace CriticalFK.P1990
open P1622

/-- The coupling P of the fields covers itself. -/
theorem covers_self {F : Type} [MeasurableSpace F] [StandardBorelSpace F] [Nonempty F] {P : Measure (F × F)} [IsFiniteMeasure P] {m : Measure F} [IsFiniteMeasure m]
    (h : P.map Prod.fst ≪ m) : Covers P m id id fun _ : Unit => P := by
  intro N hN h'
  have h1 : ∀ᵐ p ∂P, p ∉ N := h' ()
  have h2 : ∀ᵐ f ∂P.fst, ∀ᵐ f' ∂P.condKernel f, (f,f') ∉ N := by
    rw [← P.disintegrate P.condKernel] at h1
    exact Measure.ae_ae_of_ae_compProd h1
  rw [Measure.map_id]
  have h5 := h2
  have h : P.fst ≪ m := h
  rw [← Measure.withDensity_rnDeriv_eq _ _ h] at h5
  exact ((ae_withDensity_iff (Measure.measurable_rnDeriv _ _)).1 h5).mono fun f hf h0 => measure_eq_zero_iff_ae_notMem.2 (hf h0)

variable {E S S' C F : Type} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
  [MeasurableSpace S'] [StandardBorelSpace S'] [Nonempty S'] [MeasurableSpace C] [StandardBorelSpace C] [MeasurableSpace F] [StandardBorelSpace F] [Nonempty F]

omit [StandardBorelSpace E] [Nonempty E] [StandardBorelSpace S] [Nonempty S] in
/-- From couplings of e, e' to those of (e,s), (e',s'): what is reached. -/
theorem reaches_over {P : Measure (F × F)} [IsFiniteMeasure P] {μ : Measure E} [IsFiniteMeasure μ] {φ ψ : E → F} (hφ : Measurable φ) 
    {Θ : Measure (E × E)} [IsFiniteMeasure Θ] (hcov : Covers P μ φ ψ fun _ : Unit => Θ) (κ : Kernel E S) [IsMarkovKernel κ] {B : Set (E × S)} (hB : MeasurableSet B)
    {N : Set ((E × S) × F)} (hN : MeasurableSet N)
    (h : ∀ᵐ q ∂Θ ⊗ₘ κ.comap Prod.fst measurable_fst, (q.1.1,q.2) ∈ B → ((q.1.1,q.2),ψ q.1.2) ∉ N) :
    ∀ᵐ x ∂μ ⊗ₘ κ, x ∈ B → P.fst.rnDeriv ((μ ⊗ₘ κ).map fun x => φ x.1) (φ x.1) ≠ 0 → P.condKernel (φ x.1) {f | (x,f) ∈ N} = 0 := by
  let M : Set ((E × F) × S) := {q | (q.1.1,q.2) ∈ B ∧ ((q.1.1,q.2),q.1.2) ∈ N}
  have m1 : Measurable fun q : (E × F) × S => (q.1.1,q.2) := by fun_prop
  have m2 : Measurable fun q : (E × F) × S => ((q.1.1,q.2),q.1.2) := by fun_prop
  have mM : MeasurableSet M := (m1 hB).inter (m2 hN)
  let κ₂ : Kernel (E × F) S := κ.comap Prod.fst measurable_fst
  have mN' : MeasurableSet {p : E × F | κ₂ p (Prod.mk p ⁻¹' M) ≠ 0} := ((Kernel.measurable_kernel_prodMk_left (κ := κ₂) mM) (measurableSet_singleton 0)).compl
  have h1 := hcov _ mN' fun _ => by
    filter_upwards [Measure.ae_ae_of_ae_compProd h] with u hu
    refine not_not.2 (measure_eq_zero_iff_ae_notMem.2 ?_)
    exact hu.mono fun s hs hm => hs hm.1 hm.2
  have e : (μ ⊗ₘ κ).map (fun x => φ x.1) = μ.map φ := by
    exact (Measure.map_map hφ measurable_fst).symm.trans (congrArg (Measure.map φ) (Measure.fst_compProd μ κ))
  have mG : MeasurableSet {x : E × S | x ∈ B → P.fst.rnDeriv ((μ ⊗ₘ κ).map fun x => φ x.1) (φ x.1) ≠ 0 → P.condKernel (φ x.1) {f | (x,f) ∈ N} = 0} :=
    hB.imp (good_measurable (μ := μ ⊗ₘ κ) (φ := fun x : E × S => φ x.1) (hφ.comp measurable_fst) hN)
  refine (Measure.ae_compProd_iff mG).2 (h1.mono fun a ha => ?_)
  rw [e]
  by_cases h0 : P.fst.rnDeriv (μ.map φ) (φ a) = 0
  · exact ae_of_all _ fun s _ hc => absurd h0 hc
  · have h2 : ∀ᵐ f ∂P.condKernel (φ a), ∀ᵐ s ∂κ a, (a,s) ∈ B → ((a,s),f) ∉ N :=
      (measure_eq_zero_iff_ae_notMem.1 (ha h0)).mono fun f hf => (measure_eq_zero_iff_ae_notMem.1 (not_not.1 hf)).mono fun s hs h3 h4 => hs ⟨h3,h4⟩
    have m3 : MeasurableSet {q : F × S | (a,q.2) ∈ B → ((a,q.2),q.1) ∉ N} := by
      have n1 : Measurable fun q : F × S => (a,q.2) := by fun_prop
      have n2 : Measurable fun q : F × S => ((a,q.2),q.1) := by fun_prop
      exact (n1 hB).imp (n2 hN).compl
    exact ((Measure.ae_ae_comm m3).1 h2).mono fun s hs h3 _ => measure_eq_zero_iff_ae_notMem.2 (hs.mono fun f hf => hf h3)

theorem sum_unit {A : Type} [MeasurableSpace A] (M : Measure A) : Measure.sum (fun _ : Unit => M) = M := by
  ext s hs; rw [Measure.sum_apply _ hs]; simp

/-- Pairs of pairs. -/
def shuffle (r : ((E × E) × S) × ((E × E) × S')) : (E × S) × (E × S') := ((r.1.1.1,r.1.2),(r.2.1.2,r.2.2))

omit [StandardBorelSpace E] [Nonempty E] [StandardBorelSpace S] [Nonempty S] [StandardBorelSpace S'] [Nonempty S'] in
theorem shuffle_measurable : Measurable (shuffle (E := E) (S := S) (S' := S')) := by unfold shuffle; fun_prop

/-- **A coupling over a coupling, with equal readings.** -/
theorem coupling_over {P : Measure (F × F)} [IsFiniteMeasure P] {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {φ ψ : E → F} (hφ : Measurable φ) (hψ : Measurable ψ)
    {Θ : Measure (E × E)} (hΘ : Couples μ ν Θ) (hcov : Covers P μ φ ψ fun _ : Unit => Θ) (κ : Kernel E S) [IsMarkovKernel κ] (κ' : Kernel E S') [IsMarkovKernel κ']
    {B : Set (E × S)} (hB : MeasurableSet B) {c : (E × E) × S → C} {d : (E × E) × S' → C} (hc : Measurable c) (hd : Measurable d)
    (h : ∀ᵐ u ∂Θ, ((κ u.1).restrict {s | (u.1,s) ∈ B}).map (fun s => c (u,s)) ≪ (κ' u.2).map fun s => d (u,s)) :
    ∃ Γ : Measure ((E × S) × (E × S')), Couples (μ ⊗ₘ κ) (ν ⊗ₘ κ') Γ ∧ Γ.map (Prod.map Prod.fst Prod.fst) ≪ Θ ∧
      (∀ᵐ r ∂Γ, c ((r.1.1,r.2.1),r.1.2) = d ((r.1.1,r.2.1),r.2.2)) ∧
      ∀ N : Set ((E × S) × F), MeasurableSet N → (∀ᵐ r ∂Γ, (r.1,ψ r.2.1) ∉ N) →
        ∀ᵐ x ∂μ ⊗ₘ κ, x ∈ B → P.fst.rnDeriv ((μ ⊗ₘ κ).map fun x => φ x.1) (φ x.1) ≠ 0 → P.condKernel (φ x.1) {f | (x,f) ∈ N} = 0 := by
  have := hΘ.finite
  let κ₁ : Kernel (E × E) S := κ.comap Prod.fst measurable_fst
  let κ₂ : Kernel (E × E) S' := κ'.comap Prod.snd measurable_snd
  let B' : Set ((E × E) × S) := {q | (q.1.1,q.2) ∈ B}
  have mB' : MeasurableSet B' := (show Measurable fun q : (E × E) × S => (q.1.1,q.2) by fun_prop) hB
  let m : Measure ((E × E) × S) := (Θ ⊗ₘ κ₁).restrict B'
  let n : Measure ((E × E) × S') := Θ ⊗ₘ κ₂
  have m1 : m ≪ Θ ⊗ₘ κ₁ := Measure.restrict_le_self.absolutelyContinuous
  let T : (E × E) × S → (E × E) × C := fun q => (q.1,c q)
  let R : (E × E) × S' → (E × E) × C := fun q => (q.1,d q)
  have mT : Measurable T := measurable_fst.prodMk hc
  have mR : Measurable R := measurable_fst.prodMk hd
  have key : m.map T ≪ n.map R := by
    refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
    rw [Measure.map_apply mR hN] at h0
    have h1 := Measure.ae_ae_of_ae_compProd (measure_eq_zero_iff_ae_notMem.1 h0)
    rw [Measure.map_apply mT hN, Measure.restrict_apply (mT hN)]
    refine measure_eq_zero_iff_ae_notMem.2 ((Measure.ae_compProd_iff ((mT hN).inter mB').compl).2 ?_)
    filter_upwards [h1,h] with u a b
    have mu : MeasurableSet {x : C | (u,x) ∈ N} := measurable_prodMk_left hN
    have mcu : Measurable fun s => c (u,s) := hc.comp measurable_prodMk_left
    have mdu : Measurable fun s => d (u,s) := hd.comp measurable_prodMk_left
    have a1 : ((κ' u.2).map fun s => d (u,s)) {x | (u,x) ∈ N} = 0 := by
      rw [Measure.map_apply mdu mu]; exact measure_eq_zero_iff_ae_notMem.2 a
    have a2 := b a1
    rw [Measure.map_apply mcu mu, Measure.restrict_apply (mcu mu)] at a2
    exact measure_eq_zero_iff_ae_notMem.1 a2
  let D : (E × E) × C → ((E × E) × C) × ((E × E) × C) := fun x => (x,x)
  have mD : Measurable D := measurable_id.prodMk measurable_id
  let Γ₀ := (m.map T).map D
  have g1 : Γ₀.map Prod.fst = m.map T := by
    change (((m.map T).map D).map Prod.fst) = _
    rw [Measure.map_map measurable_fst mD]; exact Measure.map_id
  have g2 : Γ₀.map Prod.snd = m.map T := by
    change (((m.map T).map D).map Prod.snd) = _
    rw [Measure.map_map measurable_snd mD]; exact Measure.map_id
  have fΓ : IsFiniteMeasure Γ₀ := by infer_instance
  have l1 : Γ₀.map Prod.fst ≪ m.map T := g1 ▸ Measure.AbsolutelyContinuous.rfl
  have l2 : Γ₀.map Prod.snd ≪ n.map R := g2 ▸ key
  have e := lift_map (μ := m) (ν := n) mT mR l1 l2
  let Λ := lift m n T R Γ₀
  have a1 : Λ.map Prod.fst ≪ m := lift_fst mT l1
  have a2 : Λ.map Prod.snd ≪ n := lift_snd mR l2
  have a3 : ∀ᵐ r ∂Λ, T r.1 = R r.2 := by
    have h1 : ∀ᵐ r ∂Γ₀, r.1 = r.2 := (ae_map_iff mD.aemeasurable (measurableSet_eq_fun measurable_fst measurable_snd)).2 (ae_of_all _ fun _ => rfl)
    rw [← e] at h1
    exact ae_of_ae_map (mT.prodMap mR).aemeasurable h1
  have a4 : m ≪ Λ.map Prod.fst := by
    rcases eq_or_ne m 0 with h0 | h0
    · rw [h0]; exact Measure.AbsolutelyContinuous.zero _
    · have : NeZero m := ⟨h0⟩
      have h1 := P1998.reach_lift (ι := Unit) (μ := m) (ν := n) mT mR (Γ := fun _ => Γ₀) (fun _ => l2)
        (by rw [sum_unit, g1])
      rwa [sum_unit] at h1
  have mS := shuffle_measurable (E := E) (S := S) (S' := S')
  have p1 : (Θ ⊗ₘ κ₁).map (fun q => (q.1.1,q.2)) ≪ μ ⊗ₘ κ := by
    refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
    have mq : Measurable fun q : (E × E) × S => (q.1.1,q.2) := by fun_prop
    rw [Measure.map_apply mq hN]
    have h1 := ae_of_ae_map measurable_fst.aemeasurable (hΘ.left.ae_le (Measure.ae_ae_of_ae_compProd (measure_eq_zero_iff_ae_notMem.1 h0)))
    exact measure_eq_zero_iff_ae_notMem.2 ((Measure.ae_compProd_iff (mq hN).compl).2 h1)
  have p2 : (Θ ⊗ₘ κ₂).map (fun q => (q.1.2,q.2)) ≪ ν ⊗ₘ κ' := by
    refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
    have mq : Measurable fun q : (E × E) × S' => (q.1.2,q.2) := by fun_prop
    rw [Measure.map_apply mq hN]
    have h1 := ae_of_ae_map measurable_snd.aemeasurable (hΘ.right.ae_le (Measure.ae_ae_of_ae_compProd (measure_eq_zero_iff_ae_notMem.1 h0)))
    exact measure_eq_zero_iff_ae_notMem.2 ((Measure.ae_compProd_iff (mq hN).compl).2 h1)
  have q1 : Measurable fun q : (E × E) × S => (q.1.1,q.2) := by fun_prop
  have q2 : Measurable fun q : (E × E) × S' => (q.1.2,q.2) := by fun_prop
  refine ⟨Λ.map shuffle,⟨inferInstance,?_,?_⟩,?_,?_,?_⟩
  · have := ((a1.trans m1).map q1).trans p1
    rw [Measure.map_map q1 measurable_fst] at this
    rw [Measure.map_map measurable_fst mS]; exact this
  · have := (a2.map q2).trans p2
    rw [Measure.map_map q2 measurable_snd] at this
    rw [Measure.map_map measurable_snd mS]; exact this
  · have h1 : (Λ.map shuffle).map (Prod.map Prod.fst Prod.fst) = (Λ.map Prod.fst).map Prod.fst := by
      rw [Measure.map_map (measurable_fst.prodMap measurable_fst) mS, Measure.map_map measurable_fst measurable_fst]
      refine Measure.map_congr (a3.mono fun r hr => ?_)
      have : r.1.1 = r.2.1 := congrArg Prod.fst hr
      exact Prod.ext rfl (congrArg Prod.snd this).symm
    rw [h1]
    refine ((a1.trans m1).map measurable_fst).trans ?_
    exact (Measure.fst_compProd Θ κ₁).le.absolutelyContinuous
  · refine (ae_map_iff mS.aemeasurable (measurableSet_eq_fun (by fun_prop) (by fun_prop))).2 (a3.mono fun r hr => ?_)
    have h1 : r.1.1 = r.2.1 := congrArg Prod.fst hr
    have h2 : c r.1 = d r.2 := congrArg Prod.snd hr
    have e1 : ((r.1.1.1,r.2.1.2) : E × E) = r.1.1 := Prod.ext rfl (congrArg Prod.snd h1).symm
    change c ((r.1.1.1,r.2.1.2),r.1.2) = d ((r.1.1.1,r.2.1.2),r.2.2)
    rw [e1]; exact h2.trans (by rw [h1])
  · intro N hN h'
    refine reaches_over hφ hcov κ hB hN ?_
    have h1 := ae_of_ae_map mS.aemeasurable h'
    have h2 : ∀ᵐ r ∂Λ, ((r.1.1.1,r.1.2),ψ r.1.1.2) ∉ N := by
      filter_upwards [h1,a3] with r hr h3
      have : r.1.1 = r.2.1 := congrArg Prod.fst h3
      have h4 : r.1.1.2 = r.2.1.2 := congrArg Prod.snd this
      rw [h4]; exact hr
    have mq : Measurable fun q : (E × E) × S => ((q.1.1,q.2),ψ q.1.2) := (by fun_prop : Measurable fun q : (E × E) × S => (q.1.1,q.2)).prodMk (hψ.comp measurable_fst.snd)
    have h3 := a4.ae_le ((ae_map_iff measurable_fst.aemeasurable (mq hN).compl).2 h2)
    exact (ae_restrict_iff' mB').1 h3

end CriticalFK.P1990
#print axioms CriticalFK.P1990.coupling_over
