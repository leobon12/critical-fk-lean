import CriticalFK.P220Experiments
import CriticalFK.P208Sampling
import CriticalFK.S10StatementsWalls
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi

/-! Local walls of ARBITRARILY coupled conditional copies. `P6_1_local` speaks of
pairwise conditionally independent copies; `ConditionalMarginals` fixes the marginals only.
A reference copy, a function of the observed local field, joins the two. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical unitInterval ENNReal
namespace CriticalFK.P220
open S11 S10

abbrev Seeds := ℕ → unitInterval
def seedLaw : Measure Seeds := Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval))
instance : IsProbabilityMeasure seedLaw := by unfold seedLaw; infer_instance

theorem seedLaw_pair {m n : ℕ} (hmn : m ≠ n) :
    seedLaw.map (fun u => (u m, u n)) = (volume : Measure unitInterval).prod volume := by
  have hi : iIndepFun (fun (i : ℕ) (u : Seeds) => u i) seedLaw :=
    iIndepFun_infinitePi (P := fun _ : ℕ => (volume : Measure unitInterval))
      (X := fun _ x => x) (fun _ => measurable_id)
  have h := hi.indepFun hmn
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply m).aemeasurable
    (measurable_pi_apply n).aemeasurable] at h
  have he (i : ℕ) : seedLaw.map (fun u => u i) = volume :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure unitInterval)) i).map_eq
  rw [h, he, he]

theorem seeded_pair_law {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (K : Kernel X Y) [IsMarkovKernel K]
    {f : X → unitInterval → Y} (hf : Measurable (Function.uncurry f))
    (hlaw : ∀ x, volume.map (f x) = K x) {m n : ℕ} (hmn : m ≠ n) :
    (μ.prod seedLaw).map (fun w => (w.1, (f w.1 (w.2 m), f w.1 (w.2 n)))) =
      μ.compProd (K.prod K) := by
  have hs (i : ℕ) : Measurable (fun w : X × Seeds => f w.1 (w.2 i)) :=
    hf.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hg : Measurable (fun w : X × Seeds => (w.1, (f w.1 (w.2 m), f w.1 (w.2 n)))) :=
    measurable_fst.prodMk ((hs m).prodMk (hs n))
  ext S hS
  rw [Measure.map_apply hg hS, Measure.prod_apply (hS.preimage hg), Measure.compProd_apply hS]
  apply lintegral_congr
  intro x
  have hx : Measurable (f x) := hf.of_uncurry_left
  rw [Kernel.prod_apply, ← hlaw x, Measure.map_prod_map _ _ hx hx, ← seedLaw_pair hmn,
    Measure.map_map (hx.prodMap hx) ((measurable_pi_apply m).prodMk (measurable_pi_apply n)),
    Measure.map_apply ((hx.prodMap hx).comp ((measurable_pi_apply m).prodMk (measurable_pi_apply n)))
      (hS.preimage measurable_prodMk_left)]
  rfl

/-- The law of the second coordinate, integrated over the first one. -/
theorem anchored_seed_law {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (K : Kernel X Y) [IsMarkovKernel K]
    {f : X → unitInterval → Y} (hf : Measurable (Function.uncurry f))
    (hlaw : ∀ x, volume.map (f x) = K x) (n : ℕ) :
    ((μ.compProd K).prod seedLaw).map (fun w => (w.1.1, (w.1.2, f w.1.1 (w.2 n)))) =
      μ.compProd (K.prod K) := by
  rw [← P208.sampled_conditional_pair_law μ K K hf hlaw]
  have he : seedLaw.map (fun u => u n) = volume :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure unitInterval)) n).map_eq
  have hm : Measurable (fun x : (X × Y) × unitInterval => (x.1.1, (x.1.2, f x.1.1 x.2))) :=
    measurable_fst.fst.prodMk
      (measurable_fst.snd.prodMk (hf.comp (measurable_fst.fst.prodMk measurable_snd)))
  have hp : ((μ.compProd K).prod seedLaw).map (Prod.map id (fun u : Seeds => u n)) =
      (μ.compProd K).prod volume := by
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply n), Measure.map_id, he]
  rw [← hp, Measure.map_map hm (measurable_id.prodMap (measurable_pi_apply n))]
  rfl

/-- Reference copy: a measurable function `F` of the observed local field. -/
theorem exists_reference_walls (h : S10.P6_1_local) (U : Window) :
    ∃ F : LocalAuxiliaryField U → AuxiliaryField,
      ∀ᵐ x ∂auxiliaryLaw.map (localField U), ∀ᵐ J ∂exteriorKernel U x,
        ∀ p, SameLocalWalls (onSphere U) (walls p J) (walls p (F x)) := by
  have hk : IsExteriorKernel U (exteriorKernel U) :=
    Classical.epsilon_spec (P200.Aux.exists_exteriorKernel U)
  let : IsMarkovKernel (exteriorKernel U) := hk.1
  have hμ : IsProbabilityMeasure (auxiliaryLaw.map (localField U)) :=
    (Measure.isProbabilityMeasure_map_iff (P200.Aux.measurable_part U).aemeasurable).2 inferInstance
  have hb : StandardBorelSpace AuxiliaryField := by
    have := localAuxiliary_standardBorel ⊤
    infer_instance
  have hne : Nonempty AuxiliaryField := ⟨reduceField commonPeriod 0⟩
  set μ := auxiliaryLaw.map (localField U) with hμd
  set K := exteriorKernel U with hK
  obtain ⟨f, hf, hlaw⟩ := Kernel.exists_measurable_map_eq_unitInterval K
  have hu : Measurable (localField U) := P200.Aux.measurable_part U
  have hsnd : (μ.compProd K).map Prod.snd = auxiliaryLaw := by
    have hg : Measurable (fun J : AuxiliaryField => (localField U J, J)) := hu.prodMk measurable_id
    rw [← hk.2, Measure.map_map measurable_snd hg]
    exact Measure.map_id
  have hfib : ∀ᵐ z ∂μ.compProd K, localField U z.2 = z.1 := by
    let := localAuxiliary_standardBorel U
    rw [← hk.2]
    exact (ae_map_iff (hu.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun (hu.comp measurable_snd)
        measurable_fst)).mpr (Filter.Eventually.of_forall fun _ => rfl)
  let P := (μ.compProd K).prod seedLaw
  let J : ℕ → (LocalAuxiliaryField U × AuxiliaryField) × Seeds → AuxiliaryField :=
    fun n w => Nat.casesOn n w.1.2 (fun k => f w.1.1 (w.2 k))
  have hs (i : ℕ) : Measurable
      (fun w : (LocalAuxiliaryField U × AuxiliaryField) × Seeds => f w.1.1 (w.2 i)) :=
    hf.comp (measurable_fst.fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hJ (n : ℕ) : Measurable (J n) := by
    cases n with
    | zero => exact measurable_fst.snd
    | succ k => exact hs k
  have hx : Measurable
      (fun w : (LocalAuxiliaryField U × AuxiliaryField) × Seeds => w.1.1) := measurable_fst.fst
  have hswap : (μ.compProd (K.prod K)).map (fun z => (z.1, (z.2.2, z.2.1))) =
      μ.compProd (K.prod K) := by
    have hm : Measurable (fun z : LocalAuxiliaryField U × (AuxiliaryField × AuxiliaryField) =>
      (z.1, (z.2.2, z.2.1))) := measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst)
    ext S hS
    rw [Measure.map_apply hm hS, Measure.compProd_apply (hS.preimage hm),
      Measure.compProd_apply hS]
    apply lintegral_congr
    intro x
    rw [Kernel.prod_apply]
    conv_rhs => rw [← Measure.prod_swap,
      Measure.map_apply measurable_swap (hS.preimage measurable_prodMk_left)]
    rfl
  have hpair (m n : ℕ) (hmn : m ≠ n) :
      P.map (fun w => (w.1.1, (J m w, J n w))) = μ.compProd (K.prod K) := by
    cases m with
    | zero =>
      cases n with
      | zero => exact absurd rfl hmn
      | succ n => exact anchored_seed_law μ K hf hlaw n
    | succ m =>
      cases n with
      | zero =>
        rw [← hswap, ← anchored_seed_law μ K hf hlaw m, Measure.map_map
          (measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst))
          (hx.prodMk (measurable_fst.snd.prodMk (hs m)))]
        rfl
      | succ n =>
        rw [← seeded_pair_law μ K hf hlaw (fun he : m = n => hmn (he ▸ rfl))]
        have hq : P.map (fun w => (w.1.1, w.2)) = μ.prod seedLaw := by
          have h1 := Measure.map_prod_map (μ.compProd K) seedLaw measurable_fst measurable_id
          rw [Measure.map_id] at h1
          have h2 : (μ.compProd K).map Prod.fst = μ := Measure.fst_compProd μ K
          rw [h2] at h1
          exact h1.symm
        have hg : Measurable (fun w : LocalAuxiliaryField U × Seeds =>
            (w.1, (f w.1 (w.2 m), f w.1 (w.2 n)))) := measurable_fst.prodMk
          ((hf.comp (measurable_fst.prodMk ((measurable_pi_apply m).comp measurable_snd))).prodMk
          (hf.comp (measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd))))
        rw [← hq, Measure.map_map hg (hx.prodMk measurable_snd)]
        rfl
  have hfst (n : ℕ) : P.map (fun w => (w.1.1, J n w)) = μ.compProd K := by
    have hm : Measurable (fun z : LocalAuxiliaryField U ×
      (AuxiliaryField × AuxiliaryField) => (z.1, z.2.1)) :=
      measurable_fst.prodMk measurable_snd.fst
    have h1 := congrArg (fun ν => ν.map (fun z : LocalAuxiliaryField U ×
      (AuxiliaryField × AuxiliaryField) => (z.1, z.2.1))) (hpair n (n+1) (by omega))
    simp only [Measure.map_map hm (hx.prodMk ((hJ n).prodMk (hJ (n+1))))] at h1
    refine Eq.trans ?_ (h1.trans ?_)
    · rfl
    · ext S hS
      rw [Measure.map_apply hm hS, Measure.compProd_apply (hS.preimage hm),
        Measure.compProd_apply hS]
      apply lintegral_congr
      intro x
      have he : Prod.mk x ⁻¹' ((fun z : LocalAuxiliaryField U ×
          (AuxiliaryField × AuxiliaryField) => (z.1, z.2.1)) ⁻¹' S) =
          (Prod.mk x ⁻¹' S) ×ˢ univ := by ext y; simp
      rw [he, Kernel.prod_apply, Measure.prod_prod, measure_univ, mul_one]
  have hext : CountableExtensions P U J := by
    refine ⟨fun n => ⟨hJ n, ?_⟩, fun m n hmn => ?_⟩
    · rw [← hsnd, ← hfst n, Measure.map_map measurable_snd (hx.prodMk (hJ n))]
      rfl
    · rw [← hpair m n hmn]
      apply Measure.map_congr
      have h2 := hfib
      rw [← hfst m] at h2
      filter_upwards [ae_of_ae_map (hx.prodMk (hJ m)).aemeasurable h2] with w hw
      rw [hw]
  have hl := h _ P inferInstance U J hext
  have hl' : ∀ᵐ w ∂(seedLaw.prod (μ.compProd K)),
      ∀ p, SameLocalWalls (onSphere U) (walls p w.2.2) (walls p (f w.2.1 (w.1 0))) := by
    have h3 : ∀ᵐ w ∂P, ∀ p, SameLocalWalls (onSphere U) (walls p w.1.2)
        (walls p (f w.1.1 (w.2 0))) := by
      filter_upwards [hl] with w hw p
      exact hw 0 1 p
    have h4 : P = (seedLaw.prod (μ.compProd K)).map Prod.swap := Measure.prod_swap.symm
    rw [h4] at h3
    exact ae_of_ae_map measurable_swap.aemeasurable h3
  obtain ⟨u, hu'⟩ := (Measure.ae_ae_of_ae_prod hl').exists
  exact ⟨fun x => f x (u 0), Measure.ae_ae_of_ae_compProd hu'⟩

theorem sameLocalWalls_trans {U : Region} {S T R : WallSystem}
    (h : SameLocalWalls U S T) (g : SameLocalWalls U T R) : SameLocalWalls U S R :=
  fun a c l => (h a c l).trans (g a c l)

theorem sameLocalWalls_symm {U : Region} {S T : WallSystem}
    (h : SameLocalWalls U S T) : SameLocalWalls U T S := fun a c l => (h a c l).symm

/-- P6.1, local clause, for every coupling of the conditional copies. -/
theorem conditional_sameLocalWalls (h : S10.P6_1_local) (U : Window)
    (κ : Kernel (LocalAuxiliaryField U) ExtensionArray) (hκ : ConditionalMarginals U κ) :
    ∀ᵐ x ∂auxiliaryLaw.map (localField U), ∀ᵐ J ∂κ x, ∀ s t p,
      SameLocalWalls (onSphere U) (walls p (J s)) (walls p (J t)) := by
  obtain ⟨F, hF⟩ := exists_reference_walls h U
  filter_upwards [hF, ae_all_iff.mpr hκ] with x hx hm
  have h1 : ∀ᵐ J ∂κ x, ∀ s p, SameLocalWalls (onSphere U) (walls p (J s)) (walls p (F x)) := by
    apply ae_all_iff.mpr
    intro s
    have hx' : ∀ᵐ Y ∂(κ x).map (fun a => a s), ∀ p,
        SameLocalWalls (onSphere U) (walls p Y) (walls p (F x)) := by rwa [hm s]
    exact ae_of_ae_map (measurable_pi_apply s).aemeasurable hx'
  filter_upwards [h1] with J hJ s t p
  exact sameLocalWalls_trans (hJ s p) (sameLocalWalls_symm (hJ t p))

end CriticalFK.P220
