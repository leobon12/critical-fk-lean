import CriticalFK.P1990Rel
import CriticalFK.P1990Apart
import CriticalFK.P1827Good
import CriticalFK.P1915Walls
import Mathlib.Probability.Kernel.CondDistrib

/-! P2083, part 1: **two added fields with the same loops.** `loopsOf J` = loops of the walls of J; `loopKernel` = law of J given its loops; `twins` = loops Γ with two independent
draws from it. A pair of measure preserving maps which move the loops by one invertible map keeps `twins` (`twins_move`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2083
open S10
open ST3 (LoopCollection)

local instance : PolishSpace ST3.Loop := ST3.loop_polish
local instance : PolishSpace ST3.LoopCollection := ST3.collection_polish

instance aux_standard : StandardBorelSpace AuxiliaryField := P206.auxiliary_standardBorel
instance aux_nonempty : Nonempty AuxiliaryField := ⟨Quot.mk _ 0⟩
instance aux_prob : IsProbabilityMeasure auxiliaryLaw := auxiliaryLaw_spec.1

/-- The loops of the walls of an added field. -/
def loopsOf (J : AuxiliaryField) : LoopCollection := unmarked (walls false J)

theorem walls_measurable (h6 : S10.P6_1) (p : Bool) : Measurable (walls p) := (h6.2.1 p).1.1

theorem loopsOf_measurable (h6 : S10.P6_1) : Measurable loopsOf := P203.measurable_unmarked.comp (walls_measurable h6 false)

/-- Two valid systems with the same walls have the same loops. -/
theorem unmarked_same {S T : WallSystem} (hS : ValidSystem false S) (hT : ValidSystem false T) (h : SameSystem S T) : unmarked S = unmarked T := by
  refine P203.unmarked_eq_of_enumerates fun L => ?_
  rw [P203.valid_enumerates_unmarked hT L]
  have key : ∀ {A B : WallSystem}, ValidSystem false B → SameSystem A B → {n | ∃ W, B n = some W ∧ W.loop = L.val}.encard ≤ {n | ∃ W, A n = some W ∧ W.loop = L.val}.encard := by
    intro A B hB h
    rcases ({n | ∃ W, B n = some W ∧ W.loop = L.val} : Set ℕ).eq_empty_or_nonempty with e | ⟨n,W,hn,hW⟩
    · rw [e, encard_empty]; exact zero_le
    · have h1 : ({n | ∃ W, B n = some W ∧ W.loop = L.val} : Set ℕ).encard ≤ 1 := encard_le_one_iff.2 fun a b ⟨U,ha,hU⟩ ⟨V,hb,hV⟩ => hB.2.1 a b U V ha hb (hU.trans hV.symm)
      obtain ⟨V,⟨m,hm⟩,e⟩ := h.2 W ⟨n,hn⟩
      exact h1.trans (one_le_encard_iff_nonempty.2 ⟨m,V,hm,e.1.trans hW⟩)
  exact le_antisymm (key hT h) (key hS (P1915.sameSystem_symm h))

theorem loops_law (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) : auxiliaryLaw.map loopsOf = (ST3.cle4Law : Measure LoopCollection) := by
  obtain ⟨-, haux, hen, hm, ⟨ν, hν, hlaw⟩, -⟩ := (h6.1 false).1
  rw [hC.2.1 ν hν] at hlaw
  rw [← hlaw, ← haux, Measure.map_map (loopsOf_measurable h6) measurable_fst]
  refine Measure.map_congr ?_
  have hv := (h6.2.1 false).1.2.2
  rw [← haux] at hv
  filter_upwards [hen, (h6.2.1 false).1.2.1, ae_of_ae_map measurable_fst.aemeasurable hv] with w a b c
  exact (unmarked_same a.1 c b).symm

/-- The added field given its loops. -/
def loopKernel : Kernel LoopCollection AuxiliaryField := condDistrib id loopsOf auxiliaryLaw
instance : IsMarkovKernel loopKernel := by unfold loopKernel; infer_instance

theorem loop_comp (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) :
    (ST3.cle4Law : Measure LoopCollection) ⊗ₘ loopKernel = auxiliaryLaw.map fun J => (loopsOf J,J) := by
  rw [← loops_law hC h6]
  exact compProd_map_condDistrib (loopsOf_measurable h6).aemeasurable aemeasurable_id

abbrev Twin := LoopCollection × (AuxiliaryField × AuxiliaryField)

/-- Loops with two independent fields. -/
def twins : Measure Twin := (ST3.cle4Law : Measure LoopCollection) ⊗ₘ (loopKernel ×ₖ loopKernel)
instance : IsProbabilityMeasure twins := by unfold twins; infer_instance

theorem twins_ae (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) {p : AuxiliaryField → Prop} (h : ∀ᵐ J ∂auxiliaryLaw, p J) :
    ∀ᵐ t ∂twins, (p t.2.1 ∧ loopsOf t.2.1 = t.1) ∧ p t.2.2 ∧ loopsOf t.2.2 = t.1 := by
  have h1 : ∀ᵐ s ∂(ST3.cle4Law : Measure LoopCollection) ⊗ₘ loopKernel, p s.2 ∧ loopsOf s.2 = s.1 := by
    rw [loop_comp hC h6]
    have m : Measurable fun J => (loopsOf J,J) := (loopsOf_measurable h6).prodMk measurable_id
    exact P192.ae_map_push m (P := fun s : LoopCollection × AuxiliaryField => p s.2 ∧ loopsOf s.2 = s.1) (h.mono fun J hJ => ⟨hJ,rfl⟩)
  exact (P206.ae_conditional_product_left (η := loopKernel) h1).and (P206.ae_conditional_product_right (κ := loopKernel) h1)

/-- A map of the fields which moves the loops moves their conditional law. -/
theorem kernel_move (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) {g : AuxiliaryField → AuxiliaryField} (hg : Measurable g) (hl : auxiliaryLaw.map g = auxiliaryLaw)
    {f f' : LoopCollection → LoopCollection} (hf : Measurable f) (hf' : Measurable f') (hff : ∀ Γ, f' (f Γ) = Γ) (h : ∀ᵐ J ∂auxiliaryLaw, loopsOf (g J) = f (loopsOf J)) :
    (ST3.cle4Law : Measure LoopCollection).map f = (ST3.cle4Law : Measure LoopCollection) ∧
      ∀ᵐ Γ ∂(ST3.cle4Law : Measure LoopCollection), (loopKernel Γ).map g = loopKernel (f Γ) := by
  have ml := loopsOf_measurable h6
  have m1 : Measurable fun J => (loopsOf J,J) := ml.prodMk measurable_id
  have mfg : Measurable (Prod.map f g) := hf.prodMap hg
  have mfi : Measurable (Prod.map f (id : AuxiliaryField → AuxiliaryField)) := hf.prodMap measurable_id
  have mfi' : Measurable (Prod.map f' (id : AuxiliaryField → AuxiliaryField)) := hf'.prodMap measurable_id
  have e0 : (ST3.cle4Law : Measure LoopCollection).map f = (ST3.cle4Law : Measure LoopCollection) := by
    conv_lhs => rw [← loops_law hC h6]
    rw [Measure.map_map hf ml]
    have : auxiliaryLaw.map (f ∘ loopsOf) = auxiliaryLaw.map (loopsOf ∘ g) := Measure.map_congr (h.mono fun J hJ => hJ.symm)
    rw [this, ← Measure.map_map ml hg, hl, loops_law hC h6]
  refine ⟨e0,?_⟩
  -- the joint law is kept
  have e1 : ((ST3.cle4Law : Measure LoopCollection) ⊗ₘ loopKernel).map (Prod.map f g) = (ST3.cle4Law : Measure LoopCollection) ⊗ₘ loopKernel := by
    rw [loop_comp hC h6, Measure.map_map mfg m1]
    have : auxiliaryLaw.map (Prod.map f g ∘ fun J => (loopsOf J,J)) = auxiliaryLaw.map ((fun J => (loopsOf J,J)) ∘ g) :=
      Measure.map_congr (h.mono fun J hJ => Prod.ext hJ.symm rfl)
    rw [this, ← Measure.map_map m1 hg, hl]
  let k1 : Kernel LoopCollection AuxiliaryField := loopKernel.map g
  let k2 : Kernel LoopCollection AuxiliaryField := loopKernel.comap f hf
  have i1 : IsMarkovKernel k1 := Kernel.IsMarkovKernel.map _ hg
  have i2 : IsMarkovKernel k2 := Kernel.IsMarkovKernel.comap _ hf
  have a1 : ((ST3.cle4Law : Measure LoopCollection) ⊗ₘ k1).map (Prod.map f id) = (ST3.cle4Law : Measure LoopCollection) ⊗ₘ loopKernel := by
    rw [← e1]
    ext N hN
    rw [Measure.map_apply mfi hN, Measure.map_apply mfg hN, Measure.compProd_apply (mfi hN), Measure.compProd_apply (mfg hN)]
    refine lintegral_congr fun Γ => ?_
    rw [Kernel.map_apply _ hg, Measure.map_apply hg (measurable_prodMk_left (mfi hN))]; rfl
  have a2 : ((ST3.cle4Law : Measure LoopCollection) ⊗ₘ k2).map (Prod.map f id) = (ST3.cle4Law : Measure LoopCollection) ⊗ₘ loopKernel := by
    ext N hN
    conv_rhs => rw [← e0]
    rw [Measure.map_apply mfi hN, Measure.compProd_apply (mfi hN), Measure.compProd_apply hN, lintegral_map (Kernel.measurable_kernel_prodMk_left hN) hf]
    rfl
  have a3 : (ST3.cle4Law : Measure LoopCollection) ⊗ₘ k1 = (ST3.cle4Law : Measure LoopCollection) ⊗ₘ k2 := by
    have h1 := congrArg (Measure.map (Prod.map f' (id : AuxiliaryField → AuxiliaryField))) (a1.trans a2.symm)
    rw [Measure.map_map mfi' mfi, Measure.map_map mfi' mfi] at h1
    have e : (Prod.map f' (id : AuxiliaryField → AuxiliaryField)) ∘ Prod.map f id = id := funext fun s => Prod.ext (hff _) rfl
    rwa [e, Measure.map_id, Measure.map_id] at h1
  have a4 := Kernel.ae_eq_of_compProd_eq a3
  refine a4.mono fun Γ hΓ => ?_
  rw [Kernel.map_apply _ hg, Kernel.comap_apply] at hΓ
  exact hΓ

/-- **The twins are kept.** -/
theorem twins_move (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) {g₁ g₂ : AuxiliaryField → AuxiliaryField} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (l₁ : auxiliaryLaw.map g₁ = auxiliaryLaw) (l₂ : auxiliaryLaw.map g₂ = auxiliaryLaw) {f f' : LoopCollection → LoopCollection} (hf : Measurable f) (hf' : Measurable f')
    (hff : ∀ Γ, f' (f Γ) = Γ) (h₁ : ∀ᵐ J ∂auxiliaryLaw, loopsOf (g₁ J) = f (loopsOf J)) (h₂ : ∀ᵐ J ∂auxiliaryLaw, loopsOf (g₂ J) = f (loopsOf J)) :
    twins.map (Prod.map f (Prod.map g₁ g₂)) = twins := by
  obtain ⟨e0,a1⟩ := kernel_move hC h6 hg₁ l₁ hf hf' hff h₁
  obtain ⟨-,a2⟩ := kernel_move hC h6 hg₂ l₂ hf hf' hff h₂
  have mm : Measurable (Prod.map f (Prod.map g₁ g₂)) := hf.prodMap (hg₁.prodMap hg₂)
  ext N hN
  unfold twins
  conv_rhs => rw [← e0]
  rw [Measure.map_apply mm hN, Measure.compProd_apply (mm hN), Measure.compProd_apply hN, lintegral_map (Kernel.measurable_kernel_prodMk_left hN) hf]
  refine lintegral_congr_ae ?_
  filter_upwards [a1,a2] with Γ b1 b2
  have mN : MeasurableSet (Prod.mk (f Γ) ⁻¹' N) := measurable_prodMk_left hN
  have b3 : (loopKernel (f Γ)).prod (loopKernel (f Γ)) = ((loopKernel Γ).map g₁).prod ((loopKernel Γ).map g₂) := by rw [b1, b2]
  rw [Kernel.prod_apply, Kernel.prod_apply, b3, Measure.map_prod_map _ _ hg₁ hg₂, Measure.map_apply (hg₁.prodMap hg₂) mN]
  rfl

end CriticalFK.P2083
#print axioms CriticalFK.P2083.twins_move
