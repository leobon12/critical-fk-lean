import CriticalFK.P1829Seeds
import IGBlueprint.Lib.N6_4Product
import Mathlib.MeasureTheory.Constructions.Cylinders

/-! P1829: one map. Every address reads a key which depends on the tape. If no key is read twice, and new seeds of a key do not change
the keys at addresses which are not longer, then the seeds which are read, completed by extra seeds, are a free pool, and the
signs are independent of it. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P1829
open I01 P704

/-- The rule by which the addresses choose their keys. -/
structure Rule (κ : S12.Address → Seeds → Option (List ℕ)) : Prop where
  borel : ∀ a o, MeasurableSet {u | κ a u = o}
  inj : ∀ {u a b K}, κ a u = some K → κ b u = some K → a = b
  keep : ∀ {u a b K}, κ a u = some K → b.length ≤ a.length → ∀ s, κ b (put K u s) = κ b u

/-- What is read at a. -/
def read (κ : S12.Address → Seeds → Option (List ℕ)) (p : Seeds × Pool) (a : S12.Address) : Slot :=
  match κ a p.1 with
  | some K => slot K p.1
  | none => p.2 a

def signs (u : Seeds) (i : ℕ) : Bool := loopSign u i

theorem signs_measurable : Measurable signs := measurable_pi_iff.2 fun i => P659.loopSign_measurable i

theorem signs_law : seedsLaw.map signs = Measure.infinitePi fun _ : ℕ => S08.fairSide := by
  have hf : Function.Injective fun i : ℕ => ((0,[],i) : SeedKey) := fun i j h => by simpa using h
  have h1 : seedsLaw.map signs = ((Measure.infinitePi fun _ : ℕ => seedLaw)).map fun w i => P659.coin (w i) := by
    have m1 : Measurable fun (w : ℕ → ℝ) (i : ℕ) => P659.coin (w i) :=
      measurable_pi_iff.2 fun i => P659.coin_measurable.comp (measurable_pi_apply i)
    have m2 : Measurable fun u : Seeds => u ∘ fun i : ℕ => ((0,[],i) : SeedKey) := measurable_pi_iff.2 fun _ => measurable_pi_apply _
    rw [← P659.seeds_reindex hf, Measure.map_map m1 m2]
    rfl
  rw [h1, Measure.infinitePi_map_pi (fun _ : ℕ => seedLaw) (f := fun _ => P659.coin) fun _ => P659.coin_measurable]
  simp only [P659.coin_law]
  rfl

theorem signs_put (K : List ℕ) (u : Seeds) (s : Slot) : signs (put K u s) = signs u := by
  funext i
  simp only [signs, loopSign, put_sign]

variable {κ : S12.Address → Seeds → Option (List ℕ)}

theorem read_measurable (h : Rule κ) (a : S12.Address) : Measurable fun p => read κ p a := by
  intro C hC
  have e : (fun p => read κ p a) ⁻¹' C = ⋃ o : Option (List ℕ), {p : Seeds × Pool | κ a p.1 = o} ∩
      (fun p => match o with | some K => slot K p.1 | none => p.2 a) ⁻¹' C := by
    ext p
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_eq_left']
    rfl
  rw [e]
  refine .iUnion fun o => (measurable_fst (h.borel a o)).inter ?_
  cases o with
  | none => exact ((measurable_pi_apply a).comp measurable_snd) hC
  | some K => exact ((slot_measurable K).comp measurable_fst) hC

abbrev bigLaw : Measure (Seeds × Pool) := seedsLaw.prod poolLaw

/-- Signs and finitely many reads. -/
def box (κ : S12.Address → Seeds → Option (List ℕ)) (W : Set (ℕ → Bool)) (F : Finset S12.Address) (C : S12.Address → Set Slot) :
    Set (Seeds × Pool) := {p | signs p.1 ∈ W ∧ ∀ a ∈ F, read κ p a ∈ C a}

theorem box_measurable (h : Rule κ) {W : Set (ℕ → Bool)} (hW : MeasurableSet W) (F : Finset S12.Address) {C : S12.Address → Set Slot}
    (hC : ∀ a, MeasurableSet (C a)) : MeasurableSet (box κ W F C) := by
  have e : box κ W F C = (fun p : Seeds × Pool => signs p.1) ⁻¹' W ∩ ⋂ a ∈ F, (fun p => read κ p a) ⁻¹' C a := by
    ext p; simp [box]
  rw [e]
  exact ((signs_measurable.comp measurable_fst) hW).inter (.biInter F.countable_toSet fun a _ => read_measurable h a (hC a))

theorem swap_law {A B D : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace D] (μ : Measure A) (ν : Measure B) (ρ : Measure D)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    ((μ.prod ν).prod ρ).map (fun q => ((q.1.1,q.2),q.1.2)) = (μ.prod ρ).prod ν := by
  have m : Measurable fun q : (A × B) × D => ((q.1.1,q.2),q.1.2) := by fun_prop
  have := (Measure.isProbabilityMeasure_map_iff (μ := (μ.prod ν).prod ρ) m.aemeasurable).2 inferInstance
  refine Measure.ext_prod₃_iff'.2 fun {S T U} hS hT hU => ?_
  rw [Measure.map_apply m ((hS.prod hT).prod hU),
    show (fun q : (A × B) × D => ((q.1.1,q.2),q.1.2)) ⁻¹' ((S ×ˢ T) ×ˢ U) = (S ×ˢ U) ×ˢ T by
      ext q; simp only [mem_preimage, mem_prod]; tauto]
  simp only [Measure.prod_prod]; ring

section step
variable (h : Rule κ) {W : Set (ℕ → Bool)} (hW : MeasurableSet W) {F : Finset S12.Address} {C : S12.Address → Set Slot}
  (hC : ∀ a, MeasurableSet (C a)) {a : S12.Address} (ha : a ∉ F) (hF : ∀ b ∈ F, b.length ≤ a.length)
include h hW hC ha hF

/-- One more address, on the event that it reads the key K. -/
theorem step_some (K : List ℕ) :
    bigLaw ((box κ W F C ∩ {p | κ a p.1 = some K}) ∩ (fun p => read κ p a) ⁻¹' C a) =
      bigLaw (box κ W F C ∩ {p | κ a p.1 = some K}) * slotLaw (C a) := by
  let T : (Seeds × Pool) × Slot → Seeds × Pool := fun q => (put K q.1.1 q.2, q.1.2)
  have mT : Measurable T := ((put_measurable K).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
    (measurable_snd.comp measurable_fst)
  have hT : (bigLaw.prod slotLaw).map T = bigLaw := by
    have h1 : MeasurePreserving (fun p : Seeds × Slot => put K p.1 p.2) (seedsLaw.prod slotLaw) seedsLaw := ⟨put_measurable K, put_law K⟩
    have h2 := (h1.prod (MeasurePreserving.id poolLaw))
    exact (h2.comp ⟨by fun_prop, swap_law seedsLaw poolLaw slotLaw⟩).map_eq
  have go : ∀ (p : Seeds × Pool) (s : Slot), p ∈ box κ W F C ∩ {p | κ a p.1 = some K} →
      (put K p.1 s, p.2) ∈ box κ W F C ∩ {p | κ a p.1 = some K} := by
    rintro ⟨u, e⟩ s ⟨⟨h1, h2⟩, h3⟩
    replace h3 : κ a u = some K := h3
    refine ⟨⟨by rw [signs_put]; exact h1, fun b hb => ?_⟩, (h.keep h3 le_rfl s).trans h3⟩
    have h4 := h2 b hb
    have h5 : read κ (put K u s, e) b = read κ (u, e) b := by
      unfold read
      dsimp only
      rw [h.keep h3 (hF b hb) s]
      cases h6 : κ b u with
      | none => rfl
      | some L =>
        refine slot_put_ne (fun hL => ha ?_) u s
        rw [h.inj h3 (hL ▸ h6)]; exact hb
    rw [h5]; exact h4
  have hS : MeasurableSet (box κ W F C ∩ {p : Seeds × Pool | κ a p.1 = some K}) :=
    (box_measurable h hW F hC).inter (measurable_fst (h.borel a (some K)))
  have h1 := split_law mT hT ((slot_measurable K).comp measurable_fst) (fun p => slot_put K _ _) hS
    (fun q => ⟨fun hq => by
      have := go _ (slot K q.1.1) hq
      rwa [show put K (T q).1 (slot K q.1.1) = q.1.1 from put_back K _ _] at this, go _ _⟩) (hC a)
  rw [← h1]
  congr 1
  ext p
  refine and_congr_right fun hp => ?_
  have hk : κ a p.1 = some K := hp.2
  simp only [mem_preimage, read, hk, Function.comp_apply]

/-- One more address, on the event that it reads nothing. -/
theorem step_none :
    bigLaw ((box κ W F C ∩ {p | κ a p.1 = none}) ∩ (fun p => read κ p a) ⁻¹' C a) =
      bigLaw (box κ W F C ∩ {p | κ a p.1 = none}) * slotLaw (C a) := by
  let T : (Seeds × Pool) × Slot → Seeds × Pool := fun q => (q.1.1, Function.update q.1.2 a q.2)
  have mU : Measurable fun p : Pool × Slot => Function.update p.1 a p.2 := by
    refine measurable_pi_iff.2 fun i => ?_
    by_cases hi : i = a
    · subst hi; simpa using measurable_snd
    · simp only [Function.update_of_ne hi]; exact (measurable_pi_apply i).comp measurable_fst
  have mT : Measurable T := (measurable_fst.comp measurable_fst).prodMk
    (mU.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hU : MeasurePreserving (fun p : Pool × Slot => Function.update p.1 a p.2) (poolLaw.prod slotLaw) poolLaw := by
    refine ⟨mU, ?_⟩
    have h1 : poolLaw = (slotLaw.prod poolLaw).map (fun p : Slot × Pool => Function.update p.2 a p.1) := by
      convert IGBlueprint.Lib.N6_4.infinitePi_eq_map_update (fun _ : S12.Address => slotLaw) (fun _ => slotLaw) a (fun _ _ => rfl) using 4 <;> rfl
    have h3 : Measurable fun p : Slot × Pool => Function.update p.2 a p.1 := mU.comp measurable_swap
    conv_rhs => rw [h1, ← Measure.prod_swap, Measure.map_map h3 measurable_swap]
    rfl
  have hT : (bigLaw.prod slotLaw).map T = bigLaw :=
    (((MeasurePreserving.id seedsLaw).prod hU).comp (measurePreserving_prodAssoc seedsLaw poolLaw slotLaw)).map_eq
  have go : ∀ (p : Seeds × Pool) (s : Slot), p ∈ box κ W F C ∩ {p | κ a p.1 = none} →
      (p.1, Function.update p.2 a s) ∈ box κ W F C ∩ {p | κ a p.1 = none} := by
    rintro ⟨u, e⟩ s ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, fun b hb => ?_⟩, h3⟩
    have h5 : read κ (u, Function.update e a s) b = read κ (u, e) b := by
      unfold read
      dsimp only
      cases κ b u with
      | none => exact Function.update_of_ne (fun hba : b = a => ha (hba ▸ hb)) _ _
      | some L => rfl
    rw [h5]; exact h2 b hb
  have hS : MeasurableSet (box κ W F C ∩ {p : Seeds × Pool | κ a p.1 = none}) :=
    (box_measurable h hW F hC).inter (measurable_fst (h.borel a none))
  have h1 := split_law mT hT ((measurable_pi_apply a).comp measurable_snd) (fun p => Function.update_self a _ _) hS
    (fun q => ⟨fun hq => by
      have := go _ (q.1.2 a) hq
      simpa [T] using this, go _ _⟩) (hC a)
  rw [← h1]
  congr 1
  ext p
  refine and_congr_right fun hp => ?_
  have hk : κ a p.1 = none := hp.2
  simp only [mem_preimage, read, hk, Function.comp_apply]

theorem step_law : bigLaw (box κ W (insert a F) C) = bigLaw (box κ W F C) * slotLaw (C a) := by
  have hs : ∀ S : Set (Seeds × Pool), MeasurableSet S → bigLaw S = ∑' o : Option (List ℕ), bigLaw (S ∩ {p | κ a p.1 = o}) := by
    intro S hS
    rw [← measure_iUnion]
    · congr 1; ext p; simp
    · intro o o' ho
      refine disjoint_left.2 fun p h1 h2 => ho (h1.2.symm.trans h2.2)
    · exact fun o => hS.inter (measurable_fst (h.borel a o))
  rw [hs _ (box_measurable h hW _ hC), hs _ (box_measurable h hW F hC), ← ENNReal.tsum_mul_right]
  refine tsum_congr fun o => ?_
  have e : box κ W (insert a F) C ∩ {p | κ a p.1 = o} = (box κ W F C ∩ {p | κ a p.1 = o}) ∩ (fun p => read κ p a) ⁻¹' C a := by
    ext p
    simp only [box, Finset.forall_mem_insert, mem_inter_iff, mem_ofPred_eq, mem_preimage]
    tauto
  rw [e]
  cases o with
  | none => exact step_none h hW hC ha hF
  | some K => exact step_some h hW hC ha hF K

end step

theorem box_law (h : Rule κ) {W : Set (ℕ → Bool)} (hW : MeasurableSet W) (F : Finset S12.Address) {C : S12.Address → Set Slot}
    (hC : ∀ a, MeasurableSet (C a)) : bigLaw (box κ W F C) = seedsLaw (signs ⁻¹' W) * ∏ a ∈ F, slotLaw (C a) := by
  induction F using Finset.induction_on_max_value (fun a : S12.Address => a.length) with
  | empty =>
    have e : box κ W ∅ C = (signs ⁻¹' W) ×ˢ (univ : Set Pool) := by ext p; simp [box]
    rw [e, Measure.prod_prod, measure_univ, Finset.prod_empty]
  | insert a F ha hF ih => rw [step_law h hW hC ha hF, ih, Finset.prod_insert ha]; ring

/-- **The signs and the completed pool are free.** -/
theorem free_law (h : Rule κ) : MeasurePreserving (fun p => (signs p.1, (read κ p : Pool))) bigLaw
    ((Measure.infinitePi fun _ : ℕ => S08.fairSide).prod poolLaw) := by
  have mR : Measurable fun p => (read κ p : Pool) := measurable_pi_iff.2 fun a => read_measurable h a
  have mG : Measurable fun p : Seeds × Pool => (signs p.1, (read κ p : Pool)) := (signs_measurable.comp measurable_fst).prodMk mR
  refine ⟨mG, ?_⟩
  rw [← signs_law]
  have := (Measure.isProbabilityMeasure_map_iff (μ := seedsLaw) signs_measurable.aemeasurable).2 inferInstance
  let D : Set (Set Pool) := squareCylinders fun _ : S12.Address => {s : Set Slot | MeasurableSet s}
  have hu : (univ : Set Pool) ∈ D := ⟨∅, fun _ => univ, fun _ _ => mem_ofPred_eq ▸ MeasurableSet.univ, by simp⟩
  refine (Measure.prod_eq_generateFrom (C := {s | MeasurableSet s}) (D := D) MeasurableSpace.generateFrom_measurableSet
    generateFrom_squareCylinders MeasurableSpace.isPiSystem_measurableSet
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) fun _ => mem_ofPred_eq ▸ MeasurableSet.univ)
    (Measure.toFiniteSpanningSetsIn _)
    ⟨fun _ => univ, fun _ => hu, fun _ => measure_lt_top _ _, iUnion_const _⟩ ?_).symm
  rintro W hW _ ⟨F, C, hC, rfl⟩
  have hC : ∀ a, MeasurableSet (C a) := fun a => hC a trivial
  replace hW : MeasurableSet W := hW
  have mF : MeasurableSet ((F : Set S12.Address).pi C) := .pi F.countable_toSet fun a _ => hC a
  rw [Measure.map_apply mG (hW.prod mF), Measure.map_apply signs_measurable hW]
  have h2 : poolLaw ((F : Set S12.Address).pi C) = ∏ a ∈ F, slotLaw (C a) :=
    Measure.infinitePi_pi (fun _ : S12.Address => slotLaw) fun a _ => hC a
  rw [h2]
  exact box_law h hW F hC

end CriticalFK.P1829
