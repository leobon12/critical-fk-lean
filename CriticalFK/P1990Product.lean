import CriticalFK.P227PoolKernel
import Mathlib.Probability.Independence.InfinitePi

/-! P1990, part 4: two facts on infinite products: finitely many factors changed (`product_ac`), and the readings of partners (`partner_law`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical Topology
namespace CriticalFK.P1990
variable {S : Type} [MeasurableSpace S]

theorem upd_measurable (j : ℕ) : Measurable fun z : (ℕ → S) × S => Function.update z.1 j z.2 := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases h : i = j
  · subst h; simpa using measurable_snd
  · simp only [Function.update_of_ne h]; exact (measurable_pi_apply i).comp measurable_fst

/-- One factor is replaced by m. -/
theorem upd_law (μ : ℕ → Measure S) [∀ k, IsProbabilityMeasure (μ k)] (j : ℕ) (m : Measure S) [IsProbabilityMeasure m] (ν : ℕ → Measure S) [∀ k, IsProbabilityMeasure (ν k)]
    (hj : ν j = m) (hk : ∀ k, k ≠ j → ν k = μ k) : ((Measure.infinitePi μ).prod m).map (fun z => Function.update z.1 j z.2) = Measure.infinitePi ν := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hbox : ∀ s : Finset ℕ, MeasurableSet (Set.pi (s : Set ℕ) t) := fun s => MeasurableSet.pi s.countable_toSet fun i _ => ht i
  rw [Measure.map_apply (upd_measurable j) (hbox s)]
  have e : (fun z : (ℕ → S) × S => Function.update z.1 j z.2) ⁻¹' Set.pi (s : Set ℕ) t = Set.pi ((s.erase j : Finset ℕ) : Set ℕ) t ×ˢ (if j ∈ s then t j else univ) := by
    ext ⟨x,c⟩
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, Finset.mem_erase]
    constructor
    · intro h
      refine ⟨fun i hi => ?_,?_⟩
      · have := h i hi.2; rwa [Function.update_of_ne hi.1] at this
      · split_ifs with hs
        · have := h j hs; rwa [Function.update_self] at this
        · trivial
    · rintro ⟨h1,h2⟩ i hi
      by_cases h : i = j
      · subst h; rw [Function.update_self]; rwa [ite_eq_left hi] at h2
      · rw [Function.update_of_ne h]; exact h1 i ⟨h,hi⟩
  rw [e, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => ht i]
  have h1 : ∏ i ∈ s.erase j, μ i (t i) = ∏ i ∈ s.erase j, ν i (t i) := Finset.prod_congr rfl fun i hi => by rw [hk i (Finset.ne_of_mem_erase hi)]
  rw [h1]
  by_cases hs : j ∈ s
  · rw [ite_eq_left hs, ← hj, Finset.prod_erase_mul _ _ hs]
  · rw [ite_eq_right hs, measure_univ, mul_one, Finset.erase_eq_of_notMem hs]

/-- **Finitely many factors changed.** -/
theorem product_ac {ν : ℕ → Measure S} [∀ k, IsProbabilityMeasure (ν k)] {B : ℕ → Set S} (hB : ∀ k, MeasurableSet (B k)) (F : Finset ℕ) :
    ∀ (μ : ℕ → Measure S) [∀ k, IsProbabilityMeasure (μ k)], (∀ k, k ∉ F → μ k = ν k) → (∀ k ∈ F, (μ k).restrict (B k) ≪ ν k) →
      (Measure.infinitePi μ).restrict {s | ∀ k ∈ F, s k ∈ B k} ≪ Measure.infinitePi ν := by
  induction F using Finset.induction_on with
  | empty =>
    intro μ _ h1 _
    have : μ = ν := funext fun k => h1 k (by simp)
    subst this; exact Measure.restrict_le_self.absolutelyContinuous
  | insert j F hj ih =>
    intro μ _ h1 h2
    let μ' : ℕ → Measure S := Function.update μ j (ν j)
    have ej : μ' j = ν j := Function.update_self ..
    have ek : ∀ k, k ≠ j → μ' k = μ k := fun k h => Function.update_of_ne h ..
    have ip : ∀ k, IsProbabilityMeasure (μ' k) := fun k => by
      by_cases h : k = j
      · subst h; rw [ej]; infer_instance
      · rw [ek k h]; infer_instance
    have a := ih μ' (fun k hk => by
        by_cases h : k = j
        · subst h; exact ej
        · rw [ek k h]; exact h1 k (by simp [h, hk]))
      fun k hk => by
        have h : k ≠ j := fun h => hj (h ▸ hk)
        rw [ek k h]; exact h2 k (by simp [hk])
    have mF : ∀ G : Finset ℕ, MeasurableSet {s : ℕ → S | ∀ k ∈ G, s k ∈ B k} := fun G =>
      MeasurableSet.pi (s := (G : Set ℕ)) G.countable_toSet fun k _ => hB k
    refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
    have b := a h0
    rw [Measure.restrict_apply hN] at b ⊢
    have mU := upd_measurable (S := S) j
    rw [← upd_law μ j (ν j) μ' ej ek, Measure.map_apply mU (hN.inter (mF F))] at b
    rw [← upd_law μ j (μ j) μ rfl fun _ _ => rfl, Measure.map_apply mU (hN.inter (mF _))]
    have c := Measure.ae_ae_of_ae_prod (measure_eq_zero_iff_ae_notMem.1 b)
    refine measure_eq_zero_iff_ae_notMem.2 ((Measure.ae_prod_iff_ae_ae (mU (hN.inter (mF _))).compl).2 (c.mono fun s hs => ?_))
    have d := (ae_restrict_iff' (hB j)).1 ((h2 j (by simp)).ae_le hs)
    refine d.mono fun x hx hm => ?_
    have hb : x ∈ B j := by have := hm.2 j (by simp); simpa using this
    exact hx hb ⟨hm.1,fun k hk => hm.2 k (by simp [hk])⟩

/-- The first m points of Y, then Z. -/
def glueAt (m : ℕ) (q : (ℕ → S) × (ℕ → S)) (i : ℕ) : S := if i < m then q.1 i else q.2 (i - m)

theorem glueAt_measurable (m : ℕ) : Measurable (glueAt (S := S) m) := by
  refine measurable_pi_iff.2 fun i => ?_
  unfold glueAt; split_ifs
  · exact (measurable_pi_apply i).comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd

theorem glueAt_law (p : Measure S) [IsProbabilityMeasure p] (m : ℕ) :
    ((Measure.infinitePi fun _ : ℕ => p).prod (Measure.infinitePi fun _ : ℕ => p)).map (glueAt m) = Measure.infinitePi fun _ : ℕ => p := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply (glueAt_measurable m) (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  let a := s.filter (· < m)
  let b := s.filter fun i => ¬i < m
  have hb : ∀ i ∈ b, ∀ j ∈ b, i - m = j - m → i = j := fun i hi j hj h => by
    have h1 := (Finset.mem_filter.1 hi).2; have h2 := (Finset.mem_filter.1 hj).2; omega
  have e : glueAt m ⁻¹' Set.pi (s : Set ℕ) t = Set.pi (a : Set ℕ) t ×ˢ Set.pi ((b.image (· - m) : Finset ℕ) : Set ℕ) fun j => t (j + m) := by
    ext ⟨Y,Z⟩
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, Finset.mem_image, glueAt, a, b, Finset.mem_filter]
    constructor
    · intro h
      refine ⟨fun i hi => ?_,?_⟩
      · have := h i hi.1; rwa [ite_eq_left hi.2] at this
      · rintro _ ⟨i,hi,rfl⟩
        have := h i hi.1; rw [ite_eq_right hi.2] at this
        rwa [Nat.sub_add_cancel (not_lt.1 hi.2)]
    · rintro ⟨h1,h2⟩ i hi
      by_cases h : i < m
      · rw [ite_eq_left h]; exact h1 i ⟨hi,h⟩
      · rw [ite_eq_right h]
        have := h2 (i - m) ⟨i,⟨hi,h⟩,rfl⟩
        rwa [Nat.sub_add_cancel (not_lt.1 h)] at this
  rw [e, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => ht i, Measure.infinitePi_pi _ fun i _ => ht _, Finset.prod_image hb,
    ← Finset.prod_filter_mul_prod_filter_not s (· < m)]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Nat.sub_add_cancel (not_lt.1 (Finset.mem_filter.1 hi).2)]

/-- **Readings of partners**: σ k is the partner of k; no partner, no reading. -/
theorem partner_law {C : Type} [MeasurableSpace C] (μ : ℕ → Measure S) [∀ k, IsProbabilityMeasure (μ k)] {σ : ℕ → Option ℕ} (hσ : ∀ k l a, σ k = some a → σ l = some a → k = l)
    {R : ℕ → S → C} (hR : ∀ k, Measurable (R k)) (c₀ : C) :
    (Measure.infinitePi μ).map (fun s k => (σ k).elim c₀ fun a => R k (s a)) = Measure.infinitePi fun k => (σ k).elim (Measure.dirac c₀) fun a => (μ a).map (R k) := by
  let M : ℕ ⊕ ℕ → Measure S := Sum.elim μ fun _ => μ 0
  have iM : ∀ i, IsProbabilityMeasure (M i) := by rintro (i | i) <;> simp only [M, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  let e : ℕ → ℕ ⊕ ℕ := fun k => (σ k).elim (Sum.inr k) Sum.inl
  have he : Function.Injective e := fun k l h => by
    simp only [e] at h
    rcases hk : σ k with _ | a <;> rcases hl : σ l with _ | b <;> rw [hk, hl] at h <;> simp only [Option.elim, reduceCtorEq] at h
    · exact Sum.inr.inj h
    · exact hσ k l a hk (by rw [hl, Sum.inl.inj h])
  let G : ℕ → S → C := fun k => (σ k).elim (fun _ => c₀) fun _ => R k
  have hG : ∀ k, Measurable (G k) := fun k => by
    simp only [G]; rcases σ k with _ | a
    · exact measurable_const
    · exact hR k
  have h1 : (Measure.infinitePi M).map (fun ω k => ω (Sum.inl k)) = Measure.infinitePi μ := Measure.map_infinitePi_infinitePi_of_inj Sum.inl_injective
  have h2 := Measure.map_infinitePi_infinitePi_of_inj (P := M) he
  have mL : Measurable fun (s : ℕ → S) k => (σ k).elim c₀ fun a => R k (s a) := measurable_pi_iff.2 fun k => by
    rcases σ k with _ | a
    · exact measurable_const
    · exact (hR k).comp (measurable_pi_apply a)
  rw [← h1, Measure.map_map mL (measurable_pi_iff.2 fun k => measurable_pi_apply _)]
  have h3 : ((fun (s : ℕ → S) k => (σ k).elim c₀ fun a => R k (s a)) ∘ fun (ω : ℕ ⊕ ℕ → S) k => ω (Sum.inl k)) = (fun s k => G k (s k)) ∘ fun ω k => ω (e k) := by
    funext ω k
    simp only [Function.comp_apply, G, e]
    rcases σ k with _ | a <;> rfl
  have mG : Measurable fun (s : ℕ → S) k => G k (s k) := measurable_pi_iff.2 fun k => (hG k).comp (measurable_pi_apply k)
  have mE : Measurable fun (ω : ℕ ⊕ ℕ → S) k => ω (e k) := measurable_pi_iff.2 fun k => measurable_pi_apply _
  rw [h3, ← Measure.map_map mG mE, h2,
    Measure.infinitePi_map_pi _ hG]
  congr 1; funext k
  simp only [G, e, M]
  rcases σ k with _ | a
  · simp only [Option.elim, Sum.elim_inr]; rw [Measure.map_const, measure_univ, one_smul]
  · rfl

end CriticalFK.P1990
#print axioms CriticalFK.P1990.product_ac
#print axioms CriticalFK.P1990.partner_law
