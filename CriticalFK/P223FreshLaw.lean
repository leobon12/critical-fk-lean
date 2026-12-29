import CriticalFK.P223Product
import CriticalFK.P223PoolsMarginal
import Mathlib.Probability.Independence.InfinitePi

/-! P223: for a fixed base, the samples of all callers of one copy which are read from shared seeds are independent and
have the right laws. A caller takes its sample from the slot `r`; if it falls in `V`, it is replaced by the common
sample of the slot `c`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
namespace CriticalFK.P223
open S11

variable {S : Type} [MeasurableSpace S] {V : Set S}

/-- The point on the sphere. -/
def swapPt (V : Set S) (B : Prop) (e₁ e₂ : ℂ → S) (z x : ℂ) : S := if B ∧ e₁ z ∈ V then e₂ x else e₁ z

theorem measurable_swapPt (hV : MeasurableSet V) (B : Prop) {e₁ e₂ : ℂ → S} (h₁ : Measurable e₁) (h₂ : Measurable e₂) :
    Measurable fun p : ℂ × ℂ => swapPt V B e₁ e₂ p.1 p.2 := by
  unfold swapPt
  refine Measurable.ite ?_ (h₂.comp measurable_snd) (h₁.comp measurable_fst)
  exact (MeasurableSet.const B).inter (h₁.comp measurable_fst hV)

theorem swap_law (hV : MeasurableSet V) (B : Prop) {e₁ e₂ : ℂ → S} (h₁ : Measurable e₁) (h₂ : Measurable e₂)
    {σ₁ ξ : Measure ℂ} [IsProbabilityMeasure σ₁] [IsProbabilityMeasure ξ]
    (h : B → σ₁.map e₁ V • ξ.map e₂ = (σ₁.map e₁).restrict V) :
    (σ₁.prod ξ).map (fun p => swapPt V B e₁ e₂ p.1 p.2) = σ₁.map e₁ := by
  by_cases hB : B
  swap
  · have : (fun p : ℂ × ℂ => swapPt V B e₁ e₂ p.1 p.2) = e₁ ∘ Prod.fst := by
      funext p; simp [swapPt, hB]
    rw [this, ← Measure.map_map h₁ measurable_fst, Measure.map_fst_prod]; simp
  refine Measure.ext fun W hW => ?_
  rw [Measure.map_apply (measurable_swapPt hV B h₁ h₂) hW, Measure.map_apply h₁ hW]
  have e : (fun p : ℂ × ℂ => swapPt V B e₁ e₂ p.1 p.2) ⁻¹' W = (e₁ ⁻¹' V) ×ˢ (e₂ ⁻¹' W) ∪ (e₁ ⁻¹' (W \ V)) ×ˢ univ := by
    ext p
    simp only [mem_preimage, swapPt, hB, true_and, mem_union, mem_prod, mem_univ, and_true, mem_sdiff]
    split_ifs with hp <;> simp [hp]
  have hd : Disjoint ((e₁ ⁻¹' V) ×ˢ (e₂ ⁻¹' W)) ((e₁ ⁻¹' (W \ V)) ×ˢ (univ : Set ℂ)) :=
    disjoint_left.2 fun p hp hq => hq.1.2 hp.1
  rw [e, measure_union hd ((h₁ (hW.diff hV)).prod MeasurableSet.univ), Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one]
  have h3 : σ₁ (e₁ ⁻¹' V) * ξ (e₂ ⁻¹' W) = σ₁ (e₁ ⁻¹' (W ∩ V)) := by
    have := congrArg (fun μ : Measure S => μ W) (h hB)
    simpa [Measure.restrict_apply hW, Measure.map_apply h₁ (hW.inter hV), Measure.map_apply h₂ hW, Measure.map_apply h₁ hV]
      using this
  rw [h3, ← measure_union (disjoint_left.2 fun x hx hy => hy.2 hx.2) (h₁ (hW.diff hV)), ← preimage_union, inter_union_sdiff]

theorem back_law {e : ℂ → S} {inv : S → ℂ} (he : Measurable e) (hi : Measurable inv) {σ : Measure ℂ} (h : ∀ᵐ z ∂σ, inv (e z) = z) :
    (σ.map e).map inv = σ := by
  rw [Measure.map_map hi he]
  exact (Measure.map_congr h).trans Measure.map_id

variable {ι : Type}

/-- One caller: source and targets. -/
def outPt (V : Set S) (A B : Prop) (inv : S → ℂ) (e₁ e₂ : ℂ → S) (p : (ℂ × ℂ) × (ℕ → ℂ)) : ℂ × (ℕ → ℂ) :=
  if A then (inv (swapPt V B e₁ e₂ p.1.1 p.1.2), fun k => inv (e₁ (p.2 k))) else (p.1.1, p.2)

theorem measurable_outPt (hV : MeasurableSet V) (A B : Prop) {inv : S → ℂ} {e₁ e₂ : ℂ → S} (hi : Measurable inv)
    (h₁ : Measurable e₁) (h₂ : Measurable e₂) : Measurable (outPt V A B inv e₁ e₂) := by
  unfold outPt
  refine Measurable.ite (MeasurableSet.const A) ?_ (by fun_prop)
  refine (hi.comp ((measurable_swapPt hV B h₁ h₂).comp measurable_fst)).prodMk (measurable_pi_iff.2 fun k => ?_)
  exact hi.comp (h₁.comp ((measurable_pi_apply k).comp measurable_snd))

theorem out_law (hV : MeasurableSet V) (A B : Prop) {inv : S → ℂ} {e e₁ e₂ : ℂ → S} (hi : Measurable inv)
    (he : Measurable e) (h₁ : Measurable e₁) (h₂ : Measurable e₂)
    {σ σ₁ ξ : Measure ℂ} [IsProbabilityMeasure σ] [IsProbabilityMeasure σ₁] [IsProbabilityMeasure ξ]
    (h0 : ¬ A → σ₁ = σ) (hA : A → (∀ᵐ z ∂σ, inv (e z) = z) ∧ σ₁.map e₁ = σ.map e)
    (hB : A → B → σ.map e V • ξ.map e₂ = (σ.map e).restrict V) :
    ((σ₁.prod ξ).prod (Measure.infinitePi fun _ : ℕ => σ₁)).map (outPt V A B inv e₁ e₂) =
      σ.prod (Measure.infinitePi fun _ : ℕ => σ) := by
  by_cases hA' : A
  swap
  · have e : outPt V A B inv e₁ e₂ = Prod.map Prod.fst id := by funext p; simp [outPt, hA']; rfl
    rw [e, ← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_id, Measure.map_fst_prod, h0 hA']
    simp
  obtain ⟨hinv, hm⟩ := hA hA'
  have hs := measurable_swapPt (V := V) hV B h₁ h₂
  have hT : Measurable fun (t : ℕ → ℂ) k => inv (e₁ (t k)) :=
    measurable_pi_iff.2 fun k => hi.comp (h₁.comp (measurable_pi_apply k))
  have e' : outPt V A B inv e₁ e₂ = Prod.map (inv ∘ fun p : ℂ × ℂ => swapPt V B e₁ e₂ p.1 p.2) (fun t k => inv (e₁ (t k))) := by
    funext p; simp [outPt, hA']; rfl
  rw [e', ← Measure.map_prod_map _ _ (hi.comp hs) hT, ← Measure.map_map hi hs,
    swap_law hV B h₁ h₂ (fun b => by rw [hm, hB hA' b]), hm, back_law he hi hinv,
    Measure.infinitePi_map_pi (μ := fun _ : ℕ => σ₁) (f := fun _ z => inv (e₁ z)) fun _ => hi.comp h₁]
  have : σ₁.map (fun z => inv (e₁ z)) = σ := by
    rw [show (fun z => inv (e₁ z)) = inv ∘ e₁ from rfl, ← Measure.map_map hi h₁, hm, back_law he hi hinv]
  rw [this]

/-- **All callers of one copy.** -/
theorem fresh_law (hV : MeasurableSet V) {A B : ℕ → Prop} {i r c : ℕ → ι} (hr : r.Injective) (hc : c.Injective)
    {inv : ι → S → ℂ} {e : ι → ℂ → S} (hi : ∀ j, Measurable (inv j)) (he : ∀ j, Measurable (e j))
    (σ ξ : ι → Measure ℂ) [∀ j, IsProbabilityMeasure (σ j)] [∀ j, IsProbabilityMeasure (ξ j)]
    (h0 : ∀ n, ¬ A n → r n = i n) (hA : ∀ n, A n → (∀ᵐ z ∂σ (i n), inv (i n) (e (i n) z) = z) ∧
      (σ (r n)).map (e (r n)) = (σ (i n)).map (e (i n)))
    (hB : ∀ n, A n → B n → (σ (i n)).map (e (i n)) V • (ξ (c n)).map (e (c n)) = ((σ (i n)).map (e (i n))).restrict V) :
    (((Measure.infinitePi σ).prod (Measure.infinitePi ξ)).prod
      (Measure.infinitePi fun j => Measure.infinitePi fun _ : ℕ => σ j)).map
      (fun p n => outPt V (A n) (B n) (inv (i n)) (e (r n)) (e (c n)) ((p.1.1 (r n), p.1.2 (c n)), p.2 (r n))) =
      Measure.infinitePi fun n => (σ (i n)).prod (Measure.infinitePi fun _ : ℕ => σ (i n)) := by
  set τ : ι → Measure (ℕ → ℂ) := fun j => Measure.infinitePi fun _ : ℕ => σ j with hτ
  have go : ∀ n, Measurable (outPt V (A n) (B n) (inv (i n)) (e (r n)) (e (c n))) := fun n =>
    measurable_outPt hV _ _ (hi _) (he _) (he _)
  have e1 : (fun (p : ((ι → ℂ) × (ι → ℂ)) × (ι → ℕ → ℂ)) n =>
      outPt V (A n) (B n) (inv (i n)) (e (r n)) (e (c n)) ((p.1.1 (r n), p.1.2 (c n)), p.2 (r n))) =
      (fun (x : ℕ → (ℂ × ℂ) × (ℕ → ℂ)) n => outPt V (A n) (B n) (inv (i n)) (e (r n)) (e (c n)) (x n)) ∘
      (fun (p : (ℕ → ℂ × ℂ) × (ℕ → ℕ → ℂ)) n => (p.1 n, p.2 n)) ∘
      Prod.map ((fun (p : (ℕ → ℂ) × (ℕ → ℂ)) n => (p.1 n, p.2 n)) ∘
        Prod.map (fun (x : ι → ℂ) n => x (r n)) (fun (x : ι → ℂ) n => x (c n))) (fun (x : ι → ℕ → ℂ) n => x (r n)) := rfl
  have m1 : Measurable fun (x : ι → ℂ) n => x (r n) := by fun_prop
  have m2 : Measurable fun (x : ι → ℂ) n => x (c n) := by fun_prop
  have m3 : Measurable fun (x : ι → ℕ → ℂ) n => x (r n) := measurable_pi_iff.2 fun n => measurable_pi_apply (r n)
  have m4 : Measurable fun (p : (ℕ → ℂ) × (ℕ → ℂ)) n => (p.1 n, p.2 n) := by fun_prop
  have m5 : Measurable fun (p : (ℕ → ℂ × ℂ) × (ℕ → ℕ → ℂ)) n => (p.1 n, p.2 n) :=
    measurable_pi_iff.2 fun n => ((measurable_pi_apply n).comp measurable_fst).prodMk ((measurable_pi_apply n).comp measurable_snd)
  have m6 : Measurable fun (x : ℕ → (ℂ × ℂ) × (ℕ → ℂ)) n => outPt V (A n) (B n) (inv (i n)) (e (r n)) (e (c n)) (x n) :=
    measurable_pi_iff.2 fun n => (go n).comp (measurable_pi_apply n)
  have m7 := m4.comp (m1.prodMap m2)
  rw [e1, ← Measure.map_map m6 (m5.comp (m7.prodMap m3)), ← Measure.map_map m5 (m7.prodMap m3),
    ← Measure.map_prod_map _ _ m7 m3, ← Measure.map_map m4 (m1.prodMap m2), ← Measure.map_prod_map _ _ m1 m2,
    Measure.map_infinitePi_infinitePi_of_inj hr, Measure.map_infinitePi_infinitePi_of_inj hc,
    Measure.map_infinitePi_infinitePi_of_inj hr, infinitePi_zip, infinitePi_zip, Measure.infinitePi_map_pi _ go]
  congr 1
  funext n
  exact out_law hV (A n) (B n) (hi _) (he _) (he _) (he _) (fun h => by rw [h0 n h]) (hA n) (hB n)

end CriticalFK.P223
