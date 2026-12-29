import CriticalFK.P599Kernel
import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.ProductMeasure

/-! Two general tools for `SurfaceFamilyExists`: a diagonal which is a subsequence of every step, and a
coupling of countably many standard Borel spaces over one common input. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical unitInterval
namespace CriticalFK.P599

/-- The step e keeps the first e places, so the diagonal is a subsequence of every step. -/
theorem diagonal {S ρ : ℕ → ℕ → ℕ} (h0 : StrictMono (S 0)) (hρ : ∀ e, StrictMono (ρ e))
    (hfix : ∀ e, ∀ j < e, ρ e j = j) (hS : ∀ e, S (e+1) = S e ∘ ρ e) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ e, ∃ s, StrictMono s ∧ t = S (e+1) ∘ s := by
  have hmono : ∀ e, StrictMono (S e) := fun e => by
    induction e with
    | zero => exact h0
    | succ e ih => rw [hS]; exact ih.comp (hρ e)
  have hstep : ∀ e, ∀ j < e, S (e+1) j = S e j := fun e j hj => by
    rw [hS, Function.comp_apply, hfix e j hj]
  have hkeep : ∀ j d, S (j+1+d) j = S (j+1) j := fun j d => by
    induction d with
    | zero => rfl
    | succ d ih => rw [← add_assoc, hstep _ _ (by omega), ih]
  have hrange : ∀ e d, range (S (e+d)) ⊆ range (S e) := fun e d => by
    induction d with
    | zero => exact subset_rfl
    | succ d ih => rw [← add_assoc, hS]; exact (range_comp_subset_range _ _).trans ih
  let t : ℕ → ℕ := fun j => S (j+1) j
  have ht : StrictMono t := strictMono_nat_of_lt_succ fun j => by
    change S (j+1) j < S (j+1+1) (j+1)
    rw [← hstep (j+1) j (by omega)]
    exact hmono _ (by omega)
  refine ⟨t,ht,fun e => ?_⟩
  have hin : ∀ j, t j ∈ range (S (e+1)) := fun j => by
    rcases le_total j e with h | h
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
      exact ⟨j,by
        change S (j + d + 1) j = S (j+1) j
        rw [show j + d + 1 = j + 1 + d by omega]; exact hkeep j d⟩
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
      exact hrange (e+1) d ⟨e+d,by
        change S (e + 1 + d) (e+d) = S (e+d+1) (e+d)
        rw [show e + 1 + d = e + d + 1 by omega]⟩
  choose s hs using hin
  exact ⟨s,fun i j hij => (hmono (e+1)).lt_iff_lt.1 (by rw [hs,hs]; exact ht hij),
    funext fun j => (hs j).symm⟩

/-- One sample space for countably many standard Borel spaces with the same law of the input: given the
input they are drawn independently, with uniform variables. -/
theorem couple {X : Type} [MeasurableSpace X] [MeasurableEq X] (Λ : Measure X)
    [IsProbabilityMeasure Λ] (Ω : ℕ → Type) [∀ e, MeasurableSpace (Ω e)] [∀ e, StandardBorelSpace (Ω e)]
    (P : ∀ e, Measure (Ω e)) [∀ e, IsProbabilityMeasure (P e)] (φ : ∀ e, Ω e → X)
    (hφ : ∀ e, AEMeasurable (φ e) (P e)) (hΛ : ∀ e, (P e).map (φ e) = Λ) :
    ∃ (μ : Measure (X × (ℕ → I))) (ψ : ∀ e, X × (ℕ → I) → Ω e), ∀ e,
      MeasurePreserving (ψ e) μ (P e) ∧ ∀ᵐ ω ∂μ, φ e (ψ e ω) = ω.1 := by
  have hne : ∀ e, Nonempty (Ω e) := fun e => nonempty_of_isProbabilityMeasure (P e)
  let κ : ∀ e, Kernel X (Ω e) := fun e => condDistrib id (φ e) (P e)
  choose f hf hfκ using fun e => Kernel.exists_measurable_map_eq_unitInterval (κ e)
  let μ : Measure (X × (ℕ → I)) := Λ.prod (Measure.infinitePi fun _ => (volume : Measure I))
  refine ⟨μ,fun e ω => f e ω.1 (ω.2 e),fun e => ?_⟩
  have hF : Measurable fun q : X × I => (q.1,f e q.1 q.2) := measurable_fst.prodMk (hf e)
  have hE : Measurable fun ω : X × (ℕ → I) => (ω.1,ω.2 e) := by fun_prop
  have h1 : μ.map (fun ω => (ω.1,ω.2 e)) = Λ.prod volume := by
    have h := Measure.map_prod_map Λ (Measure.infinitePi fun _ : ℕ => (volume : Measure I))
      measurable_id (measurable_pi_apply e)
    rw [Measure.map_id, Measure.infinitePi_map_eval] at h
    exact h.symm
  have h2 : (Λ.prod volume).map (fun q : X × I => (q.1,f e q.1 q.2)) =
      (P e).map fun w => (φ e w,w) := by
    have h3 := bind_map_pair Λ (Kernel.const X (volume : Measure I)) hF
    have h4 := bind_map_pair Λ (κ e) (f := fun q : X × Ω e => q) measurable_id
    rw [Measure.compProd_const] at h3
    rw [← h3]
    have h5 : ∀ v, ((Kernel.const X (volume : Measure I)) v).map (fun s => (v,f e v s)) =
        (κ e v).map fun w => (v,w) := fun v => by
      have hv : Measurable (f e v) := (hf e).comp measurable_prodMk_left
      rw [Kernel.const_apply, ← hfκ e v, Measure.map_map measurable_prodMk_left hv]; rfl
    simp only [h5]
    rw [h4, Measure.map_id', ← hΛ e]
    exact compProd_map_condDistrib (hφ e) aemeasurable_id
  have h3 : μ.map (fun ω => (ω.1,f e ω.1 (ω.2 e))) = (P e).map fun w => (φ e w,w) := by
    rw [← h2, ← h1, Measure.map_map hF hE]; rfl
  have hψ : MeasurePreserving (fun ω : X × (ℕ → I) => f e ω.1 (ω.2 e)) μ (P e) := by
    refine ⟨(hf e).comp hE,?_⟩
    have h := congrArg (Measure.map Prod.snd) h3
    have hFE : Measurable fun ω : X × (ℕ → I) => (ω.1,f e ω.1 (ω.2 e)) := hF.comp hE
    rw [Measure.map_map measurable_snd hFE, AEMeasurable.map_map_of_aemeasurable
      measurable_snd.aemeasurable ((hφ e).prodMk aemeasurable_id')] at h
    exact h.trans Measure.map_id
  refine ⟨hψ,?_⟩
  have h4 : ∀ᵐ q ∂(P e).map (fun w => (φ e w,w)), (hφ e).mk _ q.2 = q.1 := by
    refine (ae_map_iff ((hφ e).prodMk aemeasurable_id)
      (measurableSet_eq_fun ((hφ e).measurable_mk.comp measurable_snd) measurable_fst)).2 ?_
    exact (hφ e).ae_eq_mk.mono fun w hw => hw.symm
  rw [← h3] at h4
  filter_upwards [ae_of_ae_map (hF.comp hE).aemeasurable h4,
    hψ.quasiMeasurePreserving.ae (hφ e).ae_eq_mk] with ω a b
  exact b.trans a

end CriticalFK.P599
