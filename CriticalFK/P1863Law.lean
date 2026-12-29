import CriticalFK.K13Law
import CriticalFK.K13Sample
import CriticalFK.P229Mix
import IGBlueprint.Lib.N6_4Product

/-! P1863, part 3: source and targets of one caller can be drawn again. A Borel set of data which has probability 0 for the ends of one
caller, whatever the rest is, has probability 0 for the exploration. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1863
open K13

variable {Λ : Measure Input} [IsProbabilityMeasure Λ] {q : Kernel Input Data}

/-- One coordinate of a product of laws is drawn again. -/
theorem pi_null {X : Type} [MeasurableSpace X] (μ : ℕ → Measure X) [∀ n, IsProbabilityMeasure (μ n)] (n : ℕ) {S : Set (ℕ → X)}
    (hS : MeasurableSet S) (h : ∀ e, μ n {x | Function.update e n x ∈ S} = 0) : Measure.infinitePi μ S = 0 := by
  have hu : Measurable fun p : X × (ℕ → X) => Function.update p.2 n p.1 := by
    refine Measurable.of_eval fun a => ?_
    by_cases ha : a = n
    · subst ha; simp only [Function.update_self]; exact measurable_fst
    · simp only [Function.update_of_ne ha]; exact (measurable_pi_apply a).comp measurable_snd
  have e := IGBlueprint.Lib.N6_4.infinitePi_eq_map_update μ μ n fun _ _ => rfl
  have e' : Measure.infinitePi μ = ((μ n).prod (Measure.infinitePi μ)).map fun p => Function.update p.2 n p.1 := by
    convert e using 3
    congr!
  rw [e', Measure.map_apply hu hS, Measure.prod_apply_symm (hu hS)]
  exact (lintegral_congr fun y => h y).trans lintegral_zero

theorem ends_law_prob (d : Base) (n : ℕ) : IsProbabilityMeasure (S11.callerEndpointLaw (alone (withBase d)).1 0 n) := P227.endpointLaw_prob 0 _

theorem fresh_null (d : Base) (n : ℕ) {N : Set Data} (hN : MeasurableSet N)
    (h : ∀ (e : ℕ → S11.CallerEndpoints) (ρ : Sph), S11.callerEndpointLaw (alone (withBase d)).1 0 n {x | ((d,Function.update e n x),ρ) ∈ N} = 0) :
    freshLaw d {s | ((d,s.1),s.2) ∈ N} = 0 := by
  have hp := ends_law_prob d
  have := point_prob d (rootCaller (withBase d) true)
  have := ends_prob d
  have hm : Measurable fun s : (ℕ → S11.CallerEndpoints) × Sph => (((d,s.1),s.2) : Data) := by fun_prop
  rw [fresh_eq]
  show ((endsLaw d).prod (pointLaw d (rootCaller (withBase d) true))) ((fun s : (ℕ → S11.CallerEndpoints) × Sph => (((d,s.1),s.2) : Data)) ⁻¹' N) = 0
  rw [Measure.prod_apply_symm (hm hN)]
  refine (lintegral_congr fun ρ => ?_).trans lintegral_zero
  exact pi_null _ n ((hm.comp (measurable_id.prodMk measurable_const)) hN) fun e => h e ρ

/-- **What has probability 0 for the ends of the caller n, whatever the rest is, does not happen.** -/
theorem ae_avoid (hq : IsExploration q Λ) (n : ℕ) {N : Set Data} (hN : MeasurableSet N)
    (h : ∀ (d : Base) (e : ℕ → S11.CallerEndpoints) (ρ : Sph),
      S11.callerEndpointLaw (alone (withBase d)).1 0 n {x | ((d,Function.update e n x),ρ) ∈ N} = 0) :
    ∀ᵐ r ∂(Λ ⊗ₘ q), r.2 ∉ N := by
  have := hq.markov
  have hκ : AEMeasurable freshPair ((Λ ⊗ₘ q).map fun r => (r.1.2.1,r.2.1.1)) := by
    refine freshPair_ae (AEMeasurable.comp_measurable (g := fun d : Base => rootCaller (withBase d) true) ?_ measurable_snd)
    have h3 := hq.root
    rw [← Measure.snd_compProd, Measure.snd, Measure.map_map measurable_fst.fst measurable_snd] at h3
    rwa [Measure.map_map measurable_snd (measurable_fst.snd.fst.prodMk measurable_snd.fst.fst)]
  have hS : MeasurableSet {c : Sphered × Data | c.2 ∉ N} := measurable_snd hN.compl
  have h1 : ∀ᵐ c ∂((Λ ⊗ₘ q).map fun r => (r.1.2.1,r.2.1.1)).bind freshPair, c ∈ {c : Sphered × Data | c.2 ∉ N} := by
    refine P229.ae_bind hκ hS (ae_of_all _ fun e => ?_)
    have hm : Measurable fun s : (ℕ → S11.CallerEndpoints) × Sph => ((e.1,((e.2,s.1),s.2)) : Sphered × Data) := by fun_prop
    refine (ae_map_iff hm.aemeasurable hS).2 ?_
    exact measure_eq_zero_iff_ae_notMem.1 (fresh_null e.2 n hN (h e.2))
  have h2 : ((Λ ⊗ₘ q).map fun r => (r.1.2.1,r.2)) = ((Λ ⊗ₘ q).map fun r => (r.1.2.1,r.2.1.1)).bind freshPair := hq.fresh
  rw [← h2] at h1
  exact ae_of_ae_map (f := fun r : Input × Data => (r.1.2.1,r.2)) (by fun_prop) h1

end CriticalFK.P1863
