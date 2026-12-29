import CriticalFK.S41StatementsFirst
import MoT.S04J0
import MoT.S15O1C
import MoT.POIA

/-! P287, 4: chains up to a level as Poisson processes: total sizes, Laplace transform, Mecke's formula. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P287
open CriticalFK.S41

/-- Sum of a size over the entries. -/
def tot {X : Type} (p : X → ℝ≥0∞) (r : RawChain X) : ℝ≥0∞ := ∑' n, (r n).elim 0 fun q => p q.2

theorem chainLen_eq (γ : ℝ) (s : Side) (r : RawChain HField) : chainLen γ s r = tot (len γ s) r := rfl

/-- The Poisson chain with beads of law `ν`. -/
def PC (ν : Measure HField) [SFinite ν] : Measure (RawChain HField) := poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod ν)
instance (ν : Measure HField) [SFinite ν] : IsProbabilityMeasure (PC ν) := by unfold PC; infer_instance

theorem measurable_tot {X : Type} [MeasurableSpace X] {p : X → ℝ≥0∞} (hp : Measurable p) : Measurable (tot p) :=
  Measurable.tsum fun n => (S04J0.measurable_elim 0 (hp.comp measurable_snd)).comp (measurable_pi_apply n)

theorem measurable_lab {X : Type} [MeasurableSpace X] (n : ℕ) : Measurable fun r : RawChain X => lab r n := by
  have e : (fun r : RawChain X => lab r n) = (fun o : Option (ℝ × X) => o.elim 0 Prod.fst) ∘ fun r => r n := by
    funext r; simp only [lab, Function.comp]; cases r n <;> rfl
  rw [e]
  exact (S04J0.measurable_elim (0 : ℝ) measurable_fst).comp (measurable_pi_apply n)

theorem measurable_upTo {X : Type} [MeasurableSpace X] : Measurable fun q : ℝ × RawChain X => upTo q.1 q.2 := by
  refine measurable_pi_iff.2 fun n => ?_
  exact Measurable.ite (measurableSet_le ((measurable_lab n).comp measurable_snd) measurable_fst)
    ((measurable_pi_apply n).comp measurable_snd) measurable_const

theorem elim_upTo {X : Type} (u : ℝ) (r : RawChain X) (n : ℕ) (f : ℝ × X → ℝ≥0∞) :
    (upTo u r n).elim 0 f = (r n).elim 0 fun q => if q.1 ≤ u then f q else 0 := by
  unfold upTo
  rcases h : r n with _ | q
  · simp
  · have : lab r n = q.1 := by simp [lab, h]
    rw [this]
    split_ifs with h2 <;> simp [h2]

theorem sum_upTo {X : Type} [MeasurableSpace X] (u : ℝ) (r : RawChain X) {f : ℝ × X → ℝ≥0∞} (hf : Measurable f) :
    ∑' n, (upTo u r n).elim 0 f = ∫⁻ x, (if x.1 ≤ u then f x else 0) ∂pointMeasure r := by
  rw [S04J0.lintegral_pointMeasure r (Measurable.ite (measurableSet_le measurable_fst measurable_const) hf measurable_const)]
  exact tsum_congr fun n => elim_upTo u r n f

theorem tot_upTo {X : Type} [MeasurableSpace X] (u : ℝ) (r : RawChain X) {p : X → ℝ≥0∞} (hp : Measurable p) :
    tot p (upTo u r) = ∫⁻ x, (if x.1 ≤ u then p x.2 else 0) ∂pointMeasure r := sum_upTo u r (hp.comp measurable_snd)

variable {ν : Measure HField} [SigmaFinite ν]

theorem lint_label {u : ℝ} (g : HField → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x, (if x.1 ≤ u then g x.2 else 0) ∂(volume.restrict (Ioi (0 : ℝ))).prod ν = ENNReal.ofReal u * ∫⁻ y, g y ∂ν := by
  have hm : Measurable fun x : ℝ × HField => if x.1 ≤ u then g x.2 else 0 :=
    Measurable.ite (measurableSet_le measurable_fst measurable_const) (hg.comp measurable_snd) measurable_const
  rw [lintegral_prod _ hm.aemeasurable]
  have e : ∀ s : ℝ, ∫⁻ y, (if s ≤ u then g y else 0) ∂ν = (Iic u).indicator (fun _ => ∫⁻ y, g y ∂ν) s := by
    intro s; by_cases h : s ≤ u <;> simp [h]
  simp only [e]
  rw [lintegral_indicator measurableSet_Iic, lintegral_const, Measure.restrict_restrict measurableSet_Iic, Measure.restrict_apply_univ,
    Iic_inter_Ioi, Real.volume_Ioc, sub_zero, mul_comm]

/-- **Laplace transform** of a total size up to the level `u`. -/
theorem lap_tot {p : HField → ℝ≥0∞} (hp : Measurable p) (u : ℝ) :
    ∫⁻ r, POIA.nexp (tot p (upTo u r)) ∂PC ν = POIA.nexp (ENNReal.ofReal u * ∫⁻ y, (1 - POIA.nexp (p y)) ∂ν) := by
  simp_rw [tot_upTo u _ hp]
  have hf : Measurable fun x : ℝ × HField => if x.1 ≤ u then p x.2 else 0 :=
    Measurable.ite (measurableSet_le measurable_fst measurable_const) (hp.comp measurable_snd) measurable_const
  rw [PC, POIA.laplace (S04J0.isPoisson_poissonSeq _) hf, ← lint_label (u := u) (fun y => 1 - POIA.nexp (p y)) (measurable_const.sub (POIA.continuous_nexp.measurable.comp hp))]
  congr 1
  refine lintegral_congr fun x => ?_
  by_cases h : x.1 ≤ u <;> simp [h]

abbrev E2 : Type := ℝ≥0∞ × ℝ≥0∞

/-- Two total sizes up to the level `u`. -/
def Z (p : HField → E2) (q : ℝ × RawChain HField) : E2 := (tot (fun h => (p h).1) (upTo q.1 q.2), tot (fun h => (p h).2) (upTo q.1 q.2))

theorem measurable_Z {p : HField → E2} (hp : Measurable p) : Measurable (Z p) :=
  ((measurable_tot hp.fst).comp measurable_upTo).prodMk ((measurable_tot hp.snd).comp measurable_upTo)

/-- `∫_0^∞ u du Law(Z_u)`. -/
def massZ (ν : Measure HField) [SFinite ν] (p : HField → E2) : Measure E2 :=
  (((volume.restrict (Ioi (0 : ℝ))).withDensity ENNReal.ofReal).prod (PC ν)).map (Z p)

theorem lint_massZ {p : HField → E2} (hp : Measurable p) {h : E2 → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ z, h z ∂massZ ν p = ∫⁻ u in Ioi 0, ENNReal.ofReal u * ∫⁻ r, h (Z p (u, r)) ∂PC ν := by
  have h1 := hh.comp (measurable_Z hp)
  rw [massZ, lintegral_map hh (measurable_Z hp), lintegral_prod (fun q => h (Z p q)) h1.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ ENNReal.measurable_ofReal (Measurable.lintegral_prod_right' (f := fun q => h (Z p q)) h1)]
  rfl

/-- **Mecke's formula** for the chain up to `u`, integrated over `u`. -/
theorem mecke_chain {p : HField → E2} (hp : Measurable p) {g : HField × E2 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u in Ioi (0 : ℝ), ∫⁻ r, (∑' n, (upTo u r n).elim 0 fun q => g (q.2, Z p (u, r))) ∂PC ν =
      ∫⁻ y, ∫⁻ z, g (y, z + p y) ∂massZ ν p ∂ν := by
  have hZ := measurable_Z hp
  have hgz : ∀ y : HField, Measurable fun z : E2 => g (y, z + p y) := fun y =>
    hg.comp (measurable_const.prodMk (measurable_id.add_const _))
  have step : ∀ u ∈ Ioi (0 : ℝ), ∫⁻ r, (∑' n, (upTo u r n).elim 0 fun q => g (q.2, Z p (u, r))) ∂PC ν =
      ∫⁻ y, ENNReal.ofReal u * ∫⁻ r, g (y, Z p (u, r) + p y) ∂PC ν ∂ν := by
    intro u hu
    let i : (HField → ℝ≥0∞) → Measure (ℝ × HField) → ℝ≥0∞ := fun f n => ∫⁻ x, (if x.1 ≤ u then f x.2 else 0) ∂n
    have hle : MeasurableSet {x : ℝ × HField | x.1 ≤ u} := measurableSet_le measurable_fst measurable_const
    have him : ∀ {f : HField → ℝ≥0∞}, Measurable f → Measurable (i f) := fun hf =>
      Measure.measurable_lintegral (Measurable.ite hle (hf.comp measurable_snd) measurable_const)
    let z : Measure (ℝ × HField) → E2 := fun n => (i (fun h => (p h).1) n, i (fun h => (p h).2) n)
    have hz : Measurable z := (him hp.fst).prodMk (him hp.snd)
    have ez : ∀ r, Z p (u, r) = z (pointMeasure r) := fun r => Prod.ext (tot_upTo u r hp.fst) (tot_upTo u r hp.snd)
    let F : ℝ × HField → Measure (ℝ × HField) → ℝ≥0∞ := fun x n => if x.1 ≤ u then g (x.2, z n) else 0
    have hF : Measurable (Function.uncurry F) :=
      Measurable.ite (measurable_fst hle) (hg.comp (measurable_fst.snd.prodMk (hz.comp measurable_snd))) measurable_const
    have e1 : ∀ r, (∑' n, (upTo u r n).elim 0 fun q => g (q.2, Z p (u, r))) = ∫⁻ x, F x (pointMeasure r) ∂pointMeasure r := by
      intro r
      rw [sum_upTo u r (f := fun q => g (q.2, Z p (u, r))) (hg.comp (measurable_snd.prodMk measurable_const)), ez r]
    simp_rw [e1]
    refine (POIA.mecke (S04J0.isPoisson_poissonSeq _) S04J0.measurable_pointMeasure.aemeasurable hF).trans ?_
    have hG : Measurable fun y => ∫⁻ r, g (y, Z p (u, r) + p y) ∂PC ν := by
      refine Measurable.lintegral_prod_right' (f := fun q : HField × RawChain HField => g (q.1, Z p (u, q.2) + p q.1)) ?_
      exact hg.comp (measurable_fst.prodMk ((hZ.comp (measurable_const.prodMk measurable_snd)).add (hp.comp measurable_fst)))
    rw [lintegral_const_mul _ hG, ← lint_label (u := u) (fun y => ∫⁻ r, g (y, Z p (u, r) + p y) ∂PC ν) hG]
    refine lintegral_congr fun x => ?_
    by_cases h : x.1 ≤ u
    · rw [ite_eq_left h]
      refine lintegral_congr fun r => ?_
      simp only [F, h, ite_true]
      congr 2
      rw [ez r]
      have hi : ∀ {f : HField → ℝ≥0∞}, Measurable f → i f (pointMeasure r + Measure.dirac x) = i f (pointMeasure r) + f x.2 := by
        intro f hf
        show ∫⁻ x, _ ∂(_ + _) = _
        rw [lintegral_add_measure, lintegral_dirac' x (f := fun a : ℝ × HField => if a.1 ≤ u then f a.2 else 0) (Measurable.ite hle (hf.comp measurable_snd) measurable_const), ite_eq_left h]
      exact Prod.ext (hi hp.fst) (hi hp.snd)
    · simp [F, h]
  rw [setLIntegral_congr_fun measurableSet_Ioi step, lintegral_lintegral_swap]
  · exact lintegral_congr fun y => (lint_massZ hp (hgz y)).symm
  · refine Measurable.aemeasurable ((ENNReal.measurable_ofReal.comp measurable_fst).mul ?_)
    refine Measurable.lintegral_prod_right' (f := fun q : (ℝ × HField) × RawChain HField => g (q.1.2, Z p (q.1.1, q.2) + p q.1.2)) ?_
    exact hg.comp (measurable_fst.snd.prodMk ((hZ.comp (measurable_fst.fst.prodMk measurable_snd)).add (hp.comp measurable_fst.snd)))

end CriticalFK.P287
