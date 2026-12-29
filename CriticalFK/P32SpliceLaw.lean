import CriticalFK.P32ProcessLaw
import CriticalFK.F04PairMarkov
import MoT.S32LMD
import BrownianMotion.StochasticIntegral.Cadlag

/-! A finite reversed Cauchy path, continued independently, is again Cauchy. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P32.Splice
open MoT.Lev ProcessLaw

def past (q : ℝ≥0) (x : ℝ≥0 → ℝ) (v : ℝ≥0) : ℝ := x (q - v) - x q
def stop (q : ℝ≥0) (x : ℝ≥0 → ℝ) (v : ℝ≥0) : ℝ := x (min v q)
def after (q : ℝ≥0) (x : ℝ≥0 → ℝ) (v : ℝ≥0) : ℝ := x (q + v) - x q
def glue (q : ℝ≥0) (p : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) (v : ℝ≥0) : ℝ :=
  p.1 (min v q) + p.2 (v - q)
def back (q : ℝ≥0) (x y : ℝ≥0 → ℝ) (v : ℝ≥0) : ℝ :=
  MoT.S32L6C.back x 0 q v - (x q - x 0) + y (v - q)

lemma measurable_past (q : ℝ≥0) : Measurable (past q) :=
  Measurable.of_eval fun v => (measurable_pi_apply _).sub (measurable_pi_apply _)
lemma measurable_stop (q : ℝ≥0) : Measurable (stop q) :=
  Measurable.of_eval fun v => measurable_pi_apply _
lemma measurable_after (q : ℝ≥0) : Measurable (after q) :=
  Measurable.of_eval fun v => (measurable_pi_apply _).sub (measurable_pi_apply _)
lemma measurable_glue (q : ℝ≥0) : Measurable (glue q) :=
  Measurable.of_eval fun v =>
    ((measurable_pi_apply _).comp measurable_fst).add ((measurable_pi_apply _).comp measurable_snd)

lemma glue_stop_after (q : ℝ≥0) (x : ℝ≥0 → ℝ) :
    glue q (stop q x, after q x) = x := by
  funext v
  rcases le_total v q with h | h
  · simp [glue, stop, after, min_eq_left h, tsub_eq_zero_of_le h]
  · simp [glue, stop, after, min_eq_right h, add_tsub_cancel_of_le h]

lemma back_cadlag {q : ℝ≥0} {x y : ℝ≥0 → ℝ} (hx : IsCadlag x) (hy : IsCadlag y) :
    IsCadlag (back q x y) := by
  have hh := hy.comp_of_monotone_of_continuous (fun s t h => tsub_le_tsub_right h q)
    (continuous_id.sub continuous_const)
  exact ((MoT.S32L6C.back_cadlag hx 0 q).sub IsCadlag.const).add hh

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → ℝ}

lemma past_law (hX : IsLevy X P) (hm : ∀ t, Measurable (X t))
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P) (q : ℝ≥0) :
    IdentDistrib (fun ω => past q (path X ω)) (fun ω => stop q (path X ω)) P P := by
  have hneg : IsLevy (fun t ω => -X t ω) P := by
    simpa only [neg_one_mul] using F04.Transfer.levy_scale hX (-1)
  have hh := MoT.S32L1B.reversal (fun t => (hm t).neg) hneg q
  have hn := (CauchyRecords.neg_ident hX hLaw).comp (measurable_stop q)
  convert hh.trans hn using 1 <;> ext ω v <;> simp [past, stop, path] <;> ring

lemma stop_after_indep (hX : IsLevy X P) (hm : ∀ t, Measurable (X t)) (q : ℝ≥0) :
    IndepFun (fun ω => stop q (path X ω)) (fun ω => after q (path X ω)) P := by
  have hh := F04.Markov.scalar_past_future hX hm q
  exact hh.comp (Measurable.of_eval fun v => measurable_pi_apply
    (⟨min v q, show min v q ≤ q from min_le_right v q⟩ : Iic q))
    measurable_id

lemma raw_back_law (hX : IsLevy X P) (hm : ∀ t, Measurable (X t))
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P) (q : ℝ≥0) :
    IdentDistrib (fun p : Ω × Ω => glue q (past q (path X p.1), path X p.2))
      (path X) (P.prod P) P := by
  have hmX : Measurable (path X) := Measurable.of_eval hm
  have hp := (ident_fst (Q := P) ((measurable_past q).comp hmX)).trans (past_law hX hm hLaw q)
  have hf := (ident_snd (P := P) hmX).trans (F04.Markov.ident_after hX q).symm
  have hj := independent_pair_law hp hf
    (indepFun_prod ((measurable_past q).comp hmX) hmX) (stop_after_indep hX hm q)
  convert hj.comp (measurable_glue q) using 1
  · rfl
  · exact (funext fun ω => glue_stop_after q (path X ω)).symm

lemma measurable_back (hm : ∀ t, Measurable (X t)) (hc : ∀ ω, IsCadlag (path X ω))
    (q : ℝ≥0) : Measurable (fun p : Ω × Ω => back q (path X p.1) (path X p.2)) := by
  have hb := MoT.S32LM.meas_back hm hc (measurable_const (a := (0 : ℝ≥0)))
    (measurable_const (a := q))
  exact Measurable.of_eval fun v =>
    ((((measurable_pi_apply v).comp hb).sub ((hm q).sub (hm 0))).comp measurable_fst).add
      ((hm (v - q)).comp measurable_snd)

lemma back_law (hX : IsLevy X P) (hm : ∀ t, Measurable (X t))
    (hc : ∀ ω, IsCadlag (path X ω))
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P) (q : ℝ≥0) :
    IdentDistrib (fun p : Ω × Ω => back q (path X p.1) (path X p.2))
      (path X) (P.prod P) P := by
  refine (modification (measurable_back hm hc q)
    ((measurable_glue q).comp (((measurable_past q).comp
      ((Measurable.of_eval hm).comp measurable_fst)).prodMk
      ((Measurable.of_eval hm).comp measurable_snd))) ?_).trans (raw_back_law hX hm hLaw q)
  intro v
  have mf : MeasurePreserving Prod.fst (P.prod P) P := measurePreserving_fst
  filter_upwards [mf.quasiMeasurePreserving.ae (F04.Jumps.no_fixed_jump hX (q - v))]
    with p hp
  change back q (path X p.1) (path X p.2) v = glue q (past q (path X p.1), path X p.2) v
  change Function.leftLim (path X p.1) (q - v) = X (q - v) p.1 at hp
  by_cases hv : v < q
  · simp only [back, MoT.S32L6C.back, tsub_zero, if_pos hv, glue, past,
      min_eq_left hv.le, hp, path]
    ring
  · simp only [back, MoT.S32L6C.back, tsub_zero, if_neg hv, glue, past, path,
      min_eq_right (not_lt.1 hv), tsub_self]
    ring

lemma back_levy (hX : IsLevy X P) (hm : ∀ t, Measurable (X t))
    (hc : ∀ ω, IsCadlag (path X ω))
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P) (q : ℝ≥0) :
    IsLevy (fun v (p : Ω × Ω) => back q (path X p.1) (path X p.2) v) (P.prod P) := by
  apply levy_of_ident hX hm (fun v => (measurable_pi_apply v).comp (measurable_back hm hc q))
    (back_law hX hm hc hLaw q).symm
  exact .of_forall fun p => back_cadlag (hc p.1) (hc p.2)

#print axioms back_law
#print axioms back_levy
end CriticalFK.P32.Splice
