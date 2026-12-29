import CriticalFK.P32CauchyProcess

/-! Independence of the reversed and forward pieces and of the two coordinate constructions. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P32.Splice
open MoT.Lev ProcessLaw
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma independent_fst {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {f : Ω → A} {g : Ω → B} (mf : Measurable f) (mg : Measurable g) (hi : IndepFun f g P) :
    IndepFun (fun p : Ω × Ω => f p.1) (fun p : Ω × Ω => g p.1) (P.prod P) := by
  apply (F04.Transfer.independent_pair_map_iff measurable_fst mf mg).1
  simpa only [Measure.map_fst_prod, measure_univ, one_smul] using hi

lemma independent_snd {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {f : Ω → A} {g : Ω → B} (mf : Measurable f) (mg : Measurable g) (hi : IndepFun f g P) :
    IndepFun (fun p : Ω × Ω => f p.2) (fun p : Ω × Ω => g p.2) (P.prod P) := by
  apply (F04.Transfer.independent_pair_map_iff measurable_snd mf mg).1
  simpa only [Measure.map_snd_prod, measure_univ, one_smul] using hi

lemma independent_copies {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {f : Ω → A} {g : Ω → B} (mf : Measurable f) (mg : Measurable g) (hi : IndepFun f g P) :
    IndepFun (fun p : Ω × Ω => (f p.1, f p.2))
      (fun p : Ω × Ω => (g p.1, g p.2)) (P.prod P) :=
  F04.Independence.regroup_independent (mf.comp measurable_fst) (mg.comp measurable_fst)
    (mf.comp measurable_snd) (mg.comp measurable_snd) (independent_fst mf mg hi)
    (independent_snd mf mg hi) (indepFun_prod (mf.prodMk mg) (mf.prodMk mg))

lemma independent_add_aux {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {f : Ω → A} {g : Ω → B} {h : Ω → C}
    (mf : Measurable f) (mg : Measurable g) (mh : Measurable h) (hi : IndepFun f g P) :
    IndepFun (fun p : Ω × Ω => (f p.1, h p.2)) (fun p : Ω × Ω => g p.1) (P.prod P) := by
  have hh := F04.Independence.regroup_independent (mf.comp measurable_fst) (mg.comp measurable_fst)
    (mh.comp measurable_snd) (measurable_const (a := (0 : ℝ))) (independent_fst mf mg hi)
    (indepFun_const_right _ 0) (indepFun_prod (mf.prodMk mg) (mh.prodMk measurable_const))
  exact hh.comp measurable_id measurable_fst

variable {X Y : ℝ≥0 → Ω → ℝ}

lemma back_modification (hX : CauchyProcess X P) (q v : ℝ≥0) :
    (fun p : Ω × Ω => glue q (past q (path X p.1), path X p.2) v) =ᵐ[P.prod P]
      fun p => back q (path X p.1) (path X p.2) v := by
  have mf : MeasurePreserving Prod.fst (P.prod P) P := measurePreserving_fst
  filter_upwards [mf.quasiMeasurePreserving.ae (F04.Jumps.no_fixed_jump hX.levy (q - v))]
    with p hp
  change Function.leftLim (path X p.1) (q - v) = X (q - v) p.1 at hp
  by_cases hv : v < q
  · simp only [back, MoT.S32L6C.back, tsub_zero, ite_eq_left hv, glue, past,
      min_eq_left hv.le, hp, path]
    ring
  · simp only [back, MoT.S32L6C.back, tsub_zero, ite_eq_right hv, glue, past, path,
      min_eq_right (not_lt.1 hv), tsub_self]
    ring

lemma back_after_indep (hX : CauchyProcess X P) (q : ℝ≥0) :
    IndepFun (fun p : Ω × Ω => back q (path X p.1) (path X p.2))
      (fun p : Ω × Ω => after q (path X p.1)) (P.prod P) := by
  have hmX : Measurable (path X) := Measurable.of_eval hX.meas
  have hp : IndepFun (fun ω => past q (path X ω)) (fun ω => after q (path X ω)) P :=
    (F04.Markov.scalar_past_future hX.levy hX.meas q).comp
      (Measurable.of_eval fun v => (measurable_pi_apply
        (⟨q - v, show q - v ≤ q from tsub_le_self⟩ : Iic q)).sub
        (measurable_pi_apply (⟨q, show q ≤ q from le_rfl⟩ : Iic q))) measurable_id
  have hi := (independent_add_aux ((measurable_past q).comp hmX)
    ((measurable_after q).comp hmX) hmX hp).comp (measurable_glue q) measurable_id
  exact independent_modification (measurable_back hX.meas hX.cadlag q)
    ((measurable_after q).comp (hmX.comp measurable_fst)) hi (back_modification hX q)
    (fun _ => Filter.EventuallyEq.rfl)

def direction (e : Bool) (q : ℝ≥0) (x y : ℝ≥0 → ℝ) : ℝ≥0 → ℝ :=
  if e then back q x y else after q x
def rawDirection (e : Bool) (q : ℝ≥0) (p : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) : ℝ≥0 → ℝ :=
  if e then glue q (past q p.1, p.2) else after q p.1

lemma measurable_rawDirection (e : Bool) (q : ℝ≥0) : Measurable (rawDirection e q) := by
  cases e
  · exact (measurable_after q).comp measurable_fst
  · exact (measurable_glue q).comp (((measurable_past q).comp measurable_fst).prodMk measurable_snd)

lemma direction_process (hX : CauchyProcess X P) (e : Bool) (q : ℝ≥0) :
    CauchyProcess (fun v (p : Ω × Ω) => direction e q (path X p.1) (path X p.2) v) (P.prod P) := by
  cases e
  · exact (hX.after q).fst
  · exact hX.back q

lemma direction_modification (hX : CauchyProcess X P) (e : Bool) (q v : ℝ≥0) :
    (fun p : Ω × Ω => rawDirection e q (path X p.1, path X p.2) v) =ᵐ[P.prod P]
      fun p => direction e q (path X p.1) (path X p.2) v := by
  cases e
  · rfl
  · exact back_modification hX q v

lemma directions_indep (hX : CauchyProcess X P) (hY : CauchyProcess Y P)
    (hi : IndepFun (path X) (path Y) P) (e f : Bool) (q r : ℝ≥0) :
    IndepFun (fun p : Ω × Ω => direction e q (path X p.1) (path X p.2))
      (fun p : Ω × Ω => direction f r (path Y p.1) (path Y p.2)) (P.prod P) := by
  have hi' := (independent_copies (Measurable.of_eval hX.meas) (Measurable.of_eval hY.meas) hi).comp
    (measurable_rawDirection e q) (measurable_rawDirection f r)
  exact independent_modification (Measurable.of_eval (direction_process hX e q).meas)
    (Measurable.of_eval (direction_process hY f r).meas) hi'
    (direction_modification hX e q) (direction_modification hY f r)

#print axioms back_after_indep
#print axioms directions_indep
end CriticalFK.P32.Splice
