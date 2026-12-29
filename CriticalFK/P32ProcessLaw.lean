import CriticalFK.P32Ladders
import CriticalFK.F04FixedJumps
import MoT.Pf.S02_B3bL

/-! Transfer of finite observations, with path regularity retained on the sample space. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P32.ProcessLaw
open MoT.Lev
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

lemma modification {ι E : Type*} [MeasurableSpace E]
    {X Y : Ω → ι → E} (hmX : Measurable X) (hmY : Measurable Y)
    (he : ∀ i, (fun ω => X ω i) =ᵐ[P] fun ω => Y ω i) :
    IdentDistrib X Y P P := by
  refine ⟨hmX.aemeasurable, hmY.aemeasurable, ?_⟩
  have hh : ∀ I : Finset ι, P.map (fun ω => I.restrict (X ω)) =
      P.map (fun ω => I.restrict (Y ω)) := by
    intro I
    apply Measure.map_congr
    filter_upwards [ae_all_iff.2 (fun i : I => he i)] with ω hω
    exact funext hω
  have h := isProjectiveLimit_map (hmX.aemeasurable (μ := P))
  simp_rw [hh] at h
  exact h.unique (isProjectiveLimit_map hmY.aemeasurable)

lemma levy_of_ident {X : ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω' → ℝ}
    (hX : IsLevy X P) (hmX : ∀ t, Measurable (X t)) (hmY : ∀ t, Measurable (Y t))
    (hi : IdentDistrib (path X) (path Y) P Q)
    (hc : ∀ᵐ ω ∂Q, IsCadlag (path Y ω)) : IsLevy Y Q := by
  refine ⟨fun t => (hmY t).aemeasurable, ?_, ?_, ?_, hc⟩
  · exact (hi.comp (measurable_pi_apply 0)).ae_mem_snd (measurableSet_singleton 0) hX.zero
  · intro n t ht
    let D : Fin n → (ℝ≥0 → ℝ) → ℝ := fun i x => x (t i.succ) - x (t i.castSucc)
    have hmD : ∀ i, Measurable (D i) := fun i => (measurable_pi_apply _).sub (measurable_pi_apply _)
    have h := (F04.Transfer.independent_map_iff (Measurable.of_eval hmX) hmD).2 (hX.indep n t ht)
    change iIndepFun D (P.map (path X)) at h
    rw [hi.map_eq] at h
    exact (F04.Transfer.independent_map_iff (Measurable.of_eval hmY) hmD).1 h
  · intro s t hst
    exact (hi.comp ((measurable_pi_apply t).sub (measurable_pi_apply s))).symm.trans
      ((hX.stat s t hst).trans (hi.comp (measurable_pi_apply (t - s))))

lemma independent_pair_law {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {X : Ω → A} {Y : Ω → B} {X' : Ω' → A} {Y' : Ω' → B}
    (hX : IdentDistrib X X' P Q) (hY : IdentDistrib Y Y' P Q)
    (hi : IndepFun X Y P) (hi' : IndepFun X' Y' Q) :
    IdentDistrib (fun ω => (X ω, Y ω)) (fun ω => (X' ω, Y' ω)) P Q := by
  refine ⟨hX.aemeasurable_fst.prodMk hY.aemeasurable_fst,
    hX.aemeasurable_snd.prodMk hY.aemeasurable_snd, ?_⟩
  rw [hi.map_prod_eq_prod_map_map hX.aemeasurable_fst hY.aemeasurable_fst,
    hi'.map_prod_eq_prod_map_map hX.aemeasurable_snd hY.aemeasurable_snd, hX.map_eq, hY.map_eq]

lemma independent_modification {ι κ A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {X X' : Ω → ι → A} {Y Y' : Ω → κ → B}
    (hX : Measurable X') (hY : Measurable Y') (hi : IndepFun X Y P)
    (heX : ∀ i, (fun ω => X ω i) =ᵐ[P] fun ω => X' ω i)
    (heY : ∀ j, (fun ω => Y ω j) =ᵐ[P] fun ω => Y' ω j) :
    IndepFun X' Y' P := by
  apply IndepFun.process_indepFun_process
    (fun i => (measurable_pi_apply i).comp hX) (fun j => (measurable_pi_apply j).comp hY)
  intro I J
  apply (hi.comp (Measurable.of_eval fun i : I => measurable_pi_apply i.val)
    (Measurable.of_eval fun j : J => measurable_pi_apply j.val)).congr
  · filter_upwards [ae_all_iff.2 (fun i : I => heX i)] with ω hω
    exact funext hω
  · filter_upwards [ae_all_iff.2 (fun j : J => heY j)] with ω hω
    exact funext hω

lemma ident_fst {E : Type*} [MeasurableSpace E] {f : Ω → E} (hm : Measurable f) :
    IdentDistrib (fun p : Ω × Ω' => f p.1) f (P.prod Q) P :=
  ⟨(hm.comp measurable_fst).aemeasurable, hm.aemeasurable, by
    change ((P.prod Q).map (f ∘ Prod.fst)) = _
    rw [← Measure.map_map hm measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]⟩

lemma ident_snd {E : Type*} [MeasurableSpace E] {f : Ω' → E} (hm : Measurable f) :
    IdentDistrib (fun p : Ω × Ω' => f p.2) f (P.prod Q) Q :=
  ⟨(hm.comp measurable_snd).aemeasurable, hm.aemeasurable, by
    change ((P.prod Q).map (f ∘ Prod.snd)) = _
    rw [← Measure.map_map hm measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]⟩

#print axioms modification
#print axioms levy_of_ident
#print axioms independent_pair_law
end CriticalFK.P32.ProcessLaw
