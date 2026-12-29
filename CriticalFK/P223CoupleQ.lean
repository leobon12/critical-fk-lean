import CriticalFK.P223Couple

/-! P223: the coupled sample of endpoints for all copies. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P223
open S11 S04

variable {V : Set Sph} {Pr : ComparisonBase → Slot → Prop} {R₁ R₂ : ComparisonBase → Slot → Slot → Prop}
  {f g : Slot → ComparisonBase → unitInterval → ℂ}

theorem measurable_out (S : Samplers V f g) (hV : MeasurableSet V) (hP : ∀ i, MeasurableSet {b | Pr b i})
    (h₁ : ∀ i j, MeasurableSet {b | R₁ b i j}) (h₂ : ∀ i j, MeasurableSet {b | R₂ b i j}) (i : Slot) :
    Measurable fun p : ComparisonBase × Seeds => out V Pr R₁ R₂ f g p.1 p.2 i := by
  have r1 : Measurable fun p : ComparisonBase × Seeds => rep (R₁ p.1) i := (measurable_rep h₁ i).comp measurable_fst
  have r2 : Measurable fun p : ComparisonBase × Seeds => rep (R₂ p.1) i := (measurable_rep h₂ i).comp measurable_fst
  have z1 : ∀ j, Measurable fun p : ComparisonBase × Seeds => (smps f g p.1 p.2).1.1 j := fun j =>
    (S.mf j).comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd.fst.fst))
  have z2 : ∀ j, Measurable fun p : ComparisonBase × Seeds => (smps f g p.1 p.2).1.2 j := fun j =>
    (S.mg j).comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd.fst.snd))
  have z3 : ∀ j, Measurable fun p : ComparisonBase × Seeds => (smps f g p.1 p.2).2 j := fun j => measurable_pi_iff.2 fun k =>
    (S.mf j).comp (measurable_fst.prodMk ((measurable_pi_apply k).comp ((measurable_pi_apply j).comp measurable_snd.snd)))
  have q : ∀ j, Measurable fun p : ComparisonBase × Seeds => qu p.1 j := fun j => (measurable_qu j).comp measurable_fst
  have e1 := measurable_pick (F := fun j (p : ComparisonBase × Seeds) => (qu p.1 j).embed ((smps f g p.1 p.2).1.1 j))
    (fun j => measurable_embed'.comp ((q j).prodMk (z1 j))) r1
  have e2 := measurable_pick (F := fun j (p : ComparisonBase × Seeds) => (qu p.1 j).embed ((smps f g p.1 p.2).1.2 j))
    (fun j => measurable_embed'.comp ((q j).prodMk (z2 j))) r2
  have e3 := fun k => measurable_pick (F := fun j (p : ComparisonBase × Seeds) => (qu p.1 j).embed ((smps f g p.1 p.2).2 j k))
    (fun j => measurable_embed'.comp ((q j).prodMk ((measurable_pi_apply k).comp (z3 j)))) r1
  have e4 := measurable_pick (F := fun j (p : ComparisonBase × Seeds) => (smps f g p.1 p.2).1.1 j) z1 r1
  have e5 := measurable_pick (F := fun j (p : ComparisonBase × Seeds) => (smps f g p.1 p.2).2 j) z3 r1
  refine Measurable.ite (measurable_fst (hP i)) ?_ (e4.prodMk e5)
  refine (measurable_inv'.comp ((q i).prodMk ?_)).prodMk (measurable_pi_iff.2 fun k => measurable_inv'.comp ((q i).prodMk (e3 k)))
  exact Measurable.ite ((measurable_fst (h₂ i i)).inter (e1 hV)) e2 e1

theorem measurable_source (i : Slot) : Measurable fun w : ComparisonSample => sourcePoint w i.1 i.2 :=
  measurable_embed'.comp (((measurable_quantum _ _).comp measurable_fst).prodMk
    ((measurable_pi_apply i.2).comp ((measurable_pi_apply i.1).comp measurable_snd)).fst)

theorem measurable_target (i : Slot) (k : ℕ) : Measurable fun w : ComparisonSample => targetPoint w i.1 i.2 k :=
  measurable_embed'.comp (((measurable_quantum _ _).comp measurable_fst).prodMk
    ((measurable_pi_apply k).comp ((measurable_pi_apply i.2).comp ((measurable_pi_apply i.1).comp measurable_snd)).snd))

/-- The coupled readings. -/
structure Coupled (V : Set Sph) (Pr : ComparisonBase → Slot → Prop) (R₁ R₂ : ComparisonBase → Slot → Slot → Prop)
    (w : ComparisonSample) : Prop where
  near : ∀ i j, R₂ w.1 i j → sourcePoint w i.1 i.2 ∈ V → sourcePoint w j.1 j.2 ∈ V → sourcePoint w i.1 i.2 = sourcePoint w j.1 j.2
  meets : ∀ i, Pr w.1 i → sourcePoint w i.1 i.2 ∈ V → R₂ w.1 i i
  same : ∀ i j, R₁ w.1 i j → sourcePoint w i.1 i.2 = sourcePoint w j.1 j.2 ∧
    ∀ k, targetPoint w i.1 i.2 k = targetPoint w j.1 j.2 k

theorem measurable_coupled (hV : MeasurableSet V) (hP : ∀ i, MeasurableSet {b | Pr b i})
    (h₁ : ∀ i j, MeasurableSet {b | R₁ b i j}) (h₂ : ∀ i j, MeasurableSet {b | R₂ b i j}) :
    MeasurableSet {w | Coupled V Pr R₁ R₂ w} := by
  let _ : BorelSpace Sph := ⟨rfl⟩
  let _ := CurveBorel.sph_secondCountable
  have e : {w | Coupled V Pr R₁ R₂ w} =
      (⋂ i, ⋂ j, {w | R₂ w.1 i j → sourcePoint w i.1 i.2 ∈ V → sourcePoint w j.1 j.2 ∈ V →
        sourcePoint w i.1 i.2 = sourcePoint w j.1 j.2}) ∩
      ((⋂ i, {w | Pr w.1 i → sourcePoint w i.1 i.2 ∈ V → R₂ w.1 i i}) ∩
      ⋂ i, ⋂ j, {w | R₁ w.1 i j → sourcePoint w i.1 i.2 = sourcePoint w j.1 j.2 ∧
        ∀ k, targetPoint w i.1 i.2 k = targetPoint w j.1 j.2 k}) := by
    ext w
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [e]
  have m1 : ∀ i j, MeasurableSet {w : ComparisonSample | R₁ w.1 i j} := fun i j => measurable_fst (h₁ i j)
  have m2 : ∀ i j, MeasurableSet {w : ComparisonSample | R₂ w.1 i j} := fun i j => measurable_fst (h₂ i j)
  have m3 : ∀ i, MeasurableSet {w : ComparisonSample | Pr w.1 i} := fun i => measurable_fst (hP i)
  have m4 : ∀ i : Slot, MeasurableSet {w : ComparisonSample | sourcePoint w i.1 i.2 ∈ V} := fun i => measurable_source i hV
  have m5 : ∀ i j : Slot, MeasurableSet {w : ComparisonSample | sourcePoint w i.1 i.2 = sourcePoint w j.1 j.2} := fun i j =>
    measurableSet_eq_fun (measurable_source i) (measurable_source j)
  have m6 : ∀ i j : Slot, MeasurableSet {w : ComparisonSample | ∀ k, targetPoint w i.1 i.2 k = targetPoint w j.1 j.2 k} := fun i j => by
    rw [show {w : ComparisonSample | ∀ k, targetPoint w i.1 i.2 k = targetPoint w j.1 j.2 k} =
      ⋂ k, {w | targetPoint w i.1 i.2 k = targetPoint w j.1 j.2 k} by ext; simp]
    exact MeasurableSet.iInter fun k => measurableSet_eq_fun (measurable_target i k) (measurable_target j k)
  refine (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_).inter
    ((MeasurableSet.iInter fun i => ?_).inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_))
  · exact (m2 i j).imp ((m4 i).imp ((m4 j).imp (m5 i j)))
  · exact (m3 i).imp ((m4 i).imp (m2 i i))
  · exact (m1 i j).imp ((m5 i j).inter (m6 i j))

variable (V Pr R₁ R₂ f g) in
def Facts (b : ComparisonBase) (ω : Seeds) (i : Slot) : Prop :=
  (qu b i).embed (out V Pr R₁ R₂ f g b ω i).1 = spt V R₁ R₂ f g b ω i ∧
      (¬ R₂ b i i → spt V R₁ R₂ f g b ω i ∉ V) ∧
      ∀ k, (qu b i).embed ((out V Pr R₁ R₂ f g b ω i).2 k) =
        (qu b (rep (R₁ b) i)).embed ((smps f g b ω).2 (rep (R₁ b) i) k)

theorem out_coupled {b : ComparisonBase} (H : Shares b V (Pr b) (R₁ b) (R₂ b)) {ω : Seeds}
    (h : ∀ i, Pr b i → Facts V Pr R₁ R₂ f g b ω i) :
    Coupled V Pr R₁ R₂ (b, fun s n => out V Pr R₁ R₂ f g b ω (s, n)) := by
  have hsp : ∀ i, Pr b i → sourcePoint (b, fun s n => out V Pr R₁ R₂ f g b ω (s, n)) i.1 i.2 = spt V R₁ R₂ f g b ω i :=
    fun i hi => (h i hi).1
  have htp : ∀ i, Pr b i → ∀ k, targetPoint (b, fun s n => out V Pr R₁ R₂ f g b ω (s, n)) i.1 i.2 k =
      (qu b (rep (R₁ b) i)).embed ((smps f g b ω).2 (rep (R₁ b) i) k) := fun i hi => (h i hi).2.2
  have hin : ∀ i, R₂ b i i → spt V R₁ R₂ f g b ω i ∈ V →
      spt V R₁ R₂ f g b ω i = (qu b (rep (R₂ b) i)).embed ((smps f g b ω).1.2 (rep (R₂ b) i)) := fun i hi hv => by
    unfold spt swapPt at hv ⊢
    by_cases hz : (qu b (rep (R₁ b) i)).embed ((smps f g b ω).1.1 (rep (R₁ b) i)) ∈ V
    · rw [ite_eq_left ⟨hi, hz⟩]
    · rw [ite_eq_right fun h => hz h.2] at hv; exact absurd hv hz
  refine ⟨fun i j hij hi hj => ?_, fun i hi hv => ?_, fun i j hij => ?_⟩
  · have p1 := H.pr2 _ _ hij
    have p2 := H.pr2 _ _ (H.s2 _ _ hij)
    rw [hsp i p1] at hi ⊢
    rw [hsp j p2] at hj ⊢
    rw [hin i (H.t2 _ _ _ hij (H.s2 _ _ hij)) hi, hin j (H.t2 _ _ _ (H.s2 _ _ hij) hij) hj, rep_congr H.s2 H.t2 hij]
  · rw [hsp i hi] at hv
    by_contra hn
    exact (h i hi).2.1 hn hv
  · have p1 := H.pr1 _ _ hij
    have p2 := H.pr1 _ _ (H.s1 _ _ hij)
    refine ⟨?_, fun k => ?_⟩
    · rw [hsp i p1, hsp j p2]
      unfold spt swapPt
      rw [rep_congr H.s1 H.t1 hij]
      by_cases hB : R₂ b i i
      · have h2 := H.r12 _ _ hij hB
        have h3 : R₂ b j j := H.t2 _ _ _ (H.s2 _ _ h2) h2
        rw [rep_congr H.s2 H.t2 h2]
        simp only [hB, h3, true_and]
      · have h3 : ¬ R₂ b j j := fun hj => hB (by
          have h2 := H.r12 _ _ (H.s1 _ _ hij) hj
          exact H.t2 _ _ _ (H.s2 _ _ h2) h2)
        simp only [hB, h3, false_and, ite_false]
    · rw [htp i p1, htp j p2, rep_congr H.s1 H.t1 hij]

/-- **The coupling**, for measurable relations. -/
theorem coupling (P : Measure ComparisonBase) [IsProbabilityMeasure P] (hV : MeasurableSet V)
    (hP : ∀ i, MeasurableSet {b | Pr b i}) (h₁ : ∀ i j, MeasurableSet {b | R₁ b i j}) (h₂ : ∀ i j, MeasurableSet {b | R₂ b i j})
    (H : ∀ᵐ b ∂P, Shares b V (Pr b) (R₁ b) (R₂ b)) :
    ∃ Q : Measure ComparisonSample, IsProbabilityMeasure Q ∧ FreshEndpointCoupling P Q ∧ ∀ᵐ w ∂Q, Coupled V Pr R₁ R₂ w := by
  obtain ⟨f, g, S⟩ := exists_samplers hV
  have mo := measurable_out S hV hP h₁ h₂
  set F : ComparisonBase × Seeds → ComparisonSample := fun p => (p.1, fun s n => out V Pr R₁ R₂ f g p.1 p.2 (s, n)) with hF
  have mF : Measurable F := measurable_fst.prodMk (measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun n => mo (s, n))
  refine ⟨(P.prod seedsLaw).map F, (Measure.isProbabilityMeasure_map_iff mF.aemeasurable).2 inferInstance, ⟨?_, fun s => ?_⟩, ?_⟩
  · rw [Measure.map_map measurable_fst mF, show Prod.fst ∘ F = Prod.fst from rfl, Measure.map_fst_prod, measure_univ, one_smul]
  · have m1 : Measurable fun w : ComparisonSample => (w.1, w.2 s) := measurable_fst.prodMk ((measurable_pi_apply s).comp measurable_snd)
    rw [Measure.map_map m1 mF, prod_bind P seedsLaw (m1.comp mF)]
    refine Measure.bind_congr_right (H.mono fun b hb => ?_)
    have m2 : Measurable fun ω => fun n => out V Pr R₁ R₂ f g b ω (s, n) :=
      measurable_pi_iff.2 fun n => (mo (s, n)).comp measurable_prodMk_left
    show seedsLaw.map ((fun e : ℕ → CallerEndpoints => (b, e)) ∘ fun ω n => out V Pr R₁ R₂ f g b ω (s, n)) = _
    rw [← Measure.map_map measurable_prodMk_left m2, out_fresh S hV hb s]
  · refine (ae_map_iff mF.aemeasurable (measurable_coupled hV hP h₁ h₂)).2 ?_
    refine (Measure.ae_prod_iff_ae_ae (mF (measurable_coupled hV hP h₁ h₂))).2 (H.mono fun b hb => ?_)
    have : ∀ᵐ ω ∂seedsLaw, ∀ i, Pr b i → Facts V Pr R₁ R₂ f g b ω i := ae_all_iff.2 fun i => by
      by_cases hi : Pr b i
      · exact (out_facts S hV hb hi).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => absurd h hi
    exact this.mono fun ω h => out_coupled hb h

end CriticalFK.P223
