import CriticalFK.P223CoupleQ

/-! P227: the coupling of P223 once more, with one more clause: two slots which are not the same internal caller have
disjoint sets of targets. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P227
open S11 S04 P223

variable {V : Set Sph} {Pr : ComparisonBase → P223.Slot → Prop} {R₁ R₂ : ComparisonBase → P223.Slot → P223.Slot → Prop}
  {f g : P223.Slot → ComparisonBase → unitInterval → ℂ}

theorem pair_law {b : ComparisonBase} (S : Samplers V f g) {i j : P223.Slot} (hij : i ≠ j) (k l : ℕ) :
    seedsLaw.map (fun ω => ((smps f g b ω).2 i k, (smps f g b ω).2 j l)) = (smp b i).prod (smp b j) := by
  let ν : P223.Slot → Measure (ℕ → ℂ) := fun j => Measure.infinitePi fun _ : ℕ => smp b j
  have h1 : seedsLaw.map (fun ω => (smps f g b ω).2) = Measure.infinitePi ν := by
    rw [show (fun ω => (smps f g b ω).2) = Prod.snd ∘ smps f g b from rfl, ← Measure.map_map measurable_snd (measurable_smps1 S b),
      smps_law S b, Measure.map_snd_prod, measure_univ, one_smul]
  have m2 : Measurable fun ω => (smps f g b ω).2 := measurable_snd.comp (measurable_smps1 S b)
  have ind := (iIndepFun_infinitePi (P := ν) (X := fun _ x => x) fun _ => measurable_id).indepFun hij
  have h2 := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable).1 ind
  rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval] at h2
  have e : (fun ω => ((smps f g b ω).2 i k, (smps f g b ω).2 j l)) =
      Prod.map (fun x : ℕ → ℂ => x k) (fun x : ℕ → ℂ => x l) ∘ (fun x : P223.Slot → ℕ → ℂ => (x i, x j)) ∘ fun ω => (smps f g b ω).2 := rfl
  rw [e, ← Measure.map_map ((measurable_pi_apply k).prodMap (measurable_pi_apply l)) (((measurable_pi_apply i).prodMk (measurable_pi_apply j)).comp m2),
    ← Measure.map_map ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) m2, h1, h2,
    ← Measure.map_prod_map _ _ (measurable_pi_apply k) (measurable_pi_apply l), Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]

theorem smp_point {b : ComparisonBase} {i : P223.Slot} {s : ℝ} (hs : 0 < s) (h : CircleLength (lenOf b i) s) (hi : InjOn (qu b i).embed (closure IGBlueprint.D)) (p : Sph) :
    smp b i {x | (qu b i).embed x = p} = 0 := by
  have h0 : ∀ z, smp b i {z} = 0 := fun z => by rw [smp_eq hs h, Measure.smul_apply, h.2.2.1 z, smul_zero]
  by_cases hp : ∃ z ∈ closure IGBlueprint.D, (qu b i).embed z = p
  · obtain ⟨z, hz, rfl⟩ := hp
    refine measure_mono_null (t := (closure IGBlueprint.D)ᶜ ∪ {z}) (fun x hx => ?_) (measure_union_null (closure_ae hs h) (h0 z))
    by_cases hx' : x ∈ closure IGBlueprint.D
    · exact Or.inr (hi hx' hz hx)
    · exact Or.inl hx'
  · refine measure_mono_null (fun x hx => ?_) (closure_ae hs h)
    exact fun hx' => hp ⟨x, hx', hx⟩

/-- The targets of unrelated slots differ. -/
def Apart (Pr : ComparisonBase → P223.Slot → Prop) (R₁ : ComparisonBase → P223.Slot → P223.Slot → Prop) (w : ComparisonSample) : Prop :=
  ∀ i j, Pr w.1 i → Pr w.1 j → i ≠ j → ¬ R₁ w.1 i j → ∀ k l, targetPoint w i.1 i.2 k ≠ targetPoint w j.1 j.2 l

theorem measurable_apart (hP : ∀ i, MeasurableSet {b | Pr b i}) (h₁ : ∀ i j, MeasurableSet {b | R₁ b i j}) : MeasurableSet {w | Apart Pr R₁ w} := by
  let _ : BorelSpace Sph := ⟨rfl⟩
  let _ := CurveBorel.sph_secondCountable
  have e : {w | Apart Pr R₁ w} = ⋂ i, ⋂ j, {w | Pr w.1 i → Pr w.1 j → i ≠ j → ¬ R₁ w.1 i j → ∀ k l, targetPoint w i.1 i.2 k ≠ targetPoint w j.1 j.2 l} := by
    ext w; simp only [mem_iInter, mem_ofPred_eq]; exact Iff.rfl
  rw [e]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  have m : MeasurableSet {w : ComparisonSample | ∀ k l, targetPoint w i.1 i.2 k ≠ targetPoint w j.1 j.2 l} := by
    rw [show {w : ComparisonSample | ∀ k l, targetPoint w i.1 i.2 k ≠ targetPoint w j.1 j.2 l} =
      ⋂ k, ⋂ l, {w | targetPoint w i.1 i.2 k = targetPoint w j.1 j.2 l}ᶜ by ext; simp]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun l => (measurableSet_eq_fun (measurable_target i k) (measurable_target j l)).compl
  exact (measurable_fst (hP i)).imp ((measurable_fst (hP j)).imp ((MeasurableSet.const _).imp ((measurable_fst (h₁ i j)).compl.imp m)))

theorem out_apart (S : Samplers V f g) (hV : MeasurableSet V) {b : ComparisonBase} (H : Shares b V (Pr b) (R₁ b) (R₂ b)) :
    ∀ᵐ ω ∂seedsLaw, Apart Pr R₁ (b, fun s n => out V Pr R₁ R₂ f g b ω (s, n)) := by
  let _ : BorelSpace Sph := ⟨rfl⟩
  let _ := CurveBorel.sph_secondCountable
  have hrep : ∀ i, Pr b i → Pr b (rep (R₁ b) i) := fun i hi => by
    by_cases h : R₁ b i i
    · exact H.pr1 _ _ (H.s1 _ _ (rep_rel h))
    · rwa [rep_self H.s1 H.t1 h]
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  by_cases hc : Pr b i ∧ Pr b j ∧ i ≠ j ∧ ¬ R₁ b i j
  swap
  · exact ae_of_all _ fun ω h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hc
  obtain ⟨hi, hj, hij, hR⟩ := hc
  have hne : rep (R₁ b) i ≠ rep (R₁ b) j := fun h => (rep_inj H.s1 H.t1 h).elim hij hR
  obtain ⟨hinj, t, ht, hci⟩ := H.good _ (hrep i hi)
  have key : ∀ k l, ∀ᵐ ω ∂seedsLaw, (qu b (rep (R₁ b) i)).embed ((smps f g b ω).2 (rep (R₁ b) i) k) ≠
      (qu b (rep (R₁ b) j)).embed ((smps f g b ω).2 (rep (R₁ b) j) l) := fun k l => by
    have m : Measurable fun ω => ((smps f g b ω).2 (rep (R₁ b) i) k, (smps f g b ω).2 (rep (R₁ b) j) l) := by
      have m2 : Measurable fun ω => (smps f g b ω).2 := measurable_snd.comp (measurable_smps1 S b)
      exact ((measurable_pi_apply k).comp ((measurable_pi_apply _).comp m2)).prodMk ((measurable_pi_apply l).comp ((measurable_pi_apply _).comp m2))
    have mB : MeasurableSet {x : ℂ × ℂ | (qu b (rep (R₁ b) i)).embed x.1 = (qu b (rep (R₁ b) j)).embed x.2} :=
      measurableSet_eq_fun ((embed_meas _).comp measurable_fst) ((embed_meas _).comp measurable_snd)
    have h0 : ((smp b (rep (R₁ b) i)).prod (smp b (rep (R₁ b) j))) {x : ℂ × ℂ | (qu b (rep (R₁ b) i)).embed x.1 = (qu b (rep (R₁ b) j)).embed x.2} = 0 := by
      rw [Measure.prod_apply_symm mB]
      exact (lintegral_congr fun y => smp_point ht hci hinj _).trans lintegral_zero
    rw [← pair_law S hne k l, Measure.map_apply m mB] at h0
    exact measure_eq_zero_iff_ae_notMem.1 h0
  filter_upwards [out_facts S hV H hi, out_facts S hV H hj, ae_all_iff.2 fun k => ae_all_iff.2 (key k)] with ω a1 a2 a3 _ _ _ _ k l h
  refine a3 k l ?_
  rw [← a1.2.2 k, ← a2.2.2 l]; exact h

/-- **The coupling with separate targets.** -/
theorem coupling_apart (P : Measure ComparisonBase) [IsProbabilityMeasure P] (hV : MeasurableSet V)
    (hP : ∀ i, MeasurableSet {b | Pr b i}) (h₁ : ∀ i j, MeasurableSet {b | R₁ b i j}) (h₂ : ∀ i j, MeasurableSet {b | R₂ b i j})
    (H : ∀ᵐ b ∂P, Shares b V (Pr b) (R₁ b) (R₂ b)) :
    ∃ Q : Measure ComparisonSample, IsProbabilityMeasure Q ∧ FreshEndpointCoupling P Q ∧ ∀ᵐ w ∂Q, Coupled V Pr R₁ R₂ w ∧ Apart Pr R₁ w := by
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
  · have mc := (measurable_coupled hV hP h₁ h₂).inter (measurable_apart hP h₁)
    refine (ae_map_iff mF.aemeasurable mc).2 ?_
    refine (Measure.ae_prod_iff_ae_ae (mF mc)).2 (H.mono fun b hb => ?_)
    have : ∀ᵐ ω ∂seedsLaw, ∀ i, Pr b i → Facts V Pr R₁ R₂ f g b ω i := ae_all_iff.2 fun i => by
      by_cases hi : Pr b i
      · exact (out_facts S hV hb hi).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => absurd h hi
    filter_upwards [this, out_apart S hV hb] with ω h h' using ⟨out_coupled hb h, h'⟩

end CriticalFK.P227
#print axioms CriticalFK.P227.coupling_apart
