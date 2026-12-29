import CriticalFK.P223Coupling

/-! P223: the coupled endpoints. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P223
open S11 S04

theorem prod_bind {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] (P : Measure X) [SFinite P]
    (Ω : Measure Y) [IsProbabilityMeasure Ω] {h : X × Y → Z} (hh : Measurable h) :
    (P.prod Ω).map h = P.bind fun x => Ω.map fun y => h (x, y) := by
  have hm : Measurable fun x => Ω.map fun y => h (x, y) := by
    refine Measure.measurable_of_measurable_coe _ fun W hW => ?_
    have e : (fun x => (Ω.map fun y => h (x, y)) W) = fun x => Ω (Prod.mk x ⁻¹' (h ⁻¹' W)) := funext fun x => by
      exact Measure.map_apply (hh.comp measurable_prodMk_left) hW
    rw [e]; exact measurable_measure_prodMk_left (hh hW)
  refine Measure.ext fun W hW => ?_
  rw [Measure.map_apply hh hW, Measure.prod_apply (hh hW), Measure.bind_apply hW hm.aemeasurable]
  refine lintegral_congr fun x => ?_
  exact (Measure.map_apply (hh.comp measurable_prodMk_left) hW).symm

theorem measurable_pick {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {F : Slot → X → Y} (hF : ∀ j, Measurable (F j))
    {r : X → Slot} (hr : Measurable r) : Measurable fun x => F (r x) x :=
  (measurable_from_prod_countable_right (f := fun p : Slot × X => F p.1 p.2) hF).comp (hr.prodMk measurable_id)

variable (V : Set Sph) (Pr : ComparisonBase → Slot → Prop) (R₁ R₂ : ComparisonBase → Slot → Slot → Prop)
  (f g : Slot → ComparisonBase → unitInterval → ℂ)

/-- The samples as functions of the seeds. -/
def smps (b : ComparisonBase) (ω : Seeds) : ((Slot → ℂ) × (Slot → ℂ)) × (Slot → ℕ → ℂ) :=
  ((fun j => f j b (ω.1.1 j), fun j => g j b (ω.1.2 j)), fun j k => f j b (ω.2 j k))

def out (b : ComparisonBase) (ω : Seeds) (i : Slot) : CallerEndpoints :=
  outPt V (Pr b i) (R₂ b i i) (fun p => inv' (qu b i, p)) (qu b (rep (R₁ b) i)).embed (qu b (rep (R₂ b) i)).embed
    (((smps f g b ω).1.1 (rep (R₁ b) i), (smps f g b ω).1.2 (rep (R₂ b) i)), (smps f g b ω).2 (rep (R₁ b) i))

def spt (b : ComparisonBase) (ω : Seeds) (i : Slot) : Sph :=
  swapPt V (R₂ b i i) (qu b (rep (R₁ b) i)).embed (qu b (rep (R₂ b) i)).embed
    ((smps f g b ω).1.1 (rep (R₁ b) i)) ((smps f g b ω).1.2 (rep (R₂ b) i))

variable {V Pr R₁ R₂ f g}

structure Samplers (V : Set Sph) (f g : Slot → ComparisonBase → unitInterval → ℂ) : Prop where
  mf : ∀ j, Measurable (Function.uncurry (f j))
  mg : ∀ j, Measurable (Function.uncurry (g j))
  lf : ∀ j b, (volume : Measure unitInterval).map (f j b) = smp b j
  lg : ∀ j b, (volume : Measure unitInterval).map (g j b) = smpV V b j

theorem exists_samplers (hV : MeasurableSet V) : ∃ f g, Samplers V f g := by
  choose f hf using fun j : Slot => exists_sampler (measurable_smp j) fun _ => inferInstance
  choose g hg using fun j : Slot => exists_sampler (measurable_smpV hV j) fun _ => inferInstance
  exact ⟨f, g, fun j => (hf j).1, fun j => (hg j).1, fun j => (hf j).2, fun j => (hg j).2⟩

section
variable (S : Samplers V f g)
include S

theorem Samplers.f1 (j : Slot) (b : ComparisonBase) : Measurable (f j b) := (S.mf j).comp measurable_prodMk_left
theorem Samplers.g1 (j : Slot) (b : ComparisonBase) : Measurable (g j b) := (S.mg j).comp measurable_prodMk_left

theorem smps_law (b : ComparisonBase) : seedsLaw.map (smps f g b) =
    ((Measure.infinitePi (smp b)).prod (Measure.infinitePi (smpV V b))).prod
      (Measure.infinitePi fun j => Measure.infinitePi fun _ : ℕ => smp b j) := by
  have m1 : Measurable fun (x : Slot → unitInterval) j => f j b (x j) :=
    measurable_pi_iff.2 fun j => (S.f1 j b).comp (measurable_pi_apply j)
  have m2 : Measurable fun (x : Slot → unitInterval) j => g j b (x j) :=
    measurable_pi_iff.2 fun j => (S.g1 j b).comp (measurable_pi_apply j)
  have m0 : ∀ j, Measurable fun (x : ℕ → unitInterval) k => f j b (x k) := fun j =>
    measurable_pi_iff.2 fun k => (S.f1 j b).comp (measurable_pi_apply k)
  have m3 : Measurable fun (x : Slot → ℕ → unitInterval) j k => f j b (x j k) :=
    measurable_pi_iff.2 fun j => (m0 j).comp (measurable_pi_apply j)
  have e : smps f g b = Prod.map (Prod.map (fun (x : Slot → unitInterval) j => f j b (x j))
      fun (x : Slot → unitInterval) j => g j b (x j)) fun (x : Slot → ℕ → unitInterval) j k => f j b (x j k) := rfl
  rw [e, seedsLaw, ← Measure.map_prod_map _ _ (m1.prodMap m2) m3, ← Measure.map_prod_map _ _ m1 m2,
    Measure.infinitePi_map_pi _ fun j => S.f1 j b, Measure.infinitePi_map_pi _ fun j => S.g1 j b,
    Measure.infinitePi_map_pi (f := fun j (x : ℕ → unitInterval) k => f j b (x k)) _ m0]
  simp only [S.lf, S.lg]
  congr 2
  funext j
  rw [Measure.infinitePi_map_pi (f := fun _ => f j b) _ fun _ => S.f1 j b]
  simp only [S.lf]

theorem measurable_smps1 (b : ComparisonBase) : Measurable (smps f g b) := by
  refine ((measurable_pi_iff.2 fun j => ?_).prodMk (measurable_pi_iff.2 fun j => ?_)).prodMk
    (measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun k => ?_)
  · exact (S.f1 j b).comp ((measurable_pi_apply j).comp measurable_fst.fst)
  · exact (S.g1 j b).comp ((measurable_pi_apply j).comp measurable_fst.snd)
  · exact (S.f1 j b).comp ((measurable_pi_apply k).comp ((measurable_pi_apply j).comp measurable_snd))

/-- **The endpoints of one copy are fresh.** -/
theorem out_fresh (hV : MeasurableSet V) {b : ComparisonBase} (H : Shares b V (Pr b) (R₁ b) (R₂ b)) (s : ℕ) :
    seedsLaw.map (fun ω n => out V Pr R₁ R₂ f g b ω (s, n)) = Measure.infinitePi (callerEndpointLaw b s) := by
  have hm : ∀ j, Measurable fun p => inv' (qu b j, p) := fun j => measurable_inv'.comp measurable_prodMk_left
  have inj1 : Function.Injective fun n => rep (R₁ b) (s, n) := fun n m h => by
    rcases rep_inj H.s1 H.t1 h with h | h
    · exact (Prod.ext_iff.1 h).2
    · exact H.sep1 _ _ _ h
  have inj2 : Function.Injective fun n => rep (R₂ b) (s, n) := fun n m h => by
    rcases rep_inj H.s2 H.t2 h with h | h
    · exact (Prod.ext_iff.1 h).2
    · exact H.sep2 _ _ _ h
  have key := fresh_law hV (A := fun n => Pr b (s, n)) (B := fun n => R₂ b (s, n) (s, n)) (i := fun n => (s, n))
    inj1 inj2 (inv := fun j p => inv' (qu b j, p)) (e := fun j => (qu b j).embed) hm (fun j => embed_meas _)
    (smp b) (smpV V b) (fun n hn => rep_self H.s1 H.t1 fun h => hn (H.pr1 _ _ h)) (fun n hn => ?_) fun n hn hB => ?_
  · refine Eq.trans ?_ key
    rw [← smps_law S b, Measure.map_map ?_ (measurable_smps1 S b)]
    · rfl
    · refine measurable_pi_iff.2 fun n => (measurable_outPt hV _ _ (hm _) (embed_meas _) (embed_meas _)).comp ?_
      exact (((measurable_pi_apply _).comp measurable_fst.fst).prodMk ((measurable_pi_apply _).comp measurable_fst.snd)).prodMk
        ((measurable_pi_apply _).comp measurable_snd)
  · obtain ⟨hi, t, ht, hc⟩ := H.good _ hn
    refine ⟨(closure_ae ht hc).mono fun z hz => inv'_embed hi hz, ?_⟩
    by_cases h : R₁ b (s, n) (s, n)
    · have h1 := rep_rel h
      obtain ⟨-, u, hu, hd⟩ := H.good _ (H.pr1 _ _ (H.s1 _ _ h1))
      rw [smp_rim ht hc, smp_rim hu hd, H.m1 _ _ h1]
    · rw [rep_self H.s1 H.t1 h]
  · obtain ⟨-, t, ht, hc⟩ := H.good _ hn
    have h1 := rep_rel hB
    obtain ⟨-, u, hu, hd⟩ := H.good _ (H.pr2 _ _ (H.s2 _ _ h1))
    exact common_law hV ht hc hu hd (H.m2 _ _ h1)

theorem seeds_pair (b : ComparisonBase) (i j : Slot) :
    seedsLaw.map (fun ω => ((smps f g b ω).1.1 i, (smps f g b ω).1.2 j)) = (smp b i).prod (smpV V b j) := by
  have e : (fun ω => ((smps f g b ω).1.1 i, (smps f g b ω).1.2 j)) =
      Prod.map (fun x : Slot → ℂ => x i) (fun x : Slot → ℂ => x j) ∘ Prod.fst ∘ smps f g b := rfl
  rw [e, ← Measure.map_map (by fun_prop) (measurable_fst.comp (measurable_smps1 S b)),
    ← Measure.map_map measurable_fst (measurable_smps1 S b), smps_law S b, Measure.map_fst_prod, measure_univ, one_smul,
    ← Measure.map_prod_map _ _ (measurable_pi_apply _) (measurable_pi_apply _), Measure.infinitePi_map_eval,
    Measure.infinitePi_map_eval]

theorem seeds_target (b : ComparisonBase) (i : Slot) (k : ℕ) :
    seedsLaw.map (fun ω => (smps f g b ω).2 i k) = smp b i := by
  have e : (fun ω => (smps f g b ω).2 i k) = (fun x : ℕ → ℂ => x k) ∘ (fun x : Slot → ℕ → ℂ => x i) ∘ Prod.snd ∘ smps f g b := rfl
  rw [e, ← Measure.map_map (measurable_pi_apply _) ((measurable_pi_apply _).comp (measurable_snd.comp (measurable_smps1 S b))),
    ← Measure.map_map (measurable_pi_apply _) (measurable_snd.comp (measurable_smps1 S b)),
    ← Measure.map_map measurable_snd (measurable_smps1 S b), smps_law S b, Measure.map_snd_prod, measure_univ, one_smul,
    Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]

omit S in
theorem out_eq {b : ComparisonBase} {i : Slot} (hi : Pr b i) (ω : Seeds) : out V Pr R₁ R₂ f g b ω i =
    (inv' (qu b i, spt V R₁ R₂ f g b ω i),
      fun k => inv' (qu b i, (qu b (rep (R₁ b) i)).embed ((smps f g b ω).2 (rep (R₁ b) i) k))) := by
  unfold out outPt
  rw [ite_eq_left hi]
  rfl

omit S in
/-- The representative has the same rim measure. -/
theorem rim_rep {b : ComparisonBase} (H : Shares b V (Pr b) (R₁ b) (R₂ b)) {i : Slot} (hi : Pr b i) :
    (smp b (rep (R₁ b) i)).map (qu b (rep (R₁ b) i)).embed = (smp b i).map (qu b i).embed := by
  obtain ⟨-, t, ht, hc⟩ := H.good _ hi
  by_cases h : R₁ b i i
  · have h1 := rep_rel h
    obtain ⟨-, u, hu, hd⟩ := H.good _ (H.pr1 _ _ (H.s1 _ _ h1))
    rw [smp_rim ht hc, smp_rim hu hd, H.m1 _ _ h1]
  · rw [rep_self H.s1 H.t1 h]

theorem measurable_two (b : ComparisonBase) (i j : Slot) :
    Measurable fun ω : Seeds => ((smps f g b ω).1.1 i, (smps f g b ω).1.2 j) := by
  have a1 : Measurable fun ω : Seeds => ω.1.1 i := (measurable_pi_apply i).comp measurable_fst.fst
  have a2 : Measurable fun ω : Seeds => ω.1.2 j := (measurable_pi_apply j).comp measurable_fst.snd
  have b1 : Measurable fun ω : Seeds => f i b (ω.1.1 i) := (S.f1 i b).comp a1
  have b2 : Measurable fun ω : Seeds => g j b (ω.1.2 j) := (S.g1 j b).comp a2
  exact b1.prodMk b2

omit S in
theorem spt_eq (b : ComparisonBase) (i : Slot) : (fun ω => spt V R₁ R₂ f g b ω i) =
    (fun p : ℂ × ℂ => swapPt V (R₂ b i i) (qu b (rep (R₁ b) i)).embed (qu b (rep (R₂ b) i)).embed p.1 p.2) ∘
      fun ω : Seeds => ((smps f g b ω).1.1 (rep (R₁ b) i), (smps f g b ω).1.2 (rep (R₂ b) i)) := by
  funext ω; rw [Function.comp_apply, spt]

theorem measurable_spt (hV : MeasurableSet V) (b : ComparisonBase) (i : Slot) : Measurable fun ω => spt V R₁ R₂ f g b ω i := by
  rw [spt_eq]
  exact Measurable.comp (measurable_swapPt hV _ (embed_meas _) (embed_meas _)) (measurable_two S b _ _)

theorem spt_law (hV : MeasurableSet V) {b : ComparisonBase} (H : Shares b V (Pr b) (R₁ b) (R₂ b)) {i : Slot} (hi : Pr b i) :
    seedsLaw.map (fun ω => spt V R₁ R₂ f g b ω i) = (smp b i).map (qu b i).embed := by
  obtain ⟨-, t, ht, hc⟩ := H.good _ hi
  have h2 := swap_law hV (R₂ b i i) (embed_meas (qu b (rep (R₁ b) i))) (embed_meas (qu b (rep (R₂ b) i)))
    (σ₁ := smp b (rep (R₁ b) i)) (ξ := smpV V b (rep (R₂ b) i)) fun hB => by
      have h1 := rep_rel hB
      obtain ⟨-, u, hu, hd⟩ := H.good _ (H.pr2 _ _ (H.s2 _ _ h1))
      rw [rim_rep H hi]; exact common_law hV ht hc hu hd (H.m2 _ _ h1)
  rw [← seeds_pair S b, Measure.map_map (measurable_swapPt hV _ (embed_meas _) (embed_meas _)) (measurable_two S b _ _),
    rim_rep H hi] at h2
  rw [spt_eq]; exact h2

omit S in
theorem smp_on {b : ComparisonBase} {i : Slot} {s : ℝ} (hs : 0 < s) (h : CircleLength (lenOf b i) s) :
    MeasurableSet ((qu b i).embed '' closure IGBlueprint.D) ∧
      ∀ᵐ p ∂(smp b i).map (qu b i).embed, p ∈ (qu b i).embed '' closure IGBlueprint.D := by
  let _ : BorelSpace Sph := ⟨rfl⟩
  have hA : MeasurableSet ((qu b i).embed '' closure IGBlueprint.D) := by
    have : IsCompact (closure IGBlueprint.D) := by
      rw [show closure IGBlueprint.D = Metric.closedBall 0 1 from closure_ball _ one_ne_zero]; exact isCompact_closedBall _ _
    exact (this.image (qu b i).continuous_embed).isClosed.measurableSet
  exact ⟨hA, (ae_map_iff (embed_meas _).aemeasurable hA).2 ((closure_ae hs h).mono fun z hz => ⟨z, hz, rfl⟩)⟩

/-- What is read on the sphere. -/
theorem out_facts (hV : MeasurableSet V) {b : ComparisonBase} (H : Shares b V (Pr b) (R₁ b) (R₂ b)) {i : Slot} (hi : Pr b i) :
    ∀ᵐ ω ∂seedsLaw, (qu b i).embed (out V Pr R₁ R₂ f g b ω i).1 = spt V R₁ R₂ f g b ω i ∧
      (¬ R₂ b i i → spt V R₁ R₂ f g b ω i ∉ V) ∧
      ∀ k, (qu b i).embed ((out V Pr R₁ R₂ f g b ω i).2 k) =
        (qu b (rep (R₁ b) i)).embed ((smps f g b ω).2 (rep (R₁ b) i) k) := by
  obtain ⟨hinj, t, ht, hc⟩ := H.good _ hi
  obtain ⟨hA, hon⟩ := smp_on ht hc
  have back : ∀ p ∈ (qu b i).embed '' closure IGBlueprint.D, (qu b i).embed (inv' (qu b i, p)) = p := by
    rintro _ ⟨z, hz, rfl⟩; rw [inv'_embed hinj hz]
  have hl := spt_law S hV H hi
  have ms := measurable_spt S (R₁ := R₁) (R₂ := R₂) hV b i
  have h1 : ∀ᵐ ω ∂seedsLaw, spt V R₁ R₂ f g b ω i ∈ (qu b i).embed '' closure IGBlueprint.D :=
    ae_of_ae_map ms.aemeasurable (by rw [hl]; exact hon)
  have h2 : ∀ᵐ ω ∂seedsLaw, ¬ R₂ b i i → spt V R₁ R₂ f g b ω i ∉ V := by
    by_cases hB : R₂ b i i
    · exact Eventually.of_forall fun _ h => absurd hB h
    · have h0 : ((smp b i).map (qu b i).embed) V = 0 := by
        rw [smp_rim ht hc, Measure.smul_apply, H.off i hi hB, smul_zero]
      have h3 : ∀ᵐ p ∂(smp b i).map (qu b i).embed, p ∉ V := measure_eq_zero_iff_ae_notMem.1 h0
      exact (ae_of_ae_map ms.aemeasurable (by rw [hl]; exact h3)).mono fun _ h _ => h
  have h3 : ∀ᵐ ω ∂seedsLaw, ∀ k, (qu b (rep (R₁ b) i)).embed ((smps f g b ω).2 (rep (R₁ b) i) k) ∈
      (qu b i).embed '' closure IGBlueprint.D := ae_all_iff.2 fun k => by
    have mt : Measurable fun ω => (smps f g b ω).2 (rep (R₁ b) i) k :=
      (measurable_pi_apply k).comp ((measurable_pi_apply _).comp (measurable_snd.comp (measurable_smps1 S b)))
    have h4 : ∀ᵐ z ∂smp b (rep (R₁ b) i), (qu b (rep (R₁ b) i)).embed z ∈ (qu b i).embed '' closure IGBlueprint.D :=
      ae_of_ae_map (embed_meas _).aemeasurable (by rw [rim_rep H hi]; exact hon)
    exact ae_of_ae_map mt.aemeasurable (by rw [seeds_target S]; exact h4)
  filter_upwards [h1, h2, h3] with ω a1 a2 a3
  rw [out_eq hi]
  exact ⟨back _ a1, a2, fun k => back _ (a3 k)⟩

end

end CriticalFK.P223
