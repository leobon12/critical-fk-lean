import CriticalFK.P1990Rim
import CriticalFK.P1990Row
import CriticalFK.P1863Off
import CriticalFK.K13Unique

/-! P1990, part 11: **the readings of two explorations**, for one pair of bases e, e' (`fresh_ac`: laws; `ends_of`: what equal readings say).
σ k is the mate of caller k, β k says whether caller k lies in O. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1990
open I01 P701 P1622 P598 P1998 K13

/-- Source and targets of caller k as points of the sphere. -/
def put (e : Base) (k : ℕ) (w : S11.CallerEndpoints) : Sph × (ℕ → Sph) := ((quantum (withBase e) k).embed w.1,fun i => (quantum (withBase e) k).embed (w.2 i))
def carry (z a : ℂ) (x : Sph × (ℕ → Sph)) : Sph × (ℕ → Sph) := (affineSphere z a x.1,fun i => affineSphere z a (x.2 i))

theorem put_measurable (k : ℕ) : Measurable fun p : Base × S11.CallerEndpoints => put p.1 k p.2 :=
  ((P1863.measurable_embed k).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
    (measurable_pi_iff.2 fun i => (P1863.measurable_embed k).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd.snd)))

theorem carry_measurable {z a : ℂ} (ha : a ≠ 0) : Measurable (carry z a) :=
  ((aff_measurable ha).comp measurable_fst).prodMk (measurable_pi_iff.2 fun i => (aff_measurable ha).comp ((measurable_pi_apply i).comp measurable_snd))

theorem embed_meas (e : Base) (k : ℕ) : Measurable (quantum (withBase e) k).embed := (P1863.measurable_embed k).comp (measurable_const.prodMk measurable_id)

instance rim_finite (e : Base) (k : ℕ) : IsFiniteMeasure (rim (withBase e) k) := by unfold rim; infer_instance
instance length_finite (e : Base) (k : ℕ) : IsFiniteMeasure (lengthOn e k) := by unfold lengthOn; infer_instance

theorem point_share {e : Base} {k : ℕ} (h : lengthOn e k ≠ 0) : pointLaw e k = share (lengthOn e k) := by
  have m := embed_meas e k
  have e1 : lengthOn e k univ = rim (withBase e) k univ := by unfold lengthOn; rw [Measure.map_apply m .univ, preimage_univ]
  have h0 : rim (withBase e) k univ ≠ 0 := e1 ▸ Measure.measure_univ_ne_zero.2 h
  unfold pointLaw S11.seedLaw S11.lengthSampling share
  rw [ite_eq_left ⟨pos_iff_ne_zero.2 h0,measure_lt_top _ _⟩, e1, Measure.map_smul _ m.aemeasurable]; rfl

theorem point_share' {z a : ℂ} (ha : a ≠ 0) {e : Base} {k : ℕ} (h : lengthOn e k ≠ 0) : (pointLaw e k).map (affineSphere z a) = share ((lengthOn e k).map (affineSphere z a)) := by
  rw [point_share h, share, share, moved_univ ha, Measure.map_smul _ (aff_measurable ha).aemeasurable]

theorem endsOf_map {E E' : Type} [MeasurableSpace E] [MeasurableSpace E'] (p : Measure E) [IsProbabilityMeasure p] {f : E → E'} (hf : Measurable f) :
    (endsOf p).map (fun x => (f x.1,fun i => f (x.2 i))) = endsOf (p.map f) := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := p) hf.aemeasurable).2 inferInstance
  unfold endsOf
  have m1 : Measurable fun (x : ℕ → E) i => f (x i) := measurable_pi_iff.2 fun i => hf.comp (measurable_pi_apply i)
  rw [← Measure.infinitePi_map_pi (fun _ : ℕ => p) fun _ => hf]
  exact (Measure.map_prod_map p (Measure.infinitePi fun _ : ℕ => p) hf m1).symm

theorem put_law (e : Base) (k : ℕ) : (S11.callerEndpointLaw (K13.alone (withBase e)).1 0 k).map (put e k) = endsOf (pointLaw e k) := by
  have : IsProbabilityMeasure (S11.seedLaw 0 (rim (withBase e) k)) := P227.seed_prob 0 _
  exact endsOf_map (S11.seedLaw 0 (rim (withBase e) k)) (embed_meas e k)

theorem carry_law {z a : ℂ} (ha : a ≠ 0) (e : Base) (k : ℕ) :
    (S11.callerEndpointLaw (K13.alone (withBase e)).1 0 k).map (fun w => carry z a (put e k w)) = endsOf ((pointLaw e k).map (affineSphere z a)) := by
  have := point_prob e k
  have m1 : Measurable (put e k) := (put_measurable k).comp (measurable_const.prodMk measurable_id)
  rw [← endsOf_map _ (aff_measurable ha), ← put_law]
  exact (Measure.map_map (carry_measurable ha) m1).symm

/-! Mates are unique. -/

theorem mates_right {z a : ℂ} {e e' : Base} {k b c : ℕ} (h : Mates z a e e' k b) (h' : Mates z a e e' k c) : b = c := by
  have h := h.2; have h' := h'.2
  unfold Partner at h h'
  split_ifs at h h' with h0
  · exact h.trans h'.symm
  · obtain ⟨p,h1,h2⟩ := h
    obtain ⟨q,g1,g2⟩ := h'
    have : p = q := Bool.eq_iff_iff.2 (h1.1.2.1.symm.trans g1.1.2.1)
    subst this; exact names_unique h2 g2

theorem mates_left {z a : ℂ} (ha : a ≠ 0) {e e' : Base} {k l b : ℕ} (h : Mates z a e e' k b) (h' : Mates z a e e' l b) : k = l := by
  have h := h.2; have h' := h'.2
  unfold Partner at h h'
  split_ifs at h h' with h0
  · exact h.symm.trans h'
  · obtain ⟨p,h1,h2⟩ := h
    obtain ⟨q,g1,g2⟩ := h'
    have : p = q := Bool.eq_iff_iff.2 (h2.1.2.1.symm.trans g2.1.2.1)
    subst this
    have hr := (aff_surjective (z := z) ha).preimage_injective (h2.1.2.2.symm.trans g2.1.2.2)
    rw [hr] at h1; exact names_unique h1 g1

/-! Readings. -/

def blank : Seen Sph := (enc pole none,(fun _ => enc pole none),fun _ => enc pole none)

/-- Readings of x and of y. -/
def readX (V : Set Sph) (n : ℕ) (σ : ℕ → Option ℕ) (β : ℕ → Bool) (e : Base) (s : Ends) : (ℕ → Seen Sph) × Sph :=
  (fun k => (σ k).elim blank fun _ => read pole V (β k) (if k < n then n else 0) (put e k (s.1 k)),s.2)
def readY (z a : ℂ) (V : Set Sph) (n : ℕ) (σ : ℕ → Option ℕ) (β : ℕ → Bool) (e' : Base) (s : Ends) : (ℕ → Seen Sph) × Sph :=
  (fun k => (σ k).elim blank fun b => read pole V (β k) (if k < n then n else 0) (carry z a (put e' b (s.1 b))),affineSphere z a s.2)

/-- The first ends of the first callers and the root point are off the balls. -/
def FirstOff (G : Set Sph) (n : ℕ) (e : Base) : Set Ends := {s | (∀ k < n, put e k (s.1 k) ∈ Clear G n) ∧ s.2 ∈ G}

variable {t : ℝ} {z a : ℂ} {U O V : Window} {S : Finset ℂ} {ρ : ℝ} {e e' : Base} {σ : ℕ → Option ℕ} {β : ℕ → Bool}

/-- **The laws of the readings.** -/
theorem fresh_ac (ha : a ≠ 0) (ht : 0 < t) (hO : Inside O U) (hV : Inside V O) (hσ : ∀ k b, Mates z a e e' k b ↔ σ k = some b)
    (hβ : ∀ k, Met (withBase e) k ∧ S11.InternalCaller (P598.caller (withBase e) k) (points (seen z a O)) ↔ β k = true)
    (hr : TwinRim t z a U S ρ (lengthOn e (rootOf e)) (lengthOn e' (rootOf e')))
    (hm : ∀ k k', Mates z a e e' k k' → TwinRim t z a U S ρ (lengthOn e k) (lengthOn e' k') ∧ ∀ O : Window, Inside O U →
      S11.InternalCaller (P598.caller (withBase e) k) (points (seen z a O)) → lengthOn e k (onSphere (seen z a U))ᶜ = 0 ∧ lengthOn e' k' (affineSphere z a ⁻¹' onSphere (seen z a U))ᶜ = 0)
    (hf : {k | Met (withBase e) k ∧ ¬S11.InternalCaller (P598.caller (withBase e) k) (points (seen z a O)) ∧ lengthOn e k (onSphere (seen z a V)) ≠ 0}.Finite) (n : ℕ) :
    ((freshLaw e).restrict (FirstOff (offBalls z a S ρ) n e)).map (readX (onSphere (seen z a V)) n σ β e) ≪ (freshLaw e').map (readY z a (onSphere (seen z a V)) n σ β e') := by
  have hVU := inside_trans hV hO
  have mV := meas_onSphere (seen z a V)
  have mG := offBalls_measurable z a S ρ
  let V₁ := onSphere (seen z a V)
  let G := offBalls z a S ρ
  let μ : ℕ → Measure S11.CallerEndpoints := fun k => S11.callerEndpointLaw (K13.alone (withBase e)).1 0 k
  let μ' : ℕ → Measure S11.CallerEndpoints := fun k => S11.callerEndpointLaw (K13.alone (withBase e')).1 0 k
  have iμ : ∀ k, IsProbabilityMeasure (μ k) := fun k => P227.endpointLaw_prob 0 _
  have iμ' : ∀ k, IsProbabilityMeasure (μ' k) := fun k => P227.endpointLaw_prob 0 _
  have ip := fun k => point_prob e k
  have ip' := fun k => point_prob e' k
  have mp : ∀ (d : Base) k, Measurable (put d k) := fun d k => (put_measurable k).comp (measurable_const.prodMk measurable_id)
  have hn : ∀ k b, σ k = some b → lengthOn e k ≠ 0 := fun k b h => (hm k b ((hσ k b).2 h)).1.pos
  have row := row_ac pole mV mG μ μ' (mp e) (fun k => (carry_measurable (z := z) ha).comp (mp e' k)) (fun k => put_law e k) (fun k => carry_law ha e' k)
    (σ := σ) (fun k l b h h' => mates_left ha ((hσ k b).2 h) ((hσ l b).2 h')) (inner := β) (fun k b h => by
      have hM := (hσ k b).2 h
      obtain ⟨T,hI⟩ := hm k b hM
      have q1 := share_prob T.pos
      have q2 : IsProbabilityMeasure (share ((lengthOn e' b).map (affineSphere z a))) := by
        rw [← point_share' ha T.pos']; exact (Measure.isProbabilityMeasure_map_iff (aff_measurable ha).aemeasurable).2 inferInstance
      rw [point_share T.pos, point_share' ha T.pos']
      refine ⟨q1,q2,fun hb => ?_,share_near T ha ht hVU,share_far T ha hVU,share_off T ha⟩
      obtain ⟨j1,j2⟩ := hI O hO ((hβ k).2 hb).2
      exact share_inner T ha ht j1 j2)
    (hf.subset fun k ⟨h1,h2,h3⟩ => by
      obtain ⟨b,hb⟩ := Option.isSome_iff_exists.1 h1
      have hM := (hσ k b).2 hb
      refine ⟨hM.1,fun hi => ?_,?_⟩
      · rw [(hβ k).1 ⟨hM.1,hi⟩] at h2; exact absurd h2 (by simp)
      · intro h0; refine h3 ?_
        rw [point_share (hn k b hb), share_zero]; exact h0) n blank
  have m1 : Measurable fun (s : ℕ → S11.CallerEndpoints) (k : ℕ) => (σ k).elim blank fun _ => read pole V₁ (β k) (if k < n then n else 0) (put e k (s k)) := by
    refine measurable_pi_iff.2 fun k => ?_
    cases h : σ k with
    | none => simp only [Option.elim_none]; exact measurable_const
    | some b => simp only [Option.elim_some]; exact (read_measurable pole mV _ _).comp ((mp e k).comp (measurable_pi_apply k))
  have m2 : Measurable fun (s : ℕ → S11.CallerEndpoints) (k : ℕ) => (σ k).elim blank fun b => read pole V₁ (β k) (if k < n then n else 0) (carry z a (put e' b (s b))) := by
    refine measurable_pi_iff.2 fun k => ?_
    cases h : σ k with
    | none => simp only [Option.elim_none]; exact measurable_const
    | some b => simp only [Option.elim_some]; exact (read_measurable pole mV _ _).comp ((carry_measurable ha).comp ((mp e' b).comp (measurable_pi_apply b)))
  have spot : (pointLaw e (rootOf e)).restrict G ≪ (pointLaw e' (rootOf e')).map (affineSphere z a) := by
    rw [point_share hr.pos, point_share' ha hr.pos']; exact share_off hr ha
  have e1 : freshLaw e = (Measure.infinitePi μ).prod (pointLaw e (rootOf e)) := rfl
  have e2 : freshLaw e' = (Measure.infinitePi μ').prod (pointLaw e' (rootOf e')) := rfl
  have e3 : FirstOff G n e = {s | ∀ k < n, put e k (s k) ∈ Clear G n} ×ˢ G := rfl
  have i1 : IsProbabilityMeasure ((pointLaw e' (rootOf e')).map (affineSphere z a)) := (Measure.isProbabilityMeasure_map_iff (aff_measurable ha).aemeasurable).2 inferInstance
  have key := row.prod spot
  have e4 := Measure.map_prod_map ((Measure.infinitePi μ).restrict {s | ∀ k < n, put e k (s k) ∈ Clear G n}) ((pointLaw e (rootOf e)).restrict G) m1 measurable_id
  have e5 := Measure.map_prod_map (Measure.infinitePi μ') (pointLaw e' (rootOf e')) m2 (aff_measurable (z := z) ha)
  rw [Measure.map_id] at e4
  rw [e1, e2, e3, ← Measure.prod_restrict]
  exact (le_of_eq e4.symm).absolutelyContinuous.trans (key.trans (le_of_eq e5).absolutelyContinuous)

/-- **What equal readings say.** -/
theorem ends_of (ha : a ≠ 0) (hP : Paired z a e e') (hσ : ∀ k b, Mates z a e e' k b ↔ σ k = some b)
    (hβ : ∀ k, Met (withBase e) k ∧ S11.InternalCaller (P598.caller (withBase e) k) (points (seen z a O)) ↔ β k = true) {n : ℕ} {s s' : Ends}
    (h : readX (onSphere (seen z a V)) n σ β e s = readY z a (onSphere (seen z a V)) n σ β e' s') : MovedEnds z a V O n ((e,s.1),s.2) ((e',s'.1),s'.2) := by
  have h2 : s.2 = affineSphere z a s'.2 := congrArg Prod.snd h
  have h1 : ∀ k k', Met (withBase e) k → Partner z a ((e,s.1),s.2) ((e',s'.1),s'.2) k k' →
      read pole (onSphere (seen z a V)) (β k) (if k < n then n else 0) (put e k (s.1 k)) = read pole (onSphere (seen z a V)) (β k) (if k < n then n else 0) (carry z a (put e' k' (s'.1 k'))) := by
    intro k k' m p
    have hM : Mates z a e e' k k' := ⟨m,p⟩
    have h3 := congrFun (congrArg Prod.fst h) k
    simp only [readX, readY, (hσ k k').1 hM, Option.elim_some] at h3
    exact h3
  have full : ∀ k k', Met (withBase e) k → Partner z a ((e,s.1),s.2) ((e',s'.1),s'.2) k k' → β k = true → put e k (s.1 k) = carry z a (put e' k' (s'.1 k')) := by
    intro k k' m p hb
    have h3 := h1 k k' m p
    rw [hb] at h3; exact read_full h3
  refine ⟨hP.field,hP.root,h2.symm,fun k hk k' m p => ?_,fun k k' m p hi => ?_,fun k k' m p hc => ?_⟩
  · by_cases hb : β k = true
    · have h3 := full k k' m p hb
      exact ⟨(congrArg Prod.fst h3).symm,fun i _ => (congrFun (congrArg Prod.snd h3) i).symm⟩
    · have h3 := h1 k k' m p
      rw [(by simpa using hb : β k = false), ite_eq_left hk] at h3
      obtain ⟨g1,g2⟩ := (read_part h3).1 (by omega)
      exact ⟨g1.symm,fun i hi => (g2 i hi).symm⟩
  · have h3 := full k k' m p ((hβ k).1 ⟨m,hi⟩)
    exact ⟨(congrArg Prod.fst h3).symm,fun i => (congrFun (congrArg Prod.snd h3) i).symm⟩
  · have hb : β k = false := by
      by_contra hb
      exact hc.2.2 ((hβ k).2 (by simpa using hb)).2
    have h3 := h1 k k' m p
    rw [hb] at h3
    obtain ⟨-,g2,g3⟩ := read_part h3
    refine ⟨fun h4 => (g2 (h4.imp id fun h5 => (aff_mem ha V _).2 h5)).symm,fun i => ?_⟩
    have g4 := loc_map (V := onSphere V) (V' := onSphere (seen z a V)) (A := affineSphere z a) (aff_mem ha V) (put e' k' (s'.1 k')).2 i
    exact g4.symm.trans (congrFun g3 i).symm

end CriticalFK.P1990
#print axioms CriticalFK.P1990.fresh_ac
#print axioms CriticalFK.P1990.ends_of
