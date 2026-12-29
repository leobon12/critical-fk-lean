import CriticalFK.P2027Pair

/-! P2027, part 4: **the readings.** Of an `Inn` caller everything is read, of the others the source if it is in the ring and the list of targets in the ring; the root point is read like a source.
The laws of the readings of shell and prototype: no new null sets (`ends_ac`; no condition on the ends is needed). Equal readings give `ExploredAlike` (`explored_of`). -/
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open IGBlueprint hiding Ends Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2027
open I01 P701 P1622 K13 P1990 P1998 P2085
open P598 (Inside)
open P1897 (bk af)
open P1602 (shellShift protoWindow shellWindow shellSphere MovedCaller)
open P1899 (Off BaseAlike ExploredAlike ratio size)

def spotX (V : Set Sph) (β₀ : Bool) (w : Sph) : Bool × Sph := readSource pole V (if β₀ = true then 1 else 0) w

def seeX (V : Set Sph) (σ : ℕ → Option ℕ) (β : ℕ → Bool) (β₀ : Bool) (d : Base) (s : Ends) : (ℕ → Seen Sph) × (Bool × Sph) :=
  (fun k => (σ k).elim blank fun _ => read pole V (β k) 0 (put d k (s.1 k)),spotX V β₀ s.2)
def seeY (z a : ℂ) (V : Set Sph) (σ : ℕ → Option ℕ) (β : ℕ → Bool) (β₀ : Bool) (d' : Base) (s : Ends) : (ℕ → Seen Sph) × (Bool × Sph) :=
  (fun k => (σ k).elim blank fun b => read pole V (β k) 0 (carry z a (put d' b (s.1 b))),spotX V β₀ (affineSphere z a s.2))

variable {t : ℝ} {z a : ℂ} {S : Finset ℂ} {ρ : ℝ} {e e' : Keep} {σ : ℕ → Option ℕ} {β : ℕ → Bool} {β₀ : Bool} {O V : Window}

/-- **The laws of the readings.** -/
theorem ends_ac (ha : a ≠ 0) (ht : 0 < t) (hO : Inside O (offBall S ρ)) (hV : Inside V O) (h : Fine e) (h' : Fine e')
    (hF : MovedFields t z a (offBall S ρ) S ρ (fieldsAt (build e (fun _ => (0,fun _ => 0),pole)),fieldsAt (build e' (fun _ => (0,fun _ => 0),pole))))
    (hD : (K13.caller (withBase e'.2) (rootOf e'.2)).node.domain = bk z a (K13.caller (withBase e.2) (rootOf e.2)).node.domain)
    (hσ : ∀ k b, Twin z a e.2 e'.2 k b ↔ σ k = some b) (hβ : ∀ k, Inn z a S ρ e.2 e'.2 k ↔ β k = true) (hβ₀ : InnRoot z a S ρ e.2 e'.2 ↔ β₀ = true) :
    (freshLaw e.2).map (seeX (onSphere (seen z a V)) σ β β₀ e.2) ≪ (freshLaw e'.2).map (seeY z a (onSphere (seen z a V)) σ β β₀ e'.2) := by
  have hVU := inside_trans hV hO
  have mV := meas_onSphere (seen z a V)
  let V₁ := onSphere (seen z a V)
  let μ : ℕ → Measure S11.CallerEndpoints := fun k => S11.callerEndpointLaw (K13.alone (withBase e.2)).1 0 k
  let μ' : ℕ → Measure S11.CallerEndpoints := fun k => S11.callerEndpointLaw (K13.alone (withBase e'.2)).1 0 k
  have iμ : ∀ k, IsProbabilityMeasure (μ k) := fun k => P227.endpointLaw_prob 0 _
  have iμ' : ∀ k, IsProbabilityMeasure (μ' k) := fun k => P227.endpointLaw_prob 0 _
  have ip := fun k => point_prob e.2 k
  have ip' := fun k => point_prob e'.2 k
  have mp : ∀ (d : Base) k, Measurable (put d k) := fun d k => (put_measurable k).comp (measurable_const.prodMk measurable_id)
  have eU : affineSphere z a ⁻¹' onSphere (seen z a (offBall S ρ)) = onSphere (offBall S ρ) := Set.ext fun w => aff_mem ha _ w
  have hT : ∀ k b, Twin z a e.2 e'.2 k b → TwinRim t z a (offBall S ρ) S ρ (lengthOn e.2 k) (lengthOn e'.2 b) := fun k b hb => rim_twin ha h h' ht hF hb.1 hb.2.1 hb.2.2.1
  have hf : {k | (σ k).isSome ∧ β k = false ∧ pointLaw e.2 k V₁ ≠ 0}.Finite := by
    refine (h.tame.few (inside_seen (z := z) ha hV)).subset fun k ⟨h1,h2,h3⟩ => ?_
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.1 h1
    have hM := (hσ k b).2 hb
    refine ⟨hM.1,fun hi => ?_,fun h0 => h3 ?_⟩
    · rw [(hβ k).1 (inn_internal ha h h' hO hM.1 hi)] at h2; exact absurd h2 (by simp)
    · rw [point_share (hT k b hM).pos, share_zero]; exact h0
  have row := row_ac pole mV MeasurableSet.empty μ μ' (mp e.2) (fun k => (carry_measurable (z := z) ha).comp (mp e'.2 k)) (fun k => put_law e.2 k) (fun k => carry_law ha e'.2 k)
    (σ := σ) (fun k l b j j' => twin_left ha h ((hσ k b).2 j) ((hσ l b).2 j')) (inner := β) (fun k b j => by
      have hM := (hσ k b).2 j
      have T := hT k b hM
      have q1 := share_prob T.pos
      have q2 : IsProbabilityMeasure (share ((lengthOn e'.2 b).map (affineSphere z a))) := by
        rw [← point_share' ha T.pos']; exact (Measure.isProbabilityMeasure_map_iff (aff_measurable ha).aemeasurable).2 inferInstance
      rw [point_share T.pos, point_share' ha T.pos']
      refine ⟨q1,q2,fun hb => ?_,share_near T ha ht hVU,share_far T ha hVU,by rw [Measure.restrict_empty]; exact Measure.AbsolutelyContinuous.zero _⟩
      obtain ⟨j1,j2⟩ := (hβ k).2 hb
      exact share_inner T ha ht j1 (by rw [eU]; exact j2 b hM)) hf 0 blank
  have e0 : {s : ℕ → S11.CallerEndpoints | ∀ k < 0, put e.2 k (s k) ∈ Clear (∅ : Set Sph) 0} = univ := by ext s; simp
  rw [e0, Measure.restrict_univ] at row
  simp only [ite_self] at row
  have m1 : Measurable fun (s : ℕ → S11.CallerEndpoints) (k : ℕ) => (σ k).elim blank fun _ => read pole V₁ (β k) 0 (put e.2 k (s k)) := by
    refine measurable_pi_iff.2 fun k => ?_
    cases h : σ k with
    | none => simp only [Option.elim_none]; exact measurable_const
    | some b => simp only [Option.elim_some]; exact (read_measurable pole mV _ _).comp ((mp e.2 k).comp (measurable_pi_apply k))
  have m2 : Measurable fun (s : ℕ → S11.CallerEndpoints) (k : ℕ) => (σ k).elim blank fun b => read pole V₁ (β k) 0 (carry z a (put e'.2 b (s b))) := by
    refine measurable_pi_iff.2 fun k => ?_
    cases h : σ k with
    | none => simp only [Option.elim_none]; exact measurable_const
    | some b => simp only [Option.elim_some]; exact (read_measurable pole mV _ _).comp ((carry_measurable ha).comp ((mp e'.2 b).comp (measurable_pi_apply b)))
  have m3 : Measurable (spotX V₁ β₀) := readSource_measurable pole mV _
  have m4 := m3.comp (aff_measurable (z := z) ha)
  have R := rim_twin ha h h' ht hF h.root.1 h'.root.1 hD
  have spot : (pointLaw e.2 (rootOf e.2)).map (spotX V₁ β₀) ≪ (pointLaw e'.2 (rootOf e'.2)).map fun w => spotX V₁ β₀ (affineSphere z a w) := by
    have k1 : ((pointLaw e'.2 (rootOf e'.2)).map fun w => spotX V₁ β₀ (affineSphere z a w)) = ((pointLaw e'.2 (rootOf e'.2)).map (affineSphere z a)).map (spotX V₁ β₀) :=
      (Measure.map_map m3 (aff_measurable ha)).symm
    have q1 := share_prob R.pos
    have q2 : IsProbabilityMeasure (share ((lengthOn e'.2 (rootOf e'.2)).map (affineSphere z a))) := by
      rw [← point_share' ha R.pos']; exact (Measure.isProbabilityMeasure_map_iff (aff_measurable ha).aemeasurable).2 inferInstance
    rw [k1, point_share R.pos, point_share' ha R.pos']
    by_cases hb : β₀ = true
    · obtain ⟨j1,j2⟩ := hβ₀.2 hb
      rw [share_inner R ha ht j1 (by rw [eU]; exact j2)]
    · obtain ⟨d,-,-,hd⟩ := share_near R ha ht hVU
      have k2 := source_ac (p := share (lengthOn e.2 (rootOf e.2))) (p' := share ((lengthOn e'.2 (rootOf e'.2)).map (affineSphere z a))) pole mV MeasurableSet.empty hd (share_far R ha hVU) (m := 0)
        (fun h => absurd h (lt_irrefl 0))
      have e3 : {w : Sph | 0 < 0 → w ∈ (∅ : Set Sph)} = univ := by ext w; simp
      rw [e3, Measure.restrict_univ] at k2
      unfold spotX; rw [ite_eq_right hb]; exact k2
  have e1 : freshLaw e.2 = (Measure.infinitePi μ).prod (pointLaw e.2 (rootOf e.2)) := rfl
  have e2 : freshLaw e'.2 = (Measure.infinitePi μ').prod (pointLaw e'.2 (rootOf e'.2)) := rfl
  have i1 : IsProbabilityMeasure ((pointLaw e'.2 (rootOf e'.2)).map fun w => spotX V₁ β₀ (affineSphere z a w)) := (Measure.isProbabilityMeasure_map_iff m4.aemeasurable).2 inferInstance
  have key := row.prod spot
  have e4 := Measure.map_prod_map (Measure.infinitePi μ) (pointLaw e.2 (rootOf e.2)) m1 m3
  have e5 := Measure.map_prod_map (Measure.infinitePi μ') (pointLaw e'.2 (rootOf e'.2)) m2 m4
  rw [e1, e2]
  exact (le_of_eq e4.symm).absolutelyContinuous.trans (key.trans (le_of_eq e5).absolutelyContinuous)

/-- **What equal readings say.** -/
theorem explored_of {c : S15.GridCode} {i : ℕ} {r r' : Explored} (h : Fine (keep r)) (h' : Fine (keep r')) (hB : BaseAlike c i S ρ r r')
    (hσ : ∀ k b, Twin (shellShift c) (size c) (keep r).2 (keep r').2 k b ↔ σ k = some b) (hβ : ∀ k, Inn (shellShift c) (size c) S ρ (keep r).2 (keep r').2 k ↔ β k = true)
    (hβ₀ : InnRoot (shellShift c) (size c) S ρ (keep r).2 (keep r').2 ↔ β₀ = true)
    (hs : seeX (onSphere (seen (shellShift c) (size c) protoWindow)) σ β β₀ (keep r).2 (endsAt r) =
      seeY (shellShift c) (size c) (onSphere (seen (shellShift c) (size c) protoWindow)) σ β β₀ (keep r').2 (endsAt r')) : ExploredAlike c i S ρ r r' := by
  have ha := size_ne c
  have h1 : ∀ k b, Twin (shellShift c) (size c) (keep r).2 (keep r').2 k b → read pole (onSphere (seen (shellShift c) (size c) protoWindow)) (β k) 0 (put (keep r).2 k ((endsAt r).1 k)) =
      read pole (onSphere (seen (shellShift c) (size c) protoWindow)) (β k) 0 (carry (shellShift c) (size c) (put (keep r').2 b ((endsAt r').1 b))) := fun k b hb => by
    have h3 := congrFun (congrArg Prod.fst hs) k
    simp only [seeX, seeY, (hσ k b).1 hb, Option.elim_some] at h3
    exact h3
  have full : ∀ k b, Twin (shellShift c) (size c) (keep r).2 (keep r').2 k b → β k = true → put (keep r).2 k ((endsAt r).1 k) = carry (shellShift c) (size c) (put (keep r').2 b ((endsAt r').1 b)) :=
    fun k b hb hi => by
      have h3 := h1 k b hb
      rw [hi] at h3; exact read_full h3
  have h2 : spotX (onSphere (seen (shellShift c) (size c) protoWindow)) β₀ (endsAt r).2 = spotX (onSphere (seen (shellShift c) (size c) protoWindow)) β₀ (affineSphere (shellShift c) (size c) (endsAt r').2) :=
    congrArg Prod.snd hs
  have tw : ∀ {n m : ℕ}, Met r.2.1 n → Met r'.2.1 m → MovedCaller c (P598.caller r.2.1 n) (P598.caller r'.2.1 m) → Twin (shellShift c) (size c) (keep r).2 (keep r').2 n m :=
    fun k1 k2 k3 => ⟨k1,k2,moved_domain k3,k3.2.1⟩
  have eV := ring_seen c
  have near : ∀ n m, P598.present r.2.1 n → P598.present r'.2.1 m → MovedCaller c (P598.caller r.2.1 n) (P598.caller r'.2.1 m) →
      (S11.sourcePoint (P598.alone r'.2.1) 0 m ∈ onSphere protoWindow ∨ S11.sourcePoint (P598.alone r.2.1) 0 n ∈ onSphere (shellWindow c) →
        shellSphere c (S11.sourcePoint (P598.alone r'.2.1) 0 m) = S11.sourcePoint (P598.alone r.2.1) 0 n) ∧
      ∀ k, (P598.localTarget r'.2.1 m protoWindow k).map (shellSphere c) = P598.localTarget r.2.1 n (shellWindow c) k := by
    intro n m hn hm hC
    by_cases h0 : (P598.caller r.2.1 n).kind = 1
    · have a1 : P1868.Half n := (P1868.kind_half _ _ _ _).1 h0
      have a2 : P1868.Half m := (P1868.kind_half _ _ _ _).1 (hC.2.1.symm.trans h0)
      have b1 : S11.sourcePoint (P598.alone r.2.1) 0 n = pole := P1868.source_half (D := r.2) h.tidy a1
      have b2 : S11.sourcePoint (P598.alone r'.2.1) 0 m = pole := P1868.source_half (D := r'.2) h'.tidy a2
      have c1 : ∀ k, P598.localTarget r.2.1 n (shellWindow c) k = none := loc_none (V := onSphere (shellWindow c)) (X := fun i => S11.targetPoint (P598.alone r.2.1) 0 n i) fun i hi => by
        rw [P1868.target_half (D := r.2) h.tidy a1] at hi; exact P1868.pole_outside _ hi
      have c2 : ∀ k, P598.localTarget r'.2.1 m protoWindow k = none := loc_none (V := onSphere protoWindow) (X := fun i => S11.targetPoint (P598.alone r'.2.1) 0 m i) fun i hi => by
        rw [P1868.target_half (D := r'.2) h'.tidy a2] at hi; exact P1868.pole_outside _ hi
      refine ⟨fun hs => ?_,fun k => by rw [c1, c2]; rfl⟩
      rw [b1, b2] at hs; exact absurd hs (not_or.2 ⟨P1868.pole_outside _,P1868.pole_outside _⟩)
    · have hT := tw ⟨hn,h0⟩ ⟨hm,fun e => h0 (hC.2.1.trans e)⟩ hC
      have g := loc_map (V := onSphere protoWindow) (V' := onSphere (seen (shellShift c) (size c) protoWindow)) (A := affineSphere (shellShift c) (size c)) (aff_mem ha protoWindow)
        (put (keep r').2 m ((endsAt r').1 m)).2
      rw [← eV]
      by_cases hb : β n = true
      · have h3 := full n m hT hb
        refine ⟨fun _ => (congrArg Prod.fst h3).symm,fun k => (g k).symm.trans ?_⟩
        exact congrArg (fun X : ℕ → Sph => loc (onSphere (seen (shellShift c) (size c) protoWindow)) X k) (congrArg Prod.snd h3).symm
      · have h3 := h1 n m hT
        rw [(by simpa using hb : β n = false)] at h3
        obtain ⟨-,g2,g3⟩ := read_part h3
        exact ⟨fun h4 => (g2 (h4.symm.imp id fun h5 => (aff_mem ha protoWindow _).2 h5)).symm,fun k => (g k).symm.trans (congrFun g3 k).symm⟩
  refine ⟨hB,⟨⟨⟨hB.root,hB.walls,near⟩,fun hs => ?_⟩,hB.blue⟩,fun n m hn hm hC hr => ?_,fun hr => ?_⟩
  · rw [← eV] at hs
    have h3 := enc_injective pole h2
    have h4 : ∀ v : Sph, v ∈ onSphere (seen (shellShift c) (size c) protoWindow) → ∀ l : ℕ, (if 0 < l ∨ v ∈ onSphere (seen (shellShift c) (size c) protoWindow) then some v else none) = some v :=
      fun v hv l => ite_eq_left (Or.inr hv)
    rcases hs with hs | hs
    · rw [h4 (affineSphere (shellShift c) (size c) (endsAt r').2) ((aff_mem ha protoWindow _).2 hs)] at h3
      split_ifs at h3 <;> exact (Option.some.inj h3).symm
    · rw [h4 (endsAt r).2 hs] at h3
      split_ifs at h3 <;> exact (Option.some.inj h3).symm
  · have hT := tw hn hm hC
    have h3 := full n m hT ((hβ n).1 (inn_far ha h h' hT hr))
    exact ⟨(congrArg Prod.fst h3).symm,fun k => (congrFun (congrArg Prod.snd h3) k).symm⟩
  · have hb := hβ₀.1 (inn_root ha h h' (moved_domain hB.blue) hr)
    have h3 := enc_injective pole h2
    rw [hb] at h3
    simp only [ite_true, Nat.lt_one_iff, true_or] at h3
    exact (Option.some.inj h3).symm

end CriticalFK.P2027
