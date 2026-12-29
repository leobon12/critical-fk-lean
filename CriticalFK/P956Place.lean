import CriticalFK.P956Model

/-! P956: numbering of the kept slots, and the root caller when only its list varies. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P956
open I01 S48 P657 P842 P656

variable {D : S08.Filling} (J : JoinedDisk D.1 D.2) (w : Window)

theorem cap_mem {n : ℕ+} {M : ST1.Decorated n} {C : EmbeddedDisk M} (A : P659.SideData C) {t : ℕ}
    (h : t ∈ C.boundary) : A.names.symm t ∈ A.cap.interior.boundary := by
  obtain ⟨i, hi, d, hd, rfl⟩ := (boundary_mem C).1 h
  rw [← A.number d, Equiv.symm_apply_apply]
  exact (boundary_mem _).2 ⟨i, hi, d, hd, rfl⟩

theorem place_lt {ev : Ev J} (hs : sideOption ev.child ≠ none) {t : ℕ}
    (h : t ∈ ev.child.boundary) : place J ev t < ev.child.filling.1 := by
  unfold place
  cases hA : sideOption ev.child with
  | none => exact absurd hA hs
  | some A =>
    have := List.idxOf_lt_length_of_mem (cap_mem A h)
    rwa [boundary_length] at this

theorem place_inj {ev : Ev J} (hs : sideOption ev.child ≠ none) {s t : ℕ}
    (h1 : s ∈ ev.child.boundary) (h2 : t ∈ ev.child.boundary) (h : place J ev s = place J ev t) :
    s = t := by
  unfold place at h
  cases hA : sideOption ev.child with
  | none => exact absurd hA hs
  | some A =>
    simp only [hA] at h
    exact A.names.symm.injective ((List.idxOf_inj (cap_mem A h1)).1 h)

theorem plan_spec {ev : Ev J} {P : Plan} (h : planOf J w ev = some P) :
    sideOption ev.child ≠ none ∧ kept J w ev ≠ [] ∧ P.p = ev.child.filling.1 ∧
      P.E = ((kept J w ev).map (place J ev)).toFinset ∧ 0 < ev.child.filling.1 := by
  unfold planOf at h
  cases hA : sideOption ev.child with
  | none => simp [hA] at h
  | some A =>
    simp only [hA] at h
    split_ifs at h with hc
    cases h
    exact ⟨by simp, hc.2, rfl, rfl, hc.1⟩

theorem plan_good {ev : Ev J} {P : Plan} (h : planOf J w ev = some P) : P.Good := by
  obtain ⟨hs, hk, hp, hE, h0⟩ := plan_spec J w h
  refine ⟨hp ▸ h0, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hk
    exact ⟨place J ev t, by rw [hE]; simp only [List.mem_toFinset, List.mem_map]; exact ⟨t, ht, rfl⟩⟩
  · intro e he
    rw [hE, List.mem_toFinset, List.mem_map] at he
    obtain ⟨t, ht, rfl⟩ := he
    rw [hp]
    exact place_lt J hs (kept_mem J w ht).2

theorem elig_mem {t : ℕ} (h : t ∈ elig J w) : t ∈ J.interior.boundary := by
  unfold elig at h
  cases w with
  | none => exact h
  | some p => exact List.mem_of_mem_take (List.mem_of_mem_drop h)

theorem interior_injective : Function.Injective J.interior.dart := fun _ _ h =>
  Sum.inl.inj (Sum.inl.inj (J.darts.symm.injective h))

theorem start_valid (hD : 0 < D.1) (u : Seeds) :
    CallerValid (x := seeded J u) (startCaller J u w) := by
  cases w with
  | none => exact fresh_valid (x := seeded J u) J.interior (interior_injective J) true
  | some p => exact ⟨interior_injective J, fun _ ht => elig_mem J (some p) ht, .inl hD⟩

/-! The root caller when only its list of targets is changed. -/

def ov (key : List ℕ) (u : Seeds) (τ : ℕ → ℝ) : Seeds := fun q =>
  if q.1 = 2 ∧ q.2.1 = key then τ q.2.2 else u q

theorem ov_source (key : List ℕ) (u τ) : sourceSeed (ov key u τ) key = sourceSeed u key := by
  simp [sourceSeed, ov]

theorem ov_target (key : List ℕ) (u τ) : targetSeed (ov key u τ) key = τ := by
  funext j; simp [targetSeed, ov]

theorem ov_measurable (key : List ℕ) : Measurable fun p : Seeds × (ℕ → ℝ) => ov key p.1 p.2 := by
  refine measurable_pi_iff.2 fun q => ?_
  unfold ov
  split_ifs
  · exact (measurable_pi_apply _).comp measurable_snd
  · exact (measurable_pi_apply _).comp measurable_fst

theorem ov_law (key : List ℕ) :
    (seedsLaw.prod (Measure.infinitePi fun _ : ℕ => seedLaw)).map (fun p => ov key p.1 p.2) =
      seedsLaw := by
  have : IsProbabilityMeasure seedLaw := P657.seed_probability
  have hinj : Function.Injective fun j : ℕ => ((2, key, j) : SeedKey) := fun i j h => by
    simpa using h
  have h1 : seedsLaw.map (fun u : Seeds => targetSeed u key) =
      Measure.infinitePi fun _ : ℕ => seedLaw := P348.infinitePi_reindex seedLaw hinj
  have h2 := override_law seedLaw {q : SeedKey | q.1 = 2 ∧ q.2.1 = key}
  have hm : Measurable (Prod.map id (fun u : Seeds => targetSeed u key) : Seeds × Seeds → _) :=
    measurable_id.prodMap (targets_measurable key)
  rw [← h1]
  conv_lhs => rw [← Measure.map_id (μ := seedsLaw)]
  rw [Measure.map_id, show seedsLaw.prod (seedsLaw.map fun u : Seeds => targetSeed u key) =
      (seedsLaw.prod seedsLaw).map (Prod.map id fun u : Seeds => targetSeed u key) by
    rw [← Measure.map_prod_map _ _ measurable_id (targets_measurable key), Measure.map_id],
    Measure.map_map (ov_measurable key) hm]
  refine Eq.trans (congrArg (fun f => Measure.map f (seedsLaw.prod seedsLaw)) ?_) h2
  funext p q
  obtain ⟨q1, q2, q3⟩ := q
  by_cases h : q1 = 2 ∧ q2 = key
  · obtain ⟨rfl, rfl⟩ := h
    simp [ov, targetSeed]
  · simp [ov, h]

variable (u : Seeds)

theorem start_ov (τ : ℕ → ℝ) : startCaller J (ov J.interior.key u τ) w = startCaller J u w :=
  start_congr J w (ov_source _ _ _)

theorem rim_length : (startCaller J u w).originalRim.length = D.1 := by
  cases w with
  | none =>
    change (List.rotate _ _).length = _
    rw [List.length_rotate, boundary_length]; rfl
  | some p => exact boundary_length _

/-- The label of a slot of the old rim. -/
def lab (a : ℕ) : ℕ := (startCaller J u w).originalRim[a]?.getD 0

theorem lab_surj {t : ℕ} (h : t ∈ elig J w) : ∃ a < D.1, lab J w u a = t := by
  have hm : t ∈ (startCaller J u w).originalRim := by
    have := elig_mem J w h
    cases w with
    | none => exact List.mem_rotate.2 this
    | some p => exact this
  obtain ⟨a, ha, he⟩ := List.getElem_of_mem hm
  exact ⟨a, by rwa [rim_length] at ha, by simp [lab, List.getElem?_eq_getElem ha, he]⟩

theorem targetAt_ov (hD : 0 < D.1) (τ : ℕ → ℝ) (j : ℕ) :
    (startCaller J u w).targetAt (seeded J (ov J.interior.key u τ)) j =
      some (lab J w u (slot D.1 (τ j))) := by
  have hl := rim_length J w u
  have hs := slot_lt hD (τ j)
  simp only [FanCaller.targetAt, start_pool, ov_target, cyclicSlot, hl, hD, dite_true]
  simp only [lab, slot_eq hD] at hs ⊢
  change (startCaller J u w).originalRim[⌊τ j * (D.1 : ℝ)⌋₊ % D.1]? = _
  rw [List.getElem?_eq_getElem (by omega)]
  rfl

def Hit (a : ℕ) : Prop := lab J w u a ∈ elig J w ∧ lab J w u a ≠ (startCaller J u w).active

/-- The target in terms of the slots. -/
theorem target_ov (hD : 0 < D.1) (τ : ℕ → ℝ) (o : Option ℕ) :
    (startCaller J u w).target (seeded J (ov J.interior.key u τ)) = o ↔
      match o with
      | none => ∀ j, ¬ Hit J w u (slot D.1 (τ j))
      | some t => ∃ j, (Hit J w u (slot D.1 (τ j)) ∧ lab J w u (slot D.1 (τ j)) = t) ∧
          ∀ i < j, ¬ Hit J w u (slot D.1 (τ i)) := by
  have hp : ∀ j, (∃ t, (startCaller J u w).targetAt (seeded J (ov J.interior.key u τ)) j = some t ∧
      t ∈ (startCaller J u w).eligible ∧ t ≠ (startCaller J u w).active) ↔
      Hit J w u (slot D.1 (τ j)) := by
    intro j; rw [targetAt_ov J w u hD, start_eligible]; simp [Hit]
  unfold FanCaller.target
  by_cases h : ∃ j, ∃ t, (startCaller J u w).targetAt (seeded J (ov J.interior.key u τ)) j = some t ∧
      t ∈ (startCaller J u w).eligible ∧ t ≠ (startCaller J u w).active
  · rw [dite_eq_left h, targetAt_ov J w u hD]
    have h1 := (hp _).1 (Nat.find_spec h)
    have h2 : ∀ i < Nat.find h, ¬ Hit J w u (slot D.1 (τ i)) := fun i hi h' =>
      Nat.find_min h hi ((hp i).2 h')
    cases o with
    | none => simp only [reduceCtorEq, false_iff]; exact fun h' => h' _ h1
    | some t =>
      simp only [Option.some.injEq]
      constructor
      · intro ht; exact ⟨_, ⟨h1, ht⟩, h2⟩
      · rintro ⟨j, ⟨hj, ht⟩, hm⟩
        have : j = Nat.find h := by
          rcases lt_trichotomy j (Nat.find h) with hl | hl | hl
          · exact absurd hj (h2 j hl)
          · exact hl
          · exact absurd h1 (hm _ hl)
        rw [← this]; exact ht
  · rw [dite_eq_right h]
    have h' : ∀ j, ¬ Hit J w u (slot D.1 (τ j)) := fun j hj => h ⟨j, (hp j).2 hj⟩
    cases o with
    | none => simpa using h'
    | some t => simp only [reduceCtorEq, false_iff]; rintro ⟨j, ⟨hj, -⟩, -⟩; exact h' j hj

/-- The trace is a function of the target alone. -/
def trO (o : Option ℕ) : List (Ev J) := match o with
  | none => []
  | some t => routeTrace (seeded J u) (startCaller J u w).disk (startCaller J u w).sourceIndex
      ((startCaller J u w).disk.boundary.idxOf t)

theorem trace_ov (τ : ℕ → ℝ) {o : Option ℕ}
    (h : (startCaller J u w).target (seeded J (ov J.interior.key u τ)) = o) :
    trace J w (ov J.interior.key u τ) = trO J w u o := by
  unfold trace
  rw [start_ov]
  unfold callerTrace trO
  rw [h]
  cases o with
  | none => rfl
  | some t => exact route_congr (fun l => by simp [ov]) _ _ _

end CriticalFK.P956

#print axioms CriticalFK.P956.trace_ov
#print axioms CriticalFK.P956.ov_law
#print axioms CriticalFK.P956.plan_good
