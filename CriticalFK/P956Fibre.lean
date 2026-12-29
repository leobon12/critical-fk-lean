import CriticalFK.P956Core

/-! P956: for a fixed root disk and fixed other seeds, the child tapes are fresh. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P956
open I01 S48 P657 P842 P656

variable {D : S08.Filling} (J : JoinedDisk D.1 D.2) (w : Window) (u : Seeds)

def listLaw : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => seedLaw

instance listLaw_prob : IsProbabilityMeasure listLaw := by
  have : IsProbabilityMeasure seedLaw := P657.seed_probability
  unfold listLaw; infer_instance

/-- The slots of a list. -/
def slotsOf (n : ℕ) (τ : ℕ → ℝ) (j : ℕ) : Fin (n+1) := ⟨slot (n+1) (τ j), slot_lt n.succ_pos _⟩

theorem slotsOf_measurable (n : ℕ) : Measurable (slotsOf n) :=
  measurable_pi_iff.2 fun j => (slotFin_measurable n).comp (measurable_pi_apply j)

theorem slotsOf_law (n : ℕ) : listLaw.map (slotsOf n) = Measure.infinitePi fun _ : ℕ => slotLaw n := by
  have : IsProbabilityMeasure seedLaw := P657.seed_probability
  exact Measure.infinitePi_map_pi (fun _ : ℕ => seedLaw) (fun _ => slotFin_measurable n)

def Target (o : Option ℕ) (τ : ℕ → ℝ) : Prop :=
  (startCaller J u w).target (seeded J (ov J.interior.key u τ)) = o

/-- The event of the target, read from the classes. -/
def TargetTag (o : Option ℕ) (G : ℕ → ℕ × Bool × Bool) : Prop := match o with
  | none => ∀ j, (G j).2.1 = false
  | some _ => ∃ j, ((G j).2.1 = true ∧ (G j).2.2 = true) ∧ ∀ i < j, (G i).2.1 = false

theorem targetTag_measurable (o : Option ℕ) : MeasurableSet {G | TargetTag o G} := by
  have h : ∀ (j : ℕ) (p : ℕ × Bool × Bool → Prop),
      MeasurableSet {G : ℕ → ℕ × Bool × Bool | p (G j)} := fun j p =>
    measurable_pi_apply j (.of_discrete (s := {x | p x}))
  cases o with
  | none =>
    simp only [TargetTag, ofPred_forall]
    exact .iInter fun j => h j (fun x => x.2.1 = false)
  | some t =>
    simp only [TargetTag, ofPred_exists, ofPred_and, ofPred_forall]
    exact .iUnion fun j => ((h j (fun x => x.2.1 = true)).inter (h j (fun x => x.2.2 = true))).inter
      (.iInter fun i => .iInter fun _ => h i (fun x => x.2.1 = false))

theorem target_tag {n : ℕ} (hn : D.1 = n + 1) (tr : List (Ev J)) (o : Option ℕ) (τ : ℕ → ℝ) :
    Target J w u o τ ↔ TargetTag o fun j => gT J w u tr o n (slotsOf n τ j) := by
  unfold Target
  rw [target_ov J w u (by omega), hn]
  have h1 : ∀ j, (gT J w u tr o n (slotsOf n τ j)).2.1 = true ↔ Hit J w u (slot (n+1) (τ j)) :=
    fun j => decide_eq_true_iff
  have h2 : ∀ j, (gT J w u tr o n (slotsOf n τ j)).2.1 = false ↔ ¬ Hit J w u (slot (n+1) (τ j)) :=
    fun j => decide_eq_false_iff_not
  have h3 : ∀ j, (gT J w u tr o n (slotsOf n τ j)).2.2 = true ↔
      o = some (lab J w u (slot (n+1) (τ j))) := fun j => decide_eq_true_iff
  cases o with
  | none => exact forall_congr' fun j => (h2 j).symm
  | some t =>
    refine exists_congr fun j => and_congr (and_congr (h1 j).symm ?_)
      (forall_congr' fun i => imp_congr Iff.rfl (h2 i).symm)
    exact ⟨fun h => (h3 j).2 (congrArg some h.symm), fun h => (Option.some.inj ((h3 j).1 h)).symm⟩

/-- The record on the event that the target is `o`. -/
def recO (tr : List (Ev J)) (o : Option ℕ) (T : ℕ → ℕ) : Record × (ℕ → S08.Filling) :=
  (((frameAt (startCaller J u w).disk.boundary (startCaller J u w).sourceIndex
      ((startCaller J u w).disk.boundary.idxOf (o.getD (startCaller J u w).active))).lengths,
    tr.map (·.step), sourceSeed u J.interior.key, T), fillT J tr)

theorem recO_measurable (tr : List (Ev J)) (o : Option ℕ) : Measurable (recO J w u tr o) :=
  (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id))).prodMk
    measurable_const

theorem rec_ov {n : ℕ} (hn : D.1 = n + 1) (tr : List (Ev J)) {o : Option ℕ} {τ : ℕ → ℝ}
    (h : Target J w u o τ) : recT J w (ov J.interior.key u τ) tr =
      recO J w u tr o fun j => (gT J w u tr o n (slotsOf n τ j)).1 := by
  unfold Target at h
  simp only [recT, recO, start_ov, callerSplit, h, ov_source,
    targetAt_ov J w u (by omega : 0 < D.1), gT, slotsOf, hn]

/-- One target: the lists of the children are free of the record. -/
theorem list_law (hl : SharedListLaw) (hD : 0 < D.1) (o : Option ℕ)
    {B : Set (Record × (ℕ → S08.Filling))} (hB : MeasurableSet B)
    {C : Set (ℕ → ℕ → ℕ)} (hC : MeasurableSet C) :
    listLaw {τ | (Target J w u o τ ∧ recT J w (ov J.interior.key u τ) (trO J w u o) ∈ B) ∧
        streams J w (ov J.interior.key u τ) (trO J w u o) ∈ C} =
      listLaw {τ | Target J w u o τ ∧ recT J w (ov J.interior.key u τ) (trO J w u o) ∈ B} *
        (Measure.infinitePi fun i => planLaw (plans J w (trO J w u o) i)) C := by
  by_cases hne : ∃ τ, Target J w u o τ
  swap
  · have h0 : ∀ τ, ¬ Target J w u o τ := fun τ h => hne ⟨τ, h⟩
    simp [h0]
  obtain ⟨τ₀, h0⟩ := hne
  have hsep := sep_of_target J w u hD h0
  obtain ⟨n, hn⟩ : ∃ n, D.1 = n + 1 := ⟨D.1 - 1, by omega⟩
  generalize htr : trO J w u o = tr at hsep ⊢
  have := slotLaw_prob n
  let c : ℕ → Fin (n+1) := fun _ => 0
  let BO : Set (ℕ → ℕ × Bool × Bool) :=
    {G | TargetTag o G} ∩ (fun G => recO J w u tr o fun j => (G j).1) ⁻¹' B
  have hBO : MeasurableSet BO := (targetTag_measurable o).inter
    (((recO_measurable J w u tr o).comp (measurable_pi_iff.2 fun j =>
      measurable_fst.comp (measurable_pi_apply j))) hB)
  let F : (ℕ → ℕ → Fin (n+1)) → ℕ → ℕ → ℕ := fun y i m =>
    if i ∈ Is J w tr then num J w u tr i (y i m) else 0
  have hF : Measurable F := by
    refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun m => ?_
    by_cases hi : i ∈ Is J w tr
    · simp only [F, ite_eq_left hi]
      exact (Measurable.of_discrete (f := fun a : Fin (n+1) => num J w u tr i a)).comp
        ((measurable_pi_apply m).comp (measurable_pi_apply i))
    · simp only [F, ite_eq_right hi]; exact measurable_const
  have hB1 : ∀ τ, (Target J w u o τ ∧ recT J w (ov J.interior.key u τ) tr ∈ B) ↔
      (fun j => gT J w u tr o n (slotsOf n τ j)) ∈ BO := by
    intro τ
    simp only [BO, mem_inter_iff, mem_ofPred_eq, mem_preimage, ← target_tag J w u hn tr o τ]
    refine and_congr_right fun h => ?_
    rw [rec_ov J w u hn tr h]
  have hcl := class_law hl (slotLaw n) (fun a => by rw [slotLaw_singleton]; simp)
    (gT J w u tr o n) (Is J w tr) (Qs J w u tr n) (fun i hi => class_nonempty hn hi)
    (fun i hi => class_iff hsep hi) (fun i _ j _ hij => class_disjoint hsep hij) c hBO (hF hC)
  obtain ⟨hm1, hm2, hcl⟩ := hcl
  rw [← slotsOf_law, Measure.map_apply (slotsOf_measurable n) hm1,
    Measure.map_apply (slotsOf_measurable n) hm2, ← Measure.map_apply hF hC, pushed_law hn] at hcl
  convert hcl using 2
  · congr 1
    ext τ
    simp only [mem_ofPred_eq, mem_preimage, hB1]
    refine and_congr_right fun _ => ?_
    rw [streams_ov hn τ c]
    rfl
  · congr 1
    ext τ
    simp only [mem_ofPred_eq, mem_preimage, hB1]

theorem target_measurable (hD : 0 < D.1) (o : Option ℕ) : MeasurableSet {τ | Target J w u o τ} := by
  obtain ⟨n, hn⟩ : ∃ n, D.1 = n + 1 := ⟨D.1 - 1, by omega⟩
  have h : {τ | Target J w u o τ} =
      (fun τ j => gT J w u [] o n (slotsOf n τ j)) ⁻¹' {G | TargetTag o G} := by
    ext τ; exact target_tag J w u hn [] o τ
  rw [h]
  exact (measurable_pi_iff.2 fun j => (Measurable.of_discrete (f := gT J w u [] o n)).comp
    ((measurable_pi_apply j).comp (slotsOf_measurable n))) (targetTag_measurable o)

theorem ov_right : Measurable fun τ : ℕ → ℝ => ov J.interior.key u τ :=
  (ov_measurable _).comp measurable_prodMk_left

theorem plans_good (tr : List (Ev J)) (i : ℕ) (P : Plan) (h : plans J w tr i = some P) : P.Good := by
  obtain ⟨ev, -, hp⟩ := Option.bind_eq_some_iff.1 h
  exact plan_good J w hp

/-- One target, with the raw tapes. -/
theorem tape_law (hl : SharedListLaw) (hD : 0 < D.1) (hJ : joinedDisk D.2 = some J)
    (hr : Measurable (rootRecord w)) (o : Option ℕ)
    {B : Set (Record × (ℕ → S08.Filling))} (hB : MeasurableSet B) {C : Set Tapes}
    (hC : MeasurableSet C) :
    (listLaw.prod tapesLaw) {p | (Target J w u o p.1 ∧
        recT J w (ov J.interior.key u p.1) (trO J w u o) ∈ B) ∧
        tapesT J w (ov J.interior.key u p.1) (trO J w u o) p.2 ∈ C} =
      listLaw {τ | Target J w u o τ ∧ recT J w (ov J.interior.key u τ) (trO J w u o) ∈ B} *
        tapesLaw C := by
  have := fun i => planLaw_prob (plans_good J w (trO J w u o) i)
  let A : (ℕ → ℕ → ℕ) × Tapes → Tapes := fun q i => applyPlan (plans J w (trO J w u o) i) (q.1 i) (q.2 i)
  have hA : Measurable A := replace_measurable (plans J w (trO J w u o))
  have hB' : MeasurableSet {τ | Target J w u o τ ∧
      recT J w (ov J.interior.key u τ) (trO J w u o) ∈ B} :=
    (target_measurable J w u hD o).inter
      (((recT_measurable J w hJ hr _).comp (ov_right J u)) hB)
  have hS : MeasurableSet {p : (ℕ → ℝ) × Tapes | (Target J w u o p.1 ∧
        recT J w (ov J.interior.key u p.1) (trO J w u o) ∈ B) ∧
        tapesT J w (ov J.interior.key u p.1) (trO J w u o) p.2 ∈ C} :=
    (measurable_fst hB').inter (((tapesT_measurable J w (trO J w u o)).comp
      (((ov_right J u).comp measurable_fst).prodMk measurable_snd)) hC)
  rw [Measure.prod_apply_symm hS]
  have h1 : ∀ r : Tapes, listLaw ((fun τ => (τ, r)) ⁻¹' {p : (ℕ → ℝ) × Tapes | (Target J w u o p.1 ∧
        recT J w (ov J.interior.key u p.1) (trO J w u o) ∈ B) ∧
        tapesT J w (ov J.interior.key u p.1) (trO J w u o) p.2 ∈ C}) =
      listLaw {τ | Target J w u o τ ∧ recT J w (ov J.interior.key u τ) (trO J w u o) ∈ B} *
        (Measure.infinitePi fun i => planLaw (plans J w (trO J w u o) i))
          ((fun s => (s, r)) ⁻¹' (A ⁻¹' C)) := fun r =>
    list_law J w u hl hD o hB (measurable_prodMk_right (hA hC))
  simp_rw [h1]
  rw [lintegral_const_mul _ (measurable_measure_prodMk_right (hA hC)),
    ← Measure.prod_apply_symm (hA hC), ← Measure.map_apply hA hC,
    tapes_law (plans_good J w (trO J w u o))]

/-- All targets together. -/
theorem fibre_law (hl : SharedListLaw) (hD : 0 < D.1) (hJ : joinedDisk D.2 = some J)
    (hr : Measurable (rootRecord w))
    {B : Set (Record × (ℕ → S08.Filling))} (hB : MeasurableSet B) {C : Set Tapes}
    (hC : MeasurableSet C) :
    (listLaw.prod tapesLaw) {p | recT J w (ov J.interior.key u p.1)
          (trace J w (ov J.interior.key u p.1)) ∈ B ∧
        tapesT J w (ov J.interior.key u p.1) (trace J w (ov J.interior.key u p.1)) p.2 ∈ C} =
      listLaw {τ | recT J w (ov J.interior.key u τ) (trace J w (ov J.interior.key u τ)) ∈ B} *
        tapesLaw C := by
  let X : Option ℕ → Set (ℕ → ℝ) := fun o => {τ | Target J w u o τ ∧
    recT J w (ov J.interior.key u τ) (trO J w u o) ∈ B}
  let Y : Option ℕ → Set ((ℕ → ℝ) × Tapes) := fun o => {p | (Target J w u o p.1 ∧
        recT J w (ov J.interior.key u p.1) (trO J w u o) ∈ B) ∧
        tapesT J w (ov J.interior.key u p.1) (trO J w u o) p.2 ∈ C}
  have hX : ∀ o, MeasurableSet (X o) := fun o => (target_measurable J w u hD o).inter
      (((recT_measurable J w hJ hr _).comp (ov_right J u)) hB)
  have hY : ∀ o, MeasurableSet (Y o) := fun o =>
    (measurable_fst (hX o)).inter (((tapesT_measurable J w (trO J w u o)).comp
      (((ov_right J u).comp measurable_fst).prodMk measurable_snd)) hC)
  have e1 : {τ | recT J w (ov J.interior.key u τ) (trace J w (ov J.interior.key u τ)) ∈ B} =
      ⋃ o, X o := by
    ext τ
    simp only [mem_iUnion, X, mem_ofPred_eq]
    constructor
    · intro h; exact ⟨_, rfl, by rwa [← trace_ov J w u τ rfl]⟩
    · rintro ⟨o, h, h'⟩; rwa [trace_ov J w u τ h]
  have e2 : {p : (ℕ → ℝ) × Tapes | recT J w (ov J.interior.key u p.1)
          (trace J w (ov J.interior.key u p.1)) ∈ B ∧
        tapesT J w (ov J.interior.key u p.1) (trace J w (ov J.interior.key u p.1)) p.2 ∈ C} =
      ⋃ o, Y o := by
    ext p
    simp only [mem_iUnion, Y, mem_ofPred_eq]
    constructor
    · intro h; refine ⟨_, ⟨rfl, ?_⟩, ?_⟩ <;> rw [← trace_ov J w u p.1 rfl]
      · exact h.1
      · exact h.2
    · rintro ⟨o, ⟨h, h'⟩, h''⟩; rw [trace_ov J w u p.1 h]; exact ⟨h', h''⟩
  rw [e1, e2, measure_iUnion _ hX, measure_iUnion _ hY, ← ENNReal.tsum_mul_right]
  · exact tsum_congr fun o => tape_law J w u hl hD hJ hr o hB hC
  · intro o o' hoo
    exact Set.disjoint_left.2 fun p h h' => hoo (h.1.1.symm.trans h'.1.1)
  · intro o o' hoo
    exact Set.disjoint_left.2 fun p h h' => hoo (h.1.symm.trans h'.1)

end CriticalFK.P956

#print axioms CriticalFK.P956.fibre_law
