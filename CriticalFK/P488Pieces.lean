import CriticalFK.P488Laws
import CriticalFK.P488Tools

/-! P488: the pieces of one disk, drawn given word and path: a matched piece from the sample of its jump, every other
piece from its own law; one piece may be a hole. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical unitInterval
namespace CriticalFK.P488
open S48

/-- A word and the limit path. -/
abbrev State := Word × S07.CornerPath
/-- Samples for the jumps (and spare ones), and one uniform number for each piece. -/
abbrev Seeds (Ω : Type) := (ℕ ⊕ ℕ → Ω) × (ℕ → I)

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω}

def seedsLaw (T : TreeSpace Ω) : Measure (Seeds Ω) :=
  (Measure.infinitePi fun _ : ℕ ⊕ ℕ => T.law).prod (Measure.infinitePi fun _ : ℕ => volume)

/-- The step `i` belongs to the jump number `m`. -/
def Owns (s : ℕ → State → ℕ) (y : State) (m i : ℕ) : Prop :=
  (S07.jumpEnumeration y.2 m).isSome ∧ s m y = i ∧ i < y.1.2.length
def own (s : ℕ → State → ℕ) (y : State) (i : ℕ) : Option ℕ := if h : ∃ m, Owns s y m i then some (Nat.find h) else none
/-- The step of the picked jump. -/
def hole (s : ℕ → State → ℕ) (pick : S07.CornerPath → Option ℕ) (y : State) : Option ℕ :=
  (pick y.2).bind fun m => if Owns s y m (s m y) then some (s m y) else none
def perim (s : ℕ → State → ℕ) (pick : S07.CornerPath → Option ℕ) (y : State) : ℕ := (hole s pick y).elim 0 (childAt y.1)
def put (h : Option ℕ) (f : ℕ → FDisk) (C : FDisk) : ℕ → FDisk := h.elim f fun i => Function.update f i C
def slot (o : Option ℕ) (i : ℕ) : ℕ ⊕ ℕ := o.elim (.inr i) .inl
def pieces (H : ℕ → Ω → I → FDisk) (S : Word → ℕ → I → FDisk) (s : ℕ → State → ℕ) (y : State) (z : Seeds Ω) (i : ℕ) : FDisk :=
  if (own s y i).isSome then H (childAt y.1 i) (z.1 (slot (own s y i) i)) (z.2 i) else S y.1 i (z.2 i)

variable {s : ℕ → State → ℕ} {pick : S07.CornerPath → Option ℕ} {H : ℕ → Ω → I → FDisk} {S : Word → ℕ → I → FDisk}

lemma own_spec {y : State} {i m : ℕ} (h : own s y i = some m) : Owns s y m i := by
  unfold own at h; split_ifs at h with h1
  obtain rfl := Option.some.inj h; exact Nat.find_spec h1

lemma own_none {y : State} {i : ℕ} : own s y i = none ↔ ∀ m, ¬ Owns s y m i := by
  unfold own; split_ifs with h1
  · simpa using h1
  · simpa using h1

lemma own_some_iff {y : State} {i m : ℕ} : own s y i = some m ↔ Owns s y m i ∧ ∀ m' < m, ¬ Owns s y m' i := by
  constructor
  · intro h
    refine ⟨own_spec h, fun m' hm => ?_⟩
    unfold own at h; split_ifs at h with h1
    obtain rfl := Option.some.inj h; exact Nat.find_min h1 hm
  · rintro ⟨h1, h2⟩
    have hex : ∃ m, Owns s y m i := ⟨m, h1⟩
    unfold own; rw [dite_eq_left hex]
    exact congrArg some ((Nat.find_eq_iff hex).2 ⟨h1, h2⟩)

lemma hole_spec {y : State} {i : ℕ} (h : hole s pick y = some i) : ∃ m, pick y.2 = some m ∧ s m y = i ∧ i < y.1.2.length := by
  unfold hole at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨m, h1, h2⟩ := h
  split_ifs at h2 with h3
  obtain rfl := Option.some.inj h2
  exact ⟨m, h1, rfl, h3.2.2⟩

/-! ### Measurability -/

lemma measurableSet_owns (hs : ∀ m, Measurable (s m)) (m i : ℕ) : MeasurableSet {y | Owns s y m i} := by
  have := P163.countable_step
  have := P163.countable_lengths
  exact (measurable_snd (measurable_code_get m).2).inter (((hs m) (measurableSet_singleton i)).inter
    (measurable_fst (MeasurableSet.of_discrete (s := {q : Word | i < q.2.length}))))

lemma measurable_own (hs : ∀ m, Measurable (s m)) (i : ℕ) : Measurable fun y => own s y i := by
  refine measurable_to_countable' fun o => ?_
  cases o with
  | none =>
    have e : (fun y => own s y i) ⁻¹' {none} = ⋂ m, {y | Owns s y m i}ᶜ := by
      ext y; simp [own_none]
    rw [e]; exact .iInter fun m => (measurableSet_owns hs m i).compl
  | some m =>
    have e : (fun y => own s y i) ⁻¹' {some m} = {y | Owns s y m i} ∩ ⋂ m', ⋂ _ : m' < m, {y | Owns s y m' i}ᶜ := by
      ext y; simp [own_some_iff]
    rw [e]
    exact (measurableSet_owns hs m i).inter (.iInter fun m' => .iInter fun _ => (measurableSet_owns hs m' i).compl)

lemma measurable_hole (hs : ∀ m, Measurable (s m)) (hp : Measurable pick) : Measurable (hole s pick) := by
  have h1 : ∀ m, Measurable fun y : State => if Owns s y m (s m y) then some (s m y) else none := fun m => by
    refine Measurable.ite ?_ ((Measurable.of_discrete (f := (some : ℕ → Option ℕ))).comp (hs m)) measurable_const
    have e : {y | Owns s y m (s m y)} = ⋃ i, {y | Owns s y m i} := by
      ext y
      simp only [mem_ofPred_eq, mem_iUnion]
      exact ⟨fun h => ⟨_, h⟩, fun ⟨i, h⟩ => by rwa [h.2.1]⟩
    rw [e]; exact .iUnion fun i => measurableSet_owns hs m i
  have h2 : Measurable fun x : Option ℕ × State => x.1.bind fun m => if Owns s x.2 m (s m x.2) then some (s m x.2) else none := by
    refine measurable_from_prod_countable_right fun o => ?_
    cases o with
    | none => exact measurable_const
    | some m => exact h1 m
  exact h2.comp ((hp.comp measurable_snd).prodMk measurable_id)

lemma measurable_childAt {X : Type} [MeasurableSpace X] {f : X → Word} {g : X → ℕ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => childAt (f x) (g x) := by
  have := P163.countable_step
  have := P163.countable_lengths
  exact (Measurable.of_discrete (f := fun y : Word × ℕ => childAt y.1 y.2)).comp (hf.prodMk hg)

lemma measurable_perim (hs : ∀ m, Measurable (s m)) (hp : Measurable pick) : Measurable (perim s pick) := by
  have := P163.countable_step
  have := P163.countable_lengths
  exact (Measurable.of_discrete (f := fun x : Option ℕ × Word => x.1.elim 0 (childAt x.2))).comp
    ((measurable_hole hs hp).prodMk measurable_fst)

lemma measurable_put : Measurable fun x : Option ℕ × ((ℕ → FDisk) × FDisk) => put x.1 x.2.1 x.2.2 := by
  refine measurable_from_prod_countable_right fun o => ?_
  cases o with
  | none => exact measurable_fst
  | some i =>
    refine Measurable.of_eval fun j => ?_
    by_cases h : j = i
    · subst h; simpa [put] using measurable_snd
    · have h3 : Measurable fun c : (ℕ → FDisk) × FDisk => c.1 j := (measurable_pi_apply j).comp measurable_fst
      simpa [put, h] using h3

lemma measurable_pieces (hs : ∀ m, Measurable (s m)) (hH : ∀ p, Measurable (Function.uncurry (H p)))
    (hS : ∀ q i, Measurable (S q i)) : Measurable (Function.uncurry (pieces H S s)) := by
  have := P163.countable_step
  have := P163.countable_lengths
  refine Measurable.of_eval fun i => ?_
  have h1 : Measurable fun x : (Word × Option ℕ) × Seeds Ω =>
      if x.1.2.isSome then H (childAt x.1.1 i) (x.2.1 (slot x.1.2 i)) (x.2.2 i) else S x.1.1 i (x.2.2 i) := by
    refine measurable_from_prod_countable_right fun o => ?_
    dsimp only
    split_ifs
    · have h3 : Measurable fun z : Seeds Ω => (z.1 (slot o.2 i), z.2 i) := by fun_prop
      exact (hH _).comp h3
    · exact (hS _ _).comp ((measurable_pi_apply i).comp measurable_snd)
  have h2 : Measurable fun x : State × Seeds Ω => ((x.1.1, own s x.1 i), x.2) :=
    (measurable_fst.fst.prodMk ((measurable_own hs i).comp measurable_fst)).prodMk measurable_snd
  exact h1.comp h2

/-! ### Laws -/

/-- What is known about the word: detached pieces are critical disks. -/
def Critical (q : Word) : Prop := ∀ i, i ≠ q.2.length → pl q i = finiteLaw (childAt q i)

theorem pieces_law (hT : IsDiskTree T) (hH : ∀ p, Measurable (Function.uncurry (H p)))
    (hH' : ∀ p, (T.law.prod volume).map (Function.uncurry (H p)) = finiteLaw p) (hS : ∀ q i, Measurable (S q i))
    (hS' : ∀ q i, (volume : Measure I).map (S q i) = pl q i) {y : State} (hy : Critical y.1) :
    MeasurePreserving (pieces H S s y) (seedsLaw T) (Measure.infinitePi (pl y.1)) := by
  have := hT.1
  have hinj : Function.Injective fun i => slot (own s y i) i := by
    intro i j hij
    dsimp only at hij
    cases hi : own s y i with
    | none =>
      cases hj : own s y j with
      | none => rw [hi, hj] at hij; exact Sum.inr_injective hij
      | some m => rw [hi, hj] at hij; exact absurd hij (by simp [slot])
    | some m =>
      cases hj : own s y j with
      | none => rw [hi, hj] at hij; exact absurd hij (by simp [slot])
      | some m' =>
        rw [hi, hj] at hij
        obtain rfl : m = m' := Sum.inl_injective hij
        exact (own_spec hi).2.1.symm.trans (own_spec hj).2.1
  let F : ℕ → Ω × I → FDisk := fun i z => if (own s y i).isSome then H (childAt y.1 i) z.1 z.2 else S y.1 i z.2
  have hF : ∀ i, Measurable (F i) := fun i => by
    simp only [F]; split_ifs
    · exact hH _
    · exact (hS _ _).comp measurable_snd
  have hF' : ∀ i, (T.law.prod (volume : Measure I)).map (F i) = pl y.1 i := fun i => by
    cases hi : own s y i with
    | none =>
      have e : F i = S y.1 i ∘ Prod.snd := by funext z; simp [F, hi]
      rw [e, ← Measure.map_map (hS _ _) measurable_snd]
      change ((T.law.prod volume).snd).map _ = _
      rw [Measure.snd_prod, hS']
    | some m =>
      have e : F i = Function.uncurry (H (childAt y.1 i)) := by funext z; simp [F, hi, Function.uncurry]
      rw [e, hH', hy i (own_spec hi).2.2.ne]
  have a1 := (select_law T.law hinj).prod (MeasurePreserving.id (Measure.infinitePi fun _ : ℕ => (volume : Measure I)))
  have a2 := pair_law (J := ℕ) T.law (volume : Measure I)
  have a3 : MeasurePreserving (fun (x : ℕ → Ω × I) i => F i (x i)) (Measure.infinitePi fun _ : ℕ => T.law.prod volume)
      (Measure.infinitePi (pl y.1)) :=
    ⟨Measurable.of_eval fun i => (hF i).comp (measurable_pi_apply i), by
      rw [Measure.infinitePi_map_pi _ hF]; congr 1; funext i; exact hF' i⟩
  exact a3.comp (a2.comp a1)

theorem hole_law (hT : IsDiskTree T) (hH : ∀ p, Measurable (Function.uncurry (H p)))
    (hH' : ∀ p, (T.law.prod volume).map (Function.uncurry (H p)) = finiteLaw p) (hS : ∀ q i, Measurable (S q i))
    (hS' : ∀ q i, (volume : Measure I).map (S q i) = pl q i) {y : State} (hy : Critical y.1) :
    MeasurePreserving (fun z : Seeds Ω × FDisk => put (hole s pick y) (pieces H S s y z.1) z.2)
      ((seedsLaw T).prod (finiteLaw (perim s pick y))) (Measure.infinitePi (pl y.1)) := by
  have := hT.1
  have : IsProbabilityMeasure (seedsLaw T) := by unfold seedsLaw; infer_instance
  have h1 := pieces_law (s := s) hT hH hH' hS hS' hy
  cases hh : hole s pick y with
  | none => exact h1.comp measurePreserving_fst
  | some i =>
    obtain ⟨m, -, -, hi⟩ := hole_spec hh
    have h2 : finiteLaw (perim s pick y) = pl y.1 i := by rw [perim, hh, hy i hi.ne]; rfl
    rw [h2]
    have h3 := (update_law (pl y.1) i).comp (h1.prod (MeasurePreserving.id _))
    convert h3 using 1
    funext z j
    simp [put, Function.update_apply]

end CriticalFK.P488
#print axioms CriticalFK.P488.hole_law
#print axioms CriticalFK.P488.measurable_pieces
