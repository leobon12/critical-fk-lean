import CriticalFK.P227Portion
import CriticalFK.P227ReadLocal

/-! P227: when two paths have the same readout. The readout of a path is a list of portions between consecutive tokens
(source, markers, end). Two paths with the same markers in the same order have the same readout, as soon as the records
of consecutive tokens agree or are not read on both sides. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Classical
namespace CriticalFK.P227
open S11

inductive Tok where
  | src
  | mk (a : Curve)
  | tgt

variable {P Q : Curve} {A : List DirectedPortion}

def Tok.at (P : Curve) : Tok → Sph
  | .src => P.start
  | .mk a => markerPoint a
  | .tgt => P.finish

def Tok.val (P : Curve) : Tok → Endpoint Sph × Sph
  | .src => (Endpoint.source P.start, P.start)
  | .mk a => (Endpoint.marker a, markerPoint a)
  | .tgt => (Endpoint.target P.finish, P.finish)

theorem Tok.val_snd (P : Curve) (u : Tok) : (u.val P).2 = u.at P := by cases u <;> rfl

/-- The time of a token on the path. -/
def Tok.time (P : Curve) (u : Tok) : ℝ := P.firstTime {u.at P}

def toks (A : List DirectedPortion) (P : Curve) : List Tok :=
  [Tok.src] ++ (A.filter fun a => markerPoint a ∈ P.trace).map Tok.mk ++ [Tok.tgt]

theorem mem_toks {u : Tok} : u ∈ toks A P ↔ u = Tok.src ∨ u = Tok.tgt ∨ ∃ a ∈ A, markerPoint a ∈ P.trace ∧ u = Tok.mk a := by
  simp only [toks, List.mem_append, List.mem_singleton, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ((h | ⟨a, ⟨h1, h2⟩, rfl⟩) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨a, h1, h2, rfl⟩)
    · exact Or.inr (Or.inl h)
  · rintro (h | h | ⟨a, h1, h2, rfl⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr ⟨a, ⟨h1, h2⟩, rfl⟩)

theorem src_mem : Tok.src ∈ toks A P := mem_toks.2 (Or.inl rfl)
theorem tgt_mem : Tok.tgt ∈ toks A P := mem_toks.2 (Or.inr (Or.inl rfl))
theorem mk_mem {a : Curve} (ha : a ∈ A) (h : markerPoint a ∈ P.trace) : Tok.mk a ∈ toks A P :=
  mem_toks.2 (Or.inr (Or.inr ⟨a, ha, h, rfl⟩))

theorem Tok.on {u : Tok} (h : u ∈ toks A P) : u.at P ∈ P.trace := by
  rcases mem_toks.1 h with rfl | rfl | ⟨a, -, ha, rfl⟩
  · exact mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩
  · exact mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩
  · exact ha

theorem Tok.time_spec (hP : P.Simple) {u : Tok} (h : u ∈ toks A P) : u.time P ∈ unitInterval ∧ P.run (u.time P) = u.at P := by
  obtain ⟨t, ht, e⟩ := Tok.on h
  have h1 : u.time P = t := by unfold Tok.time; rw [← e]; exact P222.firstTime_run hP ht
  exact ⟨h1 ▸ ht, h1 ▸ e⟩

theorem time_src (hP : P.Simple) : Tok.src.time P = 0 := P222.firstTime_run hP ⟨le_rfl, zero_le_one⟩
theorem time_tgt (hP : P.Simple) : Tok.tgt.time P = 1 := P222.firstTime_run hP ⟨zero_le_one, le_rfl⟩

def record (R : Set Sph) (f : SphereMap) (P : Curve) (u v : Tok) : DirectedRecord Sph :=
  { initial := (u.val P).1, terminal := (v.val P).1, portion := P.part (u.time P) (v.time P)
    firstDirection := firstDirectionIn R f P (u.time P) (v.time P) }

/-- The record is read. -/
def Read (K : Set Sph) (V : Window) (r : DirectedRecord Sph) : Prop := (r.portion.trace ∩ K).Nonempty ∧ r.portion.trace ⊆ onSphere V

/-- The tokens in the order of the path. -/
def sorted (A : List DirectedPortion) (P : Curve) : List Tok := (toks A P).mergeSort fun u v => u.time P ≤ v.time P

theorem readout_sorted (K : Set Sph) (V : Window) (R : Set Sph) (f : SphereMap) (A : List DirectedPortion) (P : Curve) :
    anchoredReadout K V R f A P =
      (((sorted A P).zip (sorted A P).tail).map fun x => record R f P x.1 x.2).filter fun r => Read K V r := by
  have h : orderedEnds A P = (sorted A P).map (Tok.val P) := by
    unfold orderedEnds sorted
    rw [List.map_mergeSort (s := fun a b : Endpoint Sph × Sph => decide (P.firstTime {a.2} ≤ P.firstTime {b.2}))]
    · congr 1
      simp only [toks, List.map_append, List.map_cons, List.map_nil, List.map_map]; rfl
    · intro a _ b _
      simp only [Tok.val_snd]; rfl
  unfold anchoredReadout
  simp only [h]
  rw [← List.map_tail, List.zip_map, List.map_map]
  refine congrArg₂ List.filter (funext fun r => decide_eq_decide.2 Iff.rfl) (List.map_congr_left fun x _ => ?_)
  obtain ⟨u, v⟩ := x
  simp only [record, Tok.time, ← Tok.val_snd]
  rfl

theorem zip_tail_split {α : Type*} : ∀ (L : List α) {u v : α}, (u, v) ∈ L.zip L.tail → ∃ l₁ l₂, L = l₁ ++ u :: v :: l₂
  | [], _, _, h => by simp at h
  | [_], _, _, h => by simp at h
  | a :: b :: l, u, v, h => by
    rw [List.tail_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨[], l, rfl⟩
    · obtain ⟨l₁, l₂, e⟩ := zip_tail_split (b :: l) (by simpa using h)
      exact ⟨a :: l₁, l₂, by rw [e, List.cons_append]⟩

/-- Consecutive tokens of the path. -/
structure Next (A : List DirectedPortion) (P : Curve) (u v : Tok) : Prop where
  left : u ∈ toks A P
  right : v ∈ toks A P
  le : u.time P ≤ v.time P
  none : ∀ c ∈ toks A P, c.time P ≤ u.time P ∨ v.time P ≤ c.time P

theorem sorted_next {u v : Tok} (h : (u, v) ∈ (sorted A P).zip (sorted A P).tail) : Next A P u v := by
  have hp : (sorted A P).Pairwise fun u v => u.time P ≤ v.time P := by
    have := List.pairwise_mergeSort (le := fun u v : Tok => decide (u.time P ≤ v.time P))
      (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; exact h1.trans h2)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) (toks A P)
    simpa [sorted] using this
  have hm : ∀ c, c ∈ sorted A P ↔ c ∈ toks A P := fun c => List.mem_mergeSort
  obtain ⟨l₁, l₂, e⟩ := zip_tail_split _ h
  rw [e] at hp
  have h1 := List.pairwise_append.1 hp
  have h2 := List.pairwise_cons.1 h1.2.1
  have h3 := List.pairwise_cons.1 h2.2
  refine ⟨(hm u).1 (by rw [e]; simp), (hm v).1 (by rw [e]; simp), h2.1 v (by simp), fun c hc => ?_⟩
  have hc' := (hm c).2 hc
  rw [e] at hc'
  simp only [List.mem_append, List.mem_cons] at hc'
  rcases hc' with h | rfl | rfl | h
  · exact Or.inl (h1.2.2 c h u (by simp))
  · exact Or.inl le_rfl
  · exact Or.inr le_rfl
  · exact Or.inr (h3.1 c h)

theorem sorted_twice {u : Tok} (h : (u, u) ∈ (sorted A P).zip (sorted A P).tail) : u ≠ Tok.src ∧ u ≠ Tok.tgt := by
  obtain ⟨l₁, l₂, e⟩ := zip_tail_split _ h
  have key : 2 ≤ (toks A P).count u := by
    have h1 : (sorted A P).count u = (toks A P).count u := (List.mergeSort_perm _ _).count_eq u
    rw [← h1, e]; simp only [List.count_append, List.count_cons_self]; omega
  have none1 : ((A.filter fun a => markerPoint a ∈ P.trace).map Tok.mk).count Tok.src = 0 :=
    List.count_eq_zero.2 fun h => by obtain ⟨a, -, h⟩ := List.mem_map.1 h; cases h
  have none2 : ((A.filter fun a => markerPoint a ∈ P.trace).map Tok.mk).count Tok.tgt = 0 :=
    List.count_eq_zero.2 fun h => by obtain ⟨a, -, h⟩ := List.mem_map.1 h; cases h
  constructor
  · rintro rfl
    unfold toks at key
    rw [List.count_append, List.count_append, none1] at key
    simp at key
  · rintro rfl
    unfold toks at key
    rw [List.count_append, List.count_append, none2] at key
    simp at key

/-- Same markers. -/
def SameMarks (A : List DirectedPortion) (P Q : Curve) : Prop := ∀ a ∈ A, markerPoint a ∈ P.trace ↔ markerPoint a ∈ Q.trace

/-- Same order of the tokens. -/
def SameOrder (A : List DirectedPortion) (P Q : Curve) : Prop :=
  ∀ u ∈ toks A P, ∀ v ∈ toks A P, u.time P ≤ v.time P ↔ u.time Q ≤ v.time Q

theorem SameMarks.toks (h : SameMarks A P Q) : toks A P = toks A Q := by
  unfold P227.toks
  congr 3
  exact List.filter_congr fun a ha => by rw [decide_eq_decide]; exact h a ha

theorem SameMarks.symm (h : SameMarks A P Q) : SameMarks A Q P := fun a ha => (h a ha).symm

theorem SameOrder.symm (h : SameMarks A P Q) (ho : SameOrder A P Q) : SameOrder A Q P := fun u hu v hv =>
  (ho u (h.toks ▸ hu) v (h.toks ▸ hv)).symm

theorem Next.other {u v : Tok} (n : Next A P u v) (h : SameMarks A P Q) (ho : SameOrder A P Q) : Next A Q u v :=
  ⟨h.toks ▸ n.left, h.toks ▸ n.right, (ho u n.left v n.right).1 n.le, fun c hc => by
    have hc' : c ∈ toks A P := h.toks ▸ hc
    exact (n.none c hc').imp (ho c hc' u n.left).1 (ho v n.right c hc').1⟩

theorem part_const (P : Curve) (t : ℝ) : P.part t t = Curve.const (P.run t) := by
  unfold Curve.part Curve.const
  congr 1
  funext x
  simp

theorem direction_self (R : Set Sph) (f : SphereMap) (P : Curve) (t : ℝ) : firstDirectionIn R f P t t = none := by
  unfold firstDirectionIn
  rw [ite_eq_right]
  rintro ⟨u, hu, -⟩
  exact absurd hu.1 (not_lt.2 hu.2)

/-- An end which is not a source or target is the same marker. -/
theorem Tok.val_mk (a : Curve) : (Tok.mk a).val P = (Tok.mk a).val Q := rfl

/-- **The readout is determined by the records of consecutive tokens.** -/
theorem read_eq (hP : P.Simple) (hQ : Q.Simple) (K : Set Sph) (V : Window) {R S : Set Sph} {f g : SphereMap}
    (hm : SameMarks A P Q) (ho : SameOrder A P Q)
    (hr : ∀ u v, Next A P u v → u.time P < v.time P →
      record R f P u v = record S g Q u v ∨ (¬ Read K V (record R f P u v) ∧ ¬ Read K V (record S g Q u v))) :
    anchoredReadout K V R f A P = anchoredReadout K V S g A Q := by
  have hs : sorted A Q = sorted A P := by
    unfold sorted
    rw [← hm.toks]
    have := List.map_mergeSort (f := (id : Tok → Tok)) (l := toks A P) (r := fun u v => decide (u.time P ≤ v.time P))
      (s := fun u v => decide (u.time Q ≤ v.time Q)) (fun a ha b hb => by
        simp only [id, decide_eq_decide]; exact ho a ha b hb)
    simpa using this.symm
  rw [readout_sorted, readout_sorted, hs]
  refine filter_map_congr _ _ _ _ fun x hx => ?_
  have n := sorted_next hx
  simp only [decide_eq_false_iff_not]
  rcases n.le.lt_or_eq with h | h
  · exact hr _ _ n h
  · left
    have h' : x.1.time Q = x.2.time Q :=
      le_antisymm ((ho _ n.left _ n.right).1 h.le) ((ho _ n.right _ n.left).1 h.ge)
    have e : ∀ {C : Curve}, C.Simple → ∀ u ∈ toks A C, ∀ v ∈ toks A C, u.time C = v.time C → u.at C = v.at C := fun hC u hu v hv h => by
      rw [← (Tok.time_spec hC hu).2, h, (Tok.time_spec hC hv).2]
    have hx1 := n.left
    have hx2 := n.right
    have e1 := e hP _ hx1 _ hx2 h
    have e2 := e hQ _ (hm.toks ▸ hx1) _ (hm.toks ▸ hx2) h'
    have key : x.1.val P = x.1.val Q ∧ x.2.val P = x.2.val Q ∧ x.1.at P = x.1.at Q := by
      rcases x with ⟨u, v⟩
      rcases mem_toks.1 hx1 with rfl | rfl | ⟨a, ha, hap, rfl⟩ <;> rcases mem_toks.1 hx2 with rfl | rfl | ⟨b, hb, hbp, rfl⟩
      · exact absurd rfl (sorted_twice hx).1
      · exact absurd h (by simp only [time_src hP, time_tgt hP]; exact zero_ne_one)
      · have e3 : P.start = Q.start := e1.trans e2.symm
        exact ⟨by simp only [Tok.val, e3], rfl, e3⟩
      · exact absurd h (by simp only [time_src hP, time_tgt hP]; exact one_ne_zero)
      · exact absurd rfl (sorted_twice hx).2
      · have e3 : P.finish = Q.finish := e1.trans e2.symm
        exact ⟨by simp only [Tok.val, e3], rfl, e3⟩
      · have e3 : P.start = Q.start := e1.symm.trans e2
        exact ⟨rfl, by simp only [Tok.val, e3], rfl⟩
      · have e3 : P.finish = Q.finish := e1.symm.trans e2
        exact ⟨rfl, by simp only [Tok.val, e3], rfl⟩
      · exact ⟨rfl, rfl, rfl⟩
    have hx1' : x.1 ∈ toks A Q := hm.toks ▸ hx1
    unfold record
    rw [← h, ← h', part_const, part_const, direction_self, direction_self, (Tok.time_spec hP hx1).2, (Tok.time_spec hQ hx1').2,
      key.1, key.2.1, key.2.2]

end CriticalFK.P227
#print axioms CriticalFK.P227.read_eq
