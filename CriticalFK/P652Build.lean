import CriticalFK.P908Rim

/-! P652: the recursion. A world is a root disk, all numbers, and one uniform for each address. At every address stand the coordinates of
the rim and a question (disk, target); the sample there is the answer `f` to the question, drawn with the uniform of the address. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P652
open S48 P908

abbrev World := (LoopDisk × P660.Marks) × (List ℕ → unitInterval)

/-- The entry `j` of the list of the rim `c` is eligible. -/
def Elig (c : Coord) (m : P660.Marks) (j : ℕ) : Prop := m c.1 (j + 1) ∈ Ioo c.2.1 c.2.2.1

/-- The first eligible entry of the list of the rim `c`. -/
def aim (c : Coord) (m : P660.Marks) : ℝ :=
  m c.1 ((if h : ∃ j, Elig c m j then some (Nat.find h) else none).getD 0 + 1)

def ownC (c : Coord) (p : ℝ) : ℝ := (p - c.2.2.2.1) * c.2.2.2.2

variable {Ω : Type} [MeasurableSpace Ω] (T : TreeSpace Ω) (f : (LoopDisk × ℝ) → unitInterval → Ω) (w : Option (ℝ × ℝ))

/-- Rim, disk and target of the child `i` with address `b`. -/
def ahead (b : List ℕ) (i : ℕ) (m : P660.Marks) (c : Coord) (ω : Ω) : Coord × (LoopDisk × ℝ) :=
  let c' := childM b (rankM (T.path ω) i) c (T.path ω)
  let y := T.disk (T.shift (rankM (T.path ω) i) ω)
  (c', (if c'.1 = b then turn (m b 0) y else y, ownC c' (aim c' m)))

/-- Rim and question at the address `r.reverse`. -/
def quest : List ℕ → World → Coord × (LoopDisk × ℝ)
  | [], z => (toCoord (startRim w), (z.1.1, ownC (toCoord (startRim w)) (aim (toCoord (startRim w)) z.1.2)))
  | i :: r, z => ahead T (r.reverse ++ [i]) i z.1.2 (quest r z).1 (f (quest r z).2 (z.2 r.reverse))

/-- The question at an address only sees the uniforms at shorter addresses. -/
theorem quest_congr {q : LoopDisk × P660.Marks} {U V : List ℕ → unitInterval} : ∀ r : List ℕ,
    (∀ c : List ℕ, c.length < r.length → U c = V c) → quest T f w r (q, U) = quest T f w r (q, V)
  | [], _ => rfl
  | i :: r, h => by
    have h1 := quest_congr (q := q) r fun c hc => h c (hc.trans (by simp))
    have h2 : U r.reverse = V r.reverse := h _ (by simp)
    simp only [quest, h1, h2]

def worldLaw : Measure World := (unitLaw.prod P660.marksLaw).prod (Measure.infinitePi fun _ : List ℕ => volume)

/-- The fan which answers all questions. -/
def fan : FanSpace T World where
  law := worldLaw
  node z a := f (quest T f w a.reverse z).2 (z.2 a)
  marks z := z.1.2
  start := w

/-! Measurability. -/

theorem measurable_entry (k : ℕ) : Measurable fun p : Coord × P660.Marks => p.2 p.1.1 k :=
  P564.measurable_varying (f := fun (p : Coord × P660.Marks) b => p.2 b k)
    (fun b => (measurable_pi_apply k).comp ((measurable_pi_apply b).comp measurable_snd)) measurable_fst.fst

theorem measurable_aim : Measurable fun p : Coord × P660.Marks => aim p.1 p.2 := by
  have h1 : Measurable fun p : Coord × P660.Marks =>
      (if h : ∃ j, Elig p.1 p.2 j then some (Nat.find h) else none : Option ℕ) :=
    P564.firstNat_measurable (fun (p : Coord × P660.Marks) j => Elig p.1 p.2 j) fun j =>
      (measurableSet_lt measurable_fst.snd.fst (measurable_entry (j + 1))).inter
        (measurableSet_lt (measurable_entry (j + 1)) measurable_fst.snd.snd.fst)
  have h2 : Measurable fun p : Coord × P660.Marks =>
      (if h : ∃ j, Elig p.1 p.2 j then some (Nat.find h) else none : Option ℕ).getD 0 + 1 :=
    (measurable_of_countable fun o : Option ℕ => o.getD 0 + 1).comp h1
  exact P564.measurable_varying (f := fun (p : Coord × P660.Marks) k => p.2 p.1.1 k) measurable_entry h2

theorem measurable_own : Measurable fun p : Coord × ℝ => ownC p.1 p.2 := by unfold ownC; fun_prop

variable {T f}

theorem measurable_ahead (hT : IsDiskTree T) (b : List ℕ) (i : ℕ) :
    Measurable fun p : P660.Marks × Coord × Ω => ahead T b i p.1 p.2.1 p.2.2 := by
  have hp : Measurable fun p : P660.Marks × Coord × Ω => T.path p.2.2 := hT.2.2.1.comp measurable_snd.snd
  have hr : Measurable fun p : P660.Marks × Coord × Ω => rankM (T.path p.2.2) i := (measurable_rankM i).comp hp
  have hc : Measurable fun p : P660.Marks × Coord × Ω => childM b (rankM (T.path p.2.2) i) p.2.1 (T.path p.2.2) :=
    P564.measurable_varying (f := fun (p : P660.Marks × Coord × Ω) n => childM b n p.2.1 (T.path p.2.2))
      (fun n => (measurable_childM b n).comp (measurable_snd.fst.prodMk hp)) hr
  have hy : Measurable fun p : P660.Marks × Coord × Ω => T.disk (T.shift (rankM (T.path p.2.2) i) p.2.2) :=
    P564.measurable_varying (f := fun (p : P660.Marks × Coord × Ω) n => T.disk (T.shift n p.2.2))
      (fun n => hT.2.1.comp ((hT.2.2.2.1 n).comp measurable_snd.snd)) hr
  have hm : Measurable fun p : P660.Marks × Coord × Ω => p.1 b 0 :=
    (measurable_pi_apply 0).comp ((measurable_pi_apply b).comp measurable_fst)
  unfold ahead
  exact hc.prodMk ((Measurable.ite (hc.fst (measurableSet_singleton b)) (P660.measurable_turn2.comp (hm.prodMk hy)) hy).prodMk
    (measurable_own.comp (hc.prodMk (measurable_aim.comp (hc.prodMk measurable_fst)))))

theorem measurable_quest (hT : IsDiskTree T) (hf : Measurable (Function.uncurry f)) : ∀ r, Measurable (quest T f w r)
  | [] => measurable_const.prodMk (measurable_fst.fst.prodMk
      (measurable_own.comp (measurable_const.prodMk (measurable_aim.comp (measurable_const.prodMk measurable_fst.snd)))))
  | i :: r => by
    have ih := measurable_quest hT hf r
    have hn : Measurable fun z : World => f (quest T f w r z).2 (z.2 r.reverse) :=
      hf.comp (ih.snd.prodMk ((measurable_pi_apply r.reverse).comp measurable_snd))
    exact (measurable_ahead hT (r.reverse ++ [i]) i).comp (measurable_fst.snd.prodMk (ih.fst.prodMk hn))

theorem measurable_node (hT : IsDiskTree T) (hf : Measurable (Function.uncurry f)) (a : List ℕ) :
    Measurable fun z => (fan T f w).node z a :=
  hf.comp ((measurable_quest w hT hf a.reverse).snd.prodMk ((measurable_pi_apply a).comp measurable_snd))

/-! The rims of the fan. -/

/-- No jump at all, or a typical path. -/
def Usable (v : S07.CornerPath) : Prop :=
  (∀ n, S07.jumpEnumeration v n = none) ∨ ((∀ a t, 0 ≤ S07.sidePath v a t) ∧ v ∈ P660.RankSet)

theorem usable_rank {v : S07.CornerPath} (h : Usable v) (i : ℕ) : bySize v i = rankM v i := by
  rcases h with h | h
  · have h1 : ¬ ∃ n, IsRank v i n := fun ⟨n, hn⟩ => by have := hn.1; rw [h n] at this; simp at this
    unfold rankM
    rw [dite_eq_right h1]
    exact dite_eq_right h1
  · exact bySize_eq h.2 i

theorem usable_child {v : S07.CornerPath} (h : Usable v) (R : Rim) (i : ℕ) (b : List ℕ) :
    toCoord (R.child v i b) = childM b (rankM v i) (toCoord R) v := by
  rcases h with h | h
  · unfold Rim.child childM; rw [h, h]; rfl
  · exact child_eq h.1 h.2 R i b

theorem fan_rim (hu : ∀ q s, Usable (T.path (f q s))) (z : World) (a : List ℕ) :
    toCoord ((fan T f w).rim z a) = (quest T f w a.reverse z).1 := by
  induction a using List.reverseRecOn with
  | nil => rfl
  | append_singleton a i ih =>
    have hp : Usable ((fan T f w).path z a) := hu _ _
    rw [P660.rim_snoc, usable_child hp, ih]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, quest, ahead,
      List.reverse_reverse]
    rfl

/-- The disk of a child is the piece of the parent, always. -/
theorem fan_gives (hu : ∀ q s, Usable (T.path (f q s))) (ha : ∀ q s, ask T (f q s) = q) (z : World) (a : List ℕ) (i : ℕ) :
    T.disk ((fan T f w).node z (a ++ [i])) = (fan T f w).given z a i := by
  have h1 : T.disk ((fan T f w).node z (a ++ [i])) = (quest T f w (a ++ [i]).reverse z).2.1 := congrArg Prod.fst (ha _ _)
  have h2 := fan_rim w hu z (a ++ [i])
  have h3 : (fan T f w).Fresh z (a ++ [i]) ↔ (quest T f w (a ++ [i]).reverse z).1.1 = a ++ [i] := by
    rw [← h2]; simp [FanSpace.Fresh, toCoord]
  have h4 : bySize ((fan T f w).path z a) i = rankM ((fan T f w).path z a) i := usable_rank (hu _ _) i
  rw [h1]
  unfold FanSpace.given
  rw [h4]
  simp only [h3]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, quest, ahead,
    List.reverse_reverse]
  rfl

/-- The target at every address is the first eligible entry, if every window meets every list. -/
theorem fan_aims (hu : ∀ q s, Usable (T.path (f q s))) (ha : ∀ q s, ask T (f q s) = q) (z : World) (a : List ℕ)
    (hz : ∃ j, z.1.2 ((fan T f w).rim z a).birth (j + 1) ∈ Ioo ((fan T f w).rim z a).lo ((fan T f w).rim z a).hi) :
    ∃ u, ((fan T f w).rim z a).First (fun j => (fan T f w).marks z ((fan T f w).rim z a).birth (j + 1)) u ∧
      S07.sidePath ((fan T f w).path z a) .left 0 = ((fan T f w).rim z a).own u := by
  have h1 : S07.sidePath ((fan T f w).path z a) .left 0 = (quest T f w a.reverse z).2.2 := congrArg Prod.snd (ha _ _)
  have h2 : (quest T f w a.reverse z).2.2 = ownC (quest T f w a.reverse z).1 (aim (quest T f w a.reverse z).1 z.1.2) := by
    cases a.reverse <;> rfl
  have h3 := fan_rim w hu z a
  refine ⟨aim (toCoord ((fan T f w).rim z a)) z.1.2, ?_, by rw [h1, h2, h3]; rw [← h3]; rfl⟩
  have h4 := P660.first_spec (R := (fan T f w).rim z a) (m := fun j => z.1.2 ((fan T f w).rim z a).birth (j + 1)) hz
  have h5 : aim (toCoord ((fan T f w).rim z a)) z.1.2 = z.1.2 ((fan T f w).rim z a).birth
      (P660.firstIndex ((fan T f w).rim z a) (fun j => z.1.2 ((fan T f w).rim z a).birth (j + 1)) + 1) := by
    unfold aim P660.firstIndex
    rw [dite_eq_left hz]
    have hz' : ∃ j, Elig (toCoord ((fan T f w).rim z a)) z.1.2 j := hz
    rw [dite_eq_left hz']
    have e : Nat.find hz' = Nat.find hz := le_antisymm (Nat.find_min' hz' (Nat.find_spec hz)) (Nat.find_min' hz (Nat.find_spec hz'))
    rw [Option.getD_some, e]
    rfl
  rw [h5]; exact h4

end CriticalFK.P652
#print axioms CriticalFK.P652.fan_aims
#print axioms CriticalFK.P652.fan_gives
