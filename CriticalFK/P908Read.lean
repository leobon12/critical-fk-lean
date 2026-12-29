import CriticalFK.P908Rim

/-! P908: disk and target of a node of a fan as measurable functions of the nodes above it, of the root disk and of the numbers, for any start window. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P908
open S48 S07 P660

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- A path on which ranks, windows and lowest heights are read rightly. -/
def Plain (v : CornerPath) : Prop := (∀ a t, 0 ≤ sidePath v a t) ∧ v ∈ RankSet

/-- The rim at the address `a` below `b`, in coordinates. -/
def rimM (p : List ℕ → CornerPath) : List ℕ → Coord → List ℕ → Coord
  | _, c, [] => c
  | b, c, i :: a => rimM p (b ++ [i]) (childM (b ++ [i]) (rankM (p b) i) c (p b)) a

theorem measurable_rimM : ∀ a b, Measurable fun q : Coord × (List ℕ → CornerPath) => rimM q.2 b q.1 a
  | [], _ => measurable_fst
  | i :: a, b => by
    have hp : Measurable fun q : Coord × (List ℕ → CornerPath) => q.2 b := (measurable_pi_apply b).comp measurable_snd
    have hm : Measurable fun q : Coord × (List ℕ → CornerPath) => childM (b ++ [i]) (rankM (q.2 b) i) q.1 (q.2 b) :=
      P564.measurable_varying (f := fun (q : Coord × (List ℕ → CornerPath)) n => childM (b ++ [i]) n q.1 (q.2 b))
        (fun n => (measurable_childM _ n).comp (measurable_fst.prodMk hp)) ((measurable_rankM i).comp hp)
    exact (measurable_rimM a (b ++ [i])).comp (hm.prodMk measurable_snd)

theorem rimM_eq {p : List ℕ → CornerPath} (hp : ∀ a, Plain (p a)) : ∀ (a b : List ℕ) (R : Rim),
    rimM p b (toCoord R) a = toCoord (rimFrom p b R a)
  | [], _, _ => rfl
  | i :: a, b, R => by
    unfold rimM rimFrom
    rw [← child_eq (hp b).1 (hp b).2]
    exact rimM_eq hp a _ _

theorem rimM_congr {p p' : List ℕ → CornerPath} : ∀ (a b : List ℕ) (c0 : Coord),
    (∀ c, c <+: a → c ≠ a → p (b ++ c) = p' (b ++ c)) → rimM p b c0 a = rimM p' b c0 a
  | [], _, _, _ => rfl
  | i :: a, b, c0, h => by
    have h0 : p b = p' b := by simpa using h [] (List.nil_prefix) (by simp)
    unfold rimM
    rw [h0]
    refine rimM_congr a _ _ fun c hc hc' => ?_
    have := h (i :: c) (by simpa using hc) (by simpa using hc')
    simpa using this

/-- The entry `j` of the list is eligible. -/
def Elig (c : Coord) (m : Marks) (j : ℕ) : Prop := m c.1 (j + 1) ∈ Ioo c.2.1 c.2.2.1

/-- The number of the first eligible entry. -/
def idxM (c : Coord) (m : Marks) : ℕ := (if h : ∃ j, Elig c m j then some (Nat.find h) else none).getD 0

theorem idxM_eq (R : Rim) (m : Marks) : idxM (toCoord R) m = firstIndex R fun k => m R.birth (k + 1) := by
  unfold idxM firstIndex
  by_cases h : ∃ j, m R.birth (j + 1) ∈ Ioo R.lo R.hi
  · have h' : ∃ j, Elig (toCoord R) m j := h
    rw [dite_eq_left h, dite_eq_left h']
    exact Nat.find_congr' (fun {_} => Iff.rfl)
  · have h' : ¬ ∃ j, Elig (toCoord R) m j := h
    rw [dite_eq_right h, dite_eq_right h']; rfl

theorem measurable_entry : Measurable fun q : (Marks × List ℕ) × ℕ => q.1.1 q.1.2 q.2 :=
  measurable_from_prod_countable_left fun k => measurable_from_prod_countable_left fun b =>
    (measurable_pi_apply k).comp (measurable_pi_apply b)

theorem measurable_idxM : Measurable fun q : Coord × Marks => idxM q.1 q.2 := by
  refine (measurable_of_countable fun o : Option ℕ => o.getD 0).comp
    (P564.firstNat_measurable (fun (q : Coord × Marks) j => Elig q.1 q.2 j) fun j => ?_)
  have h1 : Measurable fun q : Coord × Marks => q.2 q.1.1 (j + 1) :=
    measurable_entry.comp ((measurable_snd.prodMk measurable_fst.fst).prodMk measurable_const)
  exact (measurableSet_lt (by fun_prop) h1).inter (measurableSet_lt h1 (by fun_prop))

/-- Nodes at all addresses, root disk, numbers. -/
abbrev Data (Ω : Type) := (List ℕ → Ω) × LoopDisk × Marks

def rimAt (T : TreeSpace Ω) (c0 : Coord) (a : List ℕ) (x : Data Ω) : Coord := rimM (fun b => T.path (x.1 b)) [] c0 a

def diskAt (T : TreeSpace Ω) (c0 : Coord) (a : List ℕ) (x : Data Ω) : LoopDisk :=
  if a = [] then x.2.1 else
    if (rimAt T c0 a x).1 = a then
      turn (x.2.2 a 0) (T.disk (T.shift (rankM (T.path (x.1 a.dropLast)) (a.getLast?.getD 0)) (x.1 a.dropLast)))
    else T.disk (T.shift (rankM (T.path (x.1 a.dropLast)) (a.getLast?.getD 0)) (x.1 a.dropLast))

/-- Disk and target at the address `a` for the start rim `c0`. -/
def askAt (T : TreeSpace Ω) (c0 : Coord) (a : List ℕ) (x : Data Ω) : LoopDisk × ℝ :=
  (diskAt T c0 a x, (x.2.2 (rimAt T c0 a x).1 (idxM (rimAt T c0 a x) x.2.2 + 1) - (rimAt T c0 a x).2.2.2.1) * (rimAt T c0 a x).2.2.2.2)

theorem measurable_rimAt (hT : IsDiskTree T) (c0 : Coord) (a : List ℕ) : Measurable (rimAt T c0 a) :=
  (measurable_rimM a []).comp (measurable_const.prodMk
    (Measurable.of_eval fun b => hT.2.2.1.comp ((measurable_pi_apply b).comp measurable_fst)))

theorem measurable_diskAt (hT : IsDiskTree T) (c0 : Coord) (a : List ℕ) : Measurable (diskAt T c0 a) := by
  have hn : Measurable fun x : Data Ω => x.1 a.dropLast := (measurable_pi_apply _).comp measurable_fst
  have h1 : Measurable fun x : Data Ω => T.disk (T.shift (rankM (T.path (x.1 a.dropLast)) (a.getLast?.getD 0)) (x.1 a.dropLast)) :=
    P564.measurable_varying (f := fun (x : Data Ω) n => T.disk (T.shift n (x.1 a.dropLast)))
      (fun n => hT.2.1.comp ((hT.2.2.2.1 n).comp hn)) ((measurable_rankM _).comp (hT.2.2.1.comp hn))
  have h2 : Measurable fun x : Data Ω => x.2.2 a 0 := (measurable_pi_apply 0).comp ((measurable_pi_apply a).comp measurable_snd.snd)
  unfold diskAt
  by_cases ha : a = []
  · simp only [ha, ite_true]; exact measurable_snd.fst
  · simp only [ha, ite_false]
    exact Measurable.ite ((measurable_rimAt hT c0 a).fst (measurableSet_singleton a)) (measurable_turn2.comp (h2.prodMk h1)) h1

theorem measurable_askAt (hT : IsDiskTree T) (c0 : Coord) (a : List ℕ) : Measurable (askAt T c0 a) := by
  have h1 := measurable_rimAt hT c0 a
  have h2 : Measurable fun x : Data Ω => x.2.2 := measurable_snd.snd
  have h3 : Measurable fun x : Data Ω => x.2.2 (rimAt T c0 a x).1 (idxM (rimAt T c0 a x) x.2.2 + 1) :=
    measurable_entry.comp ((h2.prodMk h1.fst).prodMk ((measurable_of_countable Nat.succ).comp (measurable_idxM.comp (h1.prodMk h2))))
  exact (measurable_diskAt hT c0 a).prodMk ((h3.sub h1.snd.snd.snd.fst).mul h1.snd.snd.snd.snd)

/-- The part of the readout which is used at `a`. -/
theorem askAt_congr (T : TreeSpace Ω) (c0 : Coord) {a : List ℕ} {x x' : Data Ω} (h : ∀ c, c <+: a → c ≠ a → x.1 c = x'.1 c) (h2 : x.2 = x'.2) :
    askAt T c0 a x = askAt T c0 a x' := by
  have h1 : rimAt T c0 a x = rimAt T c0 a x' := rimM_congr a [] c0 fun c hc hc' => by simp [h c hc hc']
  have h3 : diskAt T c0 a x = diskAt T c0 a x' := by
    unfold diskAt
    rw [h1, h2]
    by_cases ha : a = []
    · simp [ha]
    · rw [h _ (List.dropLast_prefix a) fun h => by
        have h5 := congrArg List.length h
        rw [List.length_dropLast] at h5
        have := List.length_pos_iff.2 ha
        omega]
  unfold askAt
  rw [h3, h1, h2]

/-- Two start rims with the same address, coordinates and first entry at `a` ask the same. -/
theorem askAt_start (T : TreeSpace Ω) {c0 c1 : Coord} {a : List ℕ} {x : Data Ω} (h1 : (rimAt T c0 a x).1 = (rimAt T c1 a x).1)
    (h2 : (rimAt T c0 a x).2.2.2 = (rimAt T c1 a x).2.2.2) (h3 : idxM (rimAt T c0 a x) x.2.2 = idxM (rimAt T c1 a x) x.2.2) :
    askAt T c0 a x = askAt T c1 a x := by
  unfold askAt diskAt
  rw [h1, h2, h3]

/-- On a sample of a fan the function `askAt` gives disk and target of the node. -/
theorem askAt_fan {Φ : FanSpace T Z} {z : Z} (hp : ∀ a, Plain (Φ.path z a)) (ha : Aims Φ z) (hg : Gives Φ z) {a : List ℕ} {x : Data Ω}
    (h : ∀ c, c <+: a → c ≠ a → x.1 c = Φ.node z c) (h2 : x.2 = (T.disk (Φ.node z []), Φ.marks z)) :
    askAt T (toCoord (startRim Φ.start)) a x = ask T (Φ.node z a) := by
  rw [askAt_congr T _ (x' := (Φ.node z, T.disk (Φ.node z []), Φ.marks z)) h h2]
  have hr : rimAt T (toCoord (startRim Φ.start)) a (Φ.node z, T.disk (Φ.node z []), Φ.marks z) = toCoord (Φ.rim z a) :=
    rimM_eq hp a [] _
  refine Prod.ext ?_ ?_
  · change diskAt _ _ _ _ = T.disk _
    unfold diskAt
    rw [hr]
    rcases List.eq_nil_or_concat a with rfl | ⟨b, i, rfl⟩
    · simp
    · rw [ite_eq_right (by simp)]
      simp only [List.concat_eq_append, List.dropLast_concat, List.getLast?_concat, Option.getD_some]
      rw [hg b i]
      unfold FanSpace.given
      have hf : Φ.Fresh z (b ++ [i]) ↔ (toCoord (Φ.rim z (b ++ [i]))).1 = b ++ [i] := by
        simp [FanSpace.Fresh, toCoord]
      have hb : rankM (T.path (Φ.node z b)) i = bySize (Φ.path z b) i := (bySize_eq (hp b).2 i).symm
      rw [hb]
      by_cases hc : Φ.Fresh z (b ++ [i])
      · rw [ite_eq_left hc, ite_eq_left (hf.1 hc)]
      · rw [ite_eq_right hc, ite_eq_right fun h => hc (hf.2 h)]
  · change (_ - _) * _ = sidePath (Φ.path z a) .left 0
    obtain ⟨u, h1, h3⟩ := ha a
    have h4 := first_spec (R := Φ.rim z a) (m := fun j => Φ.marks z (Φ.rim z a).birth (j + 1))
      (by obtain ⟨i, h5, h6, -⟩ := h1; rw [← h5] at h6; exact ⟨i, h6⟩)
    rw [h3, first_unique h1 h4, hr, idxM_eq]
    rfl

end CriticalFK.P908
#print axioms CriticalFK.P908.askAt_fan
