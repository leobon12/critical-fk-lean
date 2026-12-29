import CriticalFK.P2158Pieces

/-! P2158 (`P2119.Gap5`), the entries in their order. The order of a sweep, and of the disks of a block, reads perimeters only. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2158
open I01 S08 S03 P2119
open P1302 (callers)

/-! Lists whose members correspond. -/
section lists
variable {α β : Type*} {R : α → β → Prop}

theorem pairs {l : List α} {l' : List β} (h : List.Forall₂ R l l') : ∃ zs : List {p : α × β // R p.1 p.2}, zs.map (·.1.1) = l ∧ zs.map (·.1.2) = l' := by
  induction h with
  | nil => exact ⟨[], rfl, rfl⟩
  | @cons a b l l' h _ ih =>
    obtain ⟨zs, h1, h2⟩ := ih
    exact ⟨⟨(a, b), h⟩ :: zs, by simp [h1], by simp [h2]⟩

/-- Sorting by a size which corresponding members share. -/
theorem sort_pairs {f : α → ℕ} {g : β → ℕ} (hfg : ∀ a b, R a b → g b = f a) {l : List α} {l' : List β} (h : List.Forall₂ R l l') :
    List.Forall₂ R (l.mergeSort fun a b => f a ≥ f b) (l'.mergeSort fun a b => g a ≥ g b) := by
  obtain ⟨zs, rfl, rfl⟩ := pairs h
  rw [← List.map_mergeSort (r := fun p q : {p : α × β // R p.1 p.2} => decide (f p.1.1 ≥ f q.1.1)) (fun _ _ _ _ => rfl),
    ← List.map_mergeSort (r := fun p q : {p : α × β // R p.1 p.2} => decide (f p.1.1 ≥ f q.1.1))
      (fun p _ q _ => by rw [hfg _ _ p.2, hfg _ _ q.2])]
  generalize zs.mergeSort _ = ws
  induction ws with
  | nil => exact .nil
  | cons w ws ih => exact .cons w.2 ih

theorem filter_pairs {f : ℕ → Option α} {g : ℕ → Option β} (h : ∀ k, (f k = none ∧ g k = none) ∨ ∃ a b, f k = some a ∧ g k = some b ∧ R a b) (l : List ℕ) :
    List.Forall₂ R (l.filterMap f) (l.filterMap g) := by
  induction l with
  | nil => exact .nil
  | cons k l ih =>
    rcases h k with ⟨h1, h2⟩ | ⟨a, b, h1, h2, h3⟩
    · rw [List.filterMap_cons_none h1, List.filterMap_cons_none h2]; exact ih
    · rw [List.filterMap_cons_some h1, List.filterMap_cons_some h2]; exact .cons h3 ih

theorem get_pairs {l : List α} {l' : List β} (h : List.Forall₂ R l l') (k : ℕ) :
    (l[k]? = none ∧ l'[k]? = none) ∨ ∃ a b, l[k]? = some a ∧ l'[k]? = some b ∧ R a b := by
  induction h generalizing k with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons h _ ih =>
    cases k with
    | zero => exact .inr ⟨_, _, rfl, rfl, h⟩
    | succ k => simpa using ih k
end lists

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {N : ℕ} {x y : PalmSample} {φ : Equiv.Perm ℕ}

/-- The sweep number s. -/
theorem sweep_get (x : PalmSample) (s : ℕ) : pieceWithSweep (finiteMosaicPieces x P c.key.requests m) s =
    (((mosaicRequests c.key.requests).zipIdx.filter fun q => q.1.isSweep)[s]?).map fun q => pcs c P m x q.2 q.1 := by
  unfold pieceWithSweep finiteMosaicPieces
  rw [List.filter_map, List.getElem?_map]
  congr 2
  refine List.filter_congr fun q _ => ?_
  simp only [Function.comp_apply]
  rw [P873.read_request]

theorem sweep_cases (s : ℕ) : (∀ x, pieceWithSweep (finiteMosaicPieces x P c.key.requests m) s = none) ∨
    ∃ i a t u, (mosaicRequests c.key.requests)[i]? = some (.sweep a t u) ∧
      ∀ x, pieceWithSweep (finiteMosaicPieces x P c.key.requests m) s = some (pcs c P m x i (.sweep a t u)) := by
  cases h : ((mosaicRequests c.key.requests).zipIdx.filter fun q => q.1.isSweep)[s]? with
  | none => exact .inl fun x => by rw [sweep_get, h]; rfl
  | some q =>
    obtain ⟨r, i⟩ := q
    obtain ⟨h1, h2⟩ := List.mem_filter.1 (List.mem_of_getElem? h)
    have h1 := List.mk_mem_zipIdx_iff_getElem?.1 h1
    dsimp only at h2
    cases r <;> simp only [MosaicRequest.isSweep, Bool.false_eq_true] at h2
    exact .inr ⟨i, _, _, _, h1, fun x => by rw [sweep_get, h]; rfl⟩

/-- Perimeter and place of a disk of a block. -/
def tag (d : BlockDisk) : ℕ × (Bool × ℕ × ℕ) := (d.1.1, d.2)

/-- Perimeters of the disks which the sweep number s cuts off. -/
def cutSizes (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (s : ℕ) : List ℕ :=
  (actualSweep x P c.key.requests m s).map (·.2.2.1)

/-- **The places of the disks of a block, in their order, are read from perimeters.** -/
theorem disks_eq (b : Fin c.blocks) (x : PalmSample) : (blockDisks (actualBlockAtom c b x P m)).map (·.2) =
    (List.ofFn fun i : Fin (compiledLayout c b).terminals.length => (false, i.val, 0)) ++
      ((((List.finRange (compiledLayout c b).sweeps.length).flatMap fun i =>
        (cutSizes c P m x (compiledLayout c b).sweeps[i]).zipIdx.map fun q => ((q.1, (true, i.val, q.2)) : ℕ × (Bool × ℕ × ℕ))).mergeSort
          fun u v => u.1 ≥ v.1).map (·.2)) := by
  unfold blockDisks
  rw [List.map_append, List.map_ofFn]
  congr 1
  have h1 : ∀ l : List BlockDisk, l.map (·.2) = (l.map tag).map (·.2) := fun l => by rw [List.map_map]; rfl
  rw [h1, List.map_mergeSort (f := tag) (r := fun u v : BlockDisk => decide (u.1.1 ≥ v.1.1)) (s := fun u v : ℕ × (Bool × ℕ × ℕ) => decide (u.1 ≥ v.1)) (fun _ _ _ _ => rfl), List.map_flatMap]
  congr 3
  funext i
  refine List.ext_getElem ?_ fun k h2 h3 => ?_
  · simp only [List.length_map, List.length_ofFn, List.length_zipIdx, cutSizes]; rfl
  · simp only [List.getElem_map, List.getElem_ofFn, List.getElem_zipIdx, cutSizes, Nat.zero_add]; rfl

variable (T : Two c P m N x y φ)
include T

theorem Two.cut_sizes (s : ℕ) : cutSizes c P m y s = cutSizes c P m x s := by
  unfold cutSizes actualSweep
  rcases sweep_cases (c := c) (P := P) (m := m) s with h | ⟨i, a, t, u, hi, h⟩
  · rw [h, h]; rfl
  · rw [h, h, Option.map_some, Option.map_some, Option.getD_some, Option.getD_some, List.map_map, List.map_map]
    exact T.sizes hi

theorem Two.disks (b : Fin c.blocks) :
    (blockDisks (actualBlockAtom c b y P m)).map (·.2) = (blockDisks (actualBlockAtom c b x P m)).map (·.2) := by
  rw [disks_eq, disks_eq]
  simp only [T.cut_sizes]

theorem Two.disk_count (b : Fin c.blocks) : (blockDisks (actualBlockAtom c b y P m)).length = (blockDisks (actualBlockAtom c b x P m)).length := by
  have := congrArg List.length (T.disks b)
  rwa [List.length_map, List.length_map] at this

theorem Two.disk_at (b : Fin c.blocks) (i : ℕ) : (blockDiskAt (actualBlockAtom c b y P m) i).2 = (blockDiskAt (actualBlockAtom c b x P m) i).2 := by
  have h : (((blockDisks (actualBlockAtom c b y P m)).map (·.2))[i]?).getD (false, 0, 0) =
    (((blockDisks (actualBlockAtom c b x P m)).map (·.2))[i]?).getD (false, 0, 0) := by rw [T.disks b]
  rw [List.getElem?_map, List.getElem?_map] at h
  have key : ∀ o : Option BlockDisk, (o.getD (⟨0, S03.pointDisk⟩, (false, 0, 0))).2 = (o.map (·.2)).getD (false, 0, 0) := fun o => by cases o <;> rfl
  unfold blockDiskAt
  rw [key, key]; exact h

/-- A terminal of a block. -/
theorem Two.block_term (b : Fin c.blocks) (k : ℕ) : (∀ x, ((compiledLayout c b).terminals[k]?).bind (fun t => (finiteMosaicPieces x P c.key.requests m)[t]?) = none) ∨
    ∃ i a t, (mosaicRequests c.key.requests)[i]? = some (.terminal a t) ∧
      ∀ x, ((compiledLayout c b).terminals[k]?).bind (fun t => (finiteMosaicPieces x P c.key.requests m)[t]?) = some (pcs c P m x i (.terminal a t)) := by
  cases h : (compiledLayout c b).terminals[k]? with
  | none => exact .inl fun x => rfl
  | some i =>
    obtain ⟨a, t, hi⟩ := P1598.kept_terminal T.gx.1 ⟨b, List.mem_of_getElem? h⟩
    exact .inr ⟨i, a, t, hi, fun x => by
      rw [Option.bind_some, piece_get]
      exact congrArg _ hi⟩

/-- **The entries of a block.** -/
theorem Two.block (b : Fin c.blocks) (i : ℕ) : Same N φ (blockEntry c b x P m i) (blockEntry c b y P m i) := by
  unfold blockEntry
  rw [T.disk_count b]
  dsimp only
  rw [T.disk_at b i]
  split_ifs with h1 h2
  · exact .inl ⟨rfl, rfl⟩
  · cases hs : (compiledLayout c b).sweeps[(blockDiskAt (actualBlockAtom c b x P m) i).2.2.1]? with
    | none => exact .inl ⟨rfl, rfl⟩
    | some s =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      rcases sweep_cases (c := c) (P := P) (m := m) s with h | ⟨j, a, t, u, hj, h⟩
      · rw [h, h]; exact .inl ⟨rfl, rfl⟩
      · rw [h, h]; exact T.sweep hj _
  · simp only [Option.bind_eq_bind, ← Option.bind_assoc]
    rcases T.block_term b (blockDiskAt (actualBlockAtom c b x P m) i).2.2.1 with h | ⟨j, a, t, hj, h⟩
    · rw [h, h]; exact .inl ⟨rfl, rfl⟩
    · rw [h, h]; exact T.term hj

/-- The signs of the entries of a block. -/
theorem Two.block_sign (b : Fin c.blocks) (i : ℕ) : cutSign c y P m (some b) i = cutSign c x P m (some b) i := by
  unfold cutSign
  dsimp only
  rw [T.disk_count b, T.disk_at b i]
  split_ifs with h1 h2
  · rfl
  · rfl
  · simp only [Option.bind_eq_bind, ← Option.bind_assoc]
    rcases T.block_term b (blockDiskAt (actualBlockAtom c b x P m) i).2.2.1 with h | ⟨j, a, t, hj, h⟩
    · rw [h, h]; rfl
    · rw [h, h]; exact T.term_sign hj

end CriticalFK.P2158
