import CriticalFK.P112Cut
import CriticalFK.P03JordanParam
import CriticalFK.P372Ring
import IGBlueprint.Lib.N28_1FinTopo

/-! P1439: finite plane graphs. A finite set of edges on which `z` has no continuous
logarithm contains a simple cycle on which it has none. -/
noncomputable section
open Set Topology unitInterval
open QuantumZipper.CA.Topo (HasLogOn)
open scoped Classical
namespace CriticalFK.P1439

/-- Edges drawn in the plane, each from both ends; they meet only at end points. -/
structure Net (D ι : Type) where
  e : D → C(I, ℂ)
  f : D → D
  k : D → ι
  flip0 : ∀ a, e (f a) 0 = e a 1
  flip1 : ∀ a, e (f a) 1 = e a 0
  kf : ∀ a, k (f a) = k a
  rf : ∀ a, range (e (f a)) = range (e a)
  k_eq : ∀ a b, k a = k b → b = a ∨ b = f a
  inj : ∀ a s t, e a s = e a t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)
  meet : ∀ a b, k a ≠ k b → ∀ s t, e a s = e b t → (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)

variable {D ι : Type} (N : Net D ι)

/-- The drawing of a set of edges. -/
def Net.tr (E : Set D) : Set ℂ := ⋃ a ∈ E, range (N.e a)

theorem Net.mem_tr {E : Set D} {z : ℂ} : z ∈ N.tr E ↔ ∃ a ∈ E, ∃ t, N.e a t = z := by
  simp [Net.tr]

theorem Net.closed [Finite D] (E : Set D) : IsClosed (N.tr E) :=
  (toFinite E).isClosed_biUnion fun a _ => (isCompact_range (N.e a).continuous).isClosed

theorem Net.compact [Finite D] (E : Set D) : IsCompact (N.tr E) :=
  (toFinite E).isCompact_biUnion fun a _ => isCompact_range (N.e a).continuous

/-- Simple paths of edges. -/
inductive Net.Arc : ℂ → ℂ → List D → Prop
  | nil (u : ℂ) : Net.Arc u u []
  | cons (a : D) (v : ℂ) (l : List D) : Net.Arc (N.e a 1) v l →
      (∀ b ∈ l, N.e a 0 ≠ N.e b 0) → N.e a 0 ≠ v → Net.Arc (N.e a 0) v (a :: l)

variable {N}

def Net.Vis (N : Net D ι) (l : List D) (v x : ℂ) : Prop := x = v ∨ ∃ b ∈ l, x = N.e b 0

theorem Net.Arc.start {u v : ℂ} {l : List D} (h : N.Arc u v l) : N.Vis l v u := by
  cases h with
  | nil => exact .inl rfl
  | cons a v l h h1 h2 => exact .inr ⟨a, by simp, rfl⟩

theorem Net.Arc.head {u v : ℂ} {l : List D} (h : N.Arc u v l) :
    (l = [] ∧ u = v) ∨ ∃ b l', l = b :: l' ∧ u = N.e b 0 := by
  cases h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons a v l h h1 h2 => exact .inr ⟨a, l, rfl, rfl⟩

theorem Net.Vis.cons {l : List D} {v x : ℂ} (a : D) (h : N.Vis l v x) : N.Vis (a :: l) v x := by
  rcases h with h | ⟨b, hb, h⟩
  · exact .inl h
  · exact .inr ⟨b, List.mem_cons_of_mem _ hb, h⟩

theorem Net.Arc.ends {u v : ℂ} {l : List D} (h : N.Arc u v l) :
    ∀ b ∈ l, N.Vis l v (N.e b 0) ∧ N.Vis l v (N.e b 1) := by
  induction h with
  | nil => simp
  | cons a v l h h1 h2 ih =>
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨.inr ⟨b, by simp, rfl⟩, h.start.cons b⟩
    · exact ⟨(ih b hb).1.cons a, (ih b hb).2.cons a⟩

theorem Net.Arc.last {u v : ℂ} {l : List D} (h : N.Arc u v l) : ∀ b ∈ l, N.e b 0 ≠ v := by
  induction h with
  | nil => simp
  | cons a v l h h1 h2 ih =>
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h2
    · exact ih b hb

theorem Net.Arc.nodup {u v : ℂ} {l : List D} (h : N.Arc u v l) :
    (l.map fun b => N.e b 0).Nodup := by
  induction h with
  | nil => simp
  | cons a v l h h1 h2 ih =>
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih⟩
    intro hm
    obtain ⟨b, hb, h⟩ := List.mem_map.1 hm
    exact h1 b hb h.symm

theorem Net.Arc.fresh {a : D} {v : ℂ} {l : List D} (h : N.Arc (N.e a 1) v l)
    (h1 : ∀ b ∈ l, N.e a 0 ≠ N.e b 0) (h2 : N.e a 0 ≠ v) : ∀ b ∈ l, N.k b ≠ N.k a := by
  intro b hb hk
  have hv : N.Vis l v (N.e a 0) := by
    rcases N.k_eq b a hk with rfl | rfl
    · exact (h.ends a hb).1
    · rw [N.flip0]; exact (h.ends b hb).2
  rcases hv with hv | ⟨c, hc, hv⟩
  · exact h2 hv
  · exact h1 c hc hv

theorem Net.Arc.names {u v : ℂ} {l : List D} (h : N.Arc u v l) : (l.map N.k).Nodup := by
  induction h with
  | nil => simp
  | cons a v l h h1 h2 ih =>
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih⟩
    intro hm
    obtain ⟨b, hb, h'⟩ := List.mem_map.1 hm
    exact h.fresh h1 h2 b hb h'

/-- Consecutive edges. -/
theorem Net.Arc.next {u v : ℂ} {l : List D} (h : N.Arc u v l) (d : D) :
    ∀ i < l.length, N.e (l.getD i d) 1 =
      if i + 1 < l.length then N.e (l.getD (i + 1) d) 0 else v := by
  induction h with
  | nil => simp
  | cons a v l h h1 h2 ih =>
    intro i hi
    cases i with
    | zero =>
      rcases h.head with ⟨rfl, hu⟩ | ⟨b, l', rfl, hu⟩
      · simpa using hu
      · simpa using hu
    | succ i =>
      have := ih i (by simpa using hi)
      simpa using this

/-- The rest of a simple path from one of its vertices. -/
theorem Net.Arc.suffix {u v : ℂ} {l : List D} (h : N.Arc u v l) {x : ℂ} (hx : N.Vis l v x) :
    ∃ l', N.Arc x v l' ∧ l' ⊆ l := by
  induction h with
  | nil u =>
    rcases hx with rfl | ⟨b, hb, -⟩
    · exact ⟨[], .nil _, by simp⟩
    · simp at hb
  | cons a v l h h1 h2 ih =>
    by_cases hax : x = N.e a 0
    · subst hax; exact ⟨_, .cons a v l h h1 h2, fun _ h => h⟩
    · have : N.Vis l v x := by
        rcases hx with hx | ⟨b, hb, hx⟩
        · exact .inl hx
        · rcases List.mem_cons.1 hb with rfl | hb
          · exact (hax hx).elim
          · exact .inr ⟨b, hb, hx⟩
      obtain ⟨l', hl, hs⟩ := ih this
      exact ⟨l', hl, fun _ h => List.mem_cons_of_mem _ (hs h)⟩

/-- One edge of a permitted set. -/
def Net.Step (N : Net D ι) (E : Set D) (x y : ℂ) : Prop := ∃ b ∈ E, N.e b 0 = x ∧ N.e b 1 = y

theorem Net.exists_arc {E : Set D} {u v : ℂ} (h : Relation.ReflTransGen (N.Step E) u v) :
    ∃ l, N.Arc u v l ∧ ∀ b ∈ l, b ∈ E := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], .nil _, by simp⟩
  | head h _ ih =>
    obtain ⟨b, hb, rfl, rfl⟩ := h
    obtain ⟨l, hl, hlE⟩ := ih
    by_cases hv : N.Vis l v (N.e b 0)
    · obtain ⟨l', hl', hs⟩ := hl.suffix hv
      exact ⟨l', hl', fun c hc => hlE c (hs hc)⟩
    · refine ⟨b :: l, .cons b v l hl (fun c hc h => hv (.inr ⟨c, hc, h⟩)) (fun h => hv (.inl h)), ?_⟩
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hb
      · exact hlE c hc

/-- Joining two simple curves; `B` allows them to close up. -/
theorem trans_simple {X : Type*} [TopologicalSpace X] {x y z : X} (p : Path x y) (q : Path y z) (B : Prop)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hpq : ∀ s t, p s = q t → (s = 1 ∧ t = 0) ∨ (B ∧ s = 0 ∧ t = 1)) (s t : I)
    (h : p.trans q s = p.trans q t) : s = t ∨ (B ∧ ((s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))) := by
  have key : ∀ s t : I, (hs : (s : ℝ) ≤ 1 / 2) → (ht : ¬ (t : ℝ) ≤ 1 / 2) →
      p.trans q s = p.trans q t → s = t ∨ (B ∧ s = 0 ∧ t = 1) := by
    intro s t hs ht h
    rw [Path.trans_apply, Path.trans_apply, dite_eq_left hs, dite_eq_right ht] at h
    rcases hpq _ _ h with ⟨h1, h2⟩ | ⟨hB, h1, h2⟩
    · have h1 := congrArg Subtype.val h1
      have h2 := congrArg Subtype.val h2
      simp at h1 h2
      exact .inl (Subtype.ext (by linarith))
    · have h1 := congrArg Subtype.val h1
      have h2 := congrArg Subtype.val h2
      simp at h1 h2
      exact .inr ⟨hB, h1, Subtype.ext (show (t : ℝ) = 1 by linarith)⟩
  by_cases hs : (s : ℝ) ≤ 1 / 2 <;> by_cases ht : (t : ℝ) ≤ 1 / 2
  · rw [Path.trans_apply, Path.trans_apply, dite_eq_left hs, dite_eq_left ht] at h
    have h1 := congrArg Subtype.val (hp h)
    simp at h1
    exact .inl (Subtype.ext h1)
  · rcases key s t hs ht h with h | ⟨hB, h⟩
    · exact .inl h
    · exact .inr ⟨hB, .inl h⟩
  · rcases key t s ht hs h.symm with h | ⟨hB, h1, h2⟩
    · exact .inl h.symm
    · exact .inr ⟨hB, .inr ⟨h2, h1⟩⟩
  · rw [Path.trans_apply, Path.trans_apply, dite_eq_right hs, dite_eq_right ht] at h
    have h1 := congrArg Subtype.val (hq h)
    simp at h1
    exact .inl (Subtype.ext (by linarith))

/-- An edge of the net as a path. -/
def Net.edge (N : Net D ι) (a : D) : Path (N.e a 0) (N.e a 1) := ⟨N.e a, rfl, rfl⟩

theorem Net.edge_injective {a : D} (h : N.e a 0 ≠ N.e a 1) : Function.Injective (N.edge a) := by
  intro s t hst
  rcases N.inj a s t hst with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h'
  · exact (h hst).elim
  · exact (h hst.symm).elim

/-- A simple path of edges is drawn by one simple curve. -/
theorem Net.Arc.curve {u v : ℂ} {l : List D} (h : N.Arc u v l) (hl : l ≠ []) :
    ∃ p : Path u v, Function.Injective p ∧ range p = N.tr {b | b ∈ l} := by
  induction h with
  | nil => exact (hl rfl).elim
  | cons a v l h h1 h2 ih =>
    by_cases hl' : l = []
    · subst hl'
      rcases h.head with ⟨-, rfl⟩ | ⟨b, l', h', -⟩
      · exact ⟨N.edge a, N.edge_injective h2, by simp [Net.tr, Net.edge]⟩
      · simp at h'
    · obtain ⟨p, hp, hr⟩ := ih hl'
      have hne : N.e a 0 ≠ N.e a 1 := by
        rcases h.start with hs | ⟨b, hb, hs⟩
        · exact hs ▸ h2
        · exact hs ▸ h1 b hb
      have hh : ∀ s t, N.edge a s = p t → (s = 1 ∧ t = 0) ∨ (False ∧ s = 0 ∧ t = 1) := by
        intro s t hst
        have hm : p t ∈ N.tr {b | b ∈ l} := hr ▸ mem_range_self t
        obtain ⟨b, hb, r, hbr⟩ := N.mem_tr.1 hm
        have hv := h.ends b hb
        have hk := h.fresh h1 h2 b hb
        have hm := N.meet a b hk.symm s r (hst.trans hbr.symm)
        have hnv : ¬ N.Vis l v (N.e a 0) := by
          rintro (h | ⟨c, hc, h⟩)
          · exact h2 h
          · exact h1 c hc h
        have hvis : N.Vis l v (N.e b r) := by
          rcases hm.2 with rfl | rfl
          · exact hv.1
          · exact hv.2
        have hs : N.e b r = N.e a s := hbr.trans hst.symm
        rcases hm.1 with rfl | rfl
        · exact (hnv (hs ▸ hvis)).elim
        · left
          exact ⟨rfl, hp (hst.symm.trans p.source.symm)⟩
      refine ⟨(N.edge a).trans p, fun s t hst => ?_, ?_⟩
      · rcases trans_simple (N.edge a) p False (N.edge_injective hne) hp hh s t hst with h | h
        · exact h
        · exact h.1.elim
      · rw [Path.trans_range, hr]
        ext z; simp [Net.tr, Net.edge]

end CriticalFK.P1439
