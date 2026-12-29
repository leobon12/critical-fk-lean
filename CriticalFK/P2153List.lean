import CriticalFK.P2153Defs
import CriticalFK.P1996Pieces
import CriticalFK.P965Assembly
import CriticalFK.P1159Axes

/-! P2153: the rows of a chart with one block, by positions in the block. `skel` is the list of rows with positions instead of numbers of pieces, slices and passages; it is the same list for two blocks with the same kinds and
the same branches. `real` puts the numbers back. -/
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2153
open I01 P1548

/-- Rows of the piece at the position p. -/
def own (ch sw te : ℕ → Bool) (p : ℕ) : List SlotRowQuery :=
  (if ch p then [.outer p] else []) ++ (if sw p then [.left p,.right p] else []) ++ (if te p then [.terminal p] else [])

def pair (rv : BoundaryPort → BoundaryPort → Bool) (cn : BoundaryPort → BoundaryPort → ℕ) (s t : BoundaryPort) : List SlotRowQuery :=
  (List.range (cn s t)).flatMap fun r => [.transport s t (rv s t) r, .threshold s t (rv s t) r]

def ports (n : ℕ) (o : Bool) : List BoundaryPort := (List.range n).flatMap (piecePorts · o)

/-- The rows of a block with n pieces, by positions. -/
def skel (n : ℕ) (ch sw te : ℕ → Bool) (rv : BoundaryPort → BoundaryPort → Bool) (cn : BoundaryPort → BoundaryPort → ℕ) : List SlotRowQuery :=
  (List.range n).flatMap (own ch sw te) ++ (ports n true).flatMap fun s => (ports n false).flatMap fun t => pair rv cn s t

/-- The row with the numbers of the chart; g is the number of the piece at a position, c and w the numbers of a slice and of a passage. -/
def real (g c w : ℕ → ℕ) : SlotRowQuery → SlotRowQuery
  | .outer p => .outer (c p)
  | .left p => .left (w p)
  | .right p => .right (w p)
  | .terminal p => .terminal (g p)
  | .transport s t rev k => .transport (g s.1,s.2) (g t.1,t.2) rev k
  | .threshold s t rev k => .threshold (g s.1,s.2) (g t.1,t.2) rev k

theorem mem_ports {n : ℕ} {o : Bool} {s : BoundaryPort} : s ∈ ports n o ↔ ∃ p < n, ∃ k < 2, s = (p,o,k) := by
  simp only [ports, List.mem_flatMap, List.mem_range, piecePorts, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨p,hp,rfl | rfl⟩
    exacts [⟨p,hp,0,by omega,rfl⟩, ⟨p,hp,1,by omega,rfl⟩]
  · rintro ⟨p,hp,k,hk,rfl⟩
    refine ⟨p,hp,?_⟩
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp

/-- What can occur in the list. -/
def Legal (n : ℕ) (ch sw te : ℕ → Bool) : SlotRowQuery → Prop
  | .outer p => p < n ∧ ch p = true
  | .left p | .right p => p < n ∧ sw p = true
  | .terminal p => p < n ∧ te p = true
  | .transport s t _ _ | .threshold s t _ _ => (∃ p < n, ∃ k < 2, s = (p,true,k)) ∧ ∃ p < n, ∃ k < 2, t = (p,false,k)

section
variable {n : ℕ} {ch sw te : ℕ → Bool} {rv : BoundaryPort → BoundaryPort → Bool} {cn : BoundaryPort → BoundaryPort → ℕ}

theorem mem_skel {q : SlotRowQuery} (h : q ∈ skel n ch sw te rv cn) : Legal n ch sw te q ∧
    ∀ s t rev k, (q = .transport s t rev k ∨ q = .threshold s t rev k) → rev = rv s t ∧ k < cn s t := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨p,hp,h⟩ := List.mem_flatMap.1 h
    rw [List.mem_range] at hp
    simp only [own, List.mem_append] at h
    rcases h with (h | h) | h <;> split at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    · subst h; exact ⟨⟨hp,‹_›⟩, by simp⟩
    · rcases h with rfl | rfl <;> exact ⟨⟨hp,‹_›⟩, by simp⟩
    · subst h; exact ⟨⟨hp,‹_›⟩, by simp⟩
  · obtain ⟨s,hs,h⟩ := List.mem_flatMap.1 h
    obtain ⟨t,ht,h⟩ := List.mem_flatMap.1 h
    obtain ⟨r,hr,h⟩ := List.mem_flatMap.1 h
    rw [List.mem_range] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals
      refine ⟨⟨mem_ports.1 hs,mem_ports.1 ht⟩, ?_⟩
      rintro s' t' rev k (e | e) <;> cases e
      exact ⟨rfl,hr⟩

theorem outer_mem {p : ℕ} (hp : p < n) (hc : ch p = true) : SlotRowQuery.outer p ∈ skel n ch sw te rv cn := by
  refine List.mem_append_left _ (List.mem_flatMap.2 ⟨p,List.mem_range.2 hp,?_⟩)
  simp [own,hc]

/-- Equal data give the same list. -/
theorem skel_congr {ch' sw' te' : ℕ → Bool} {rv' : BoundaryPort → BoundaryPort → Bool} {cn' : BoundaryPort → BoundaryPort → ℕ}
    (h1 : ∀ p < n, ch p = ch' p ∧ sw p = sw' p ∧ te p = te' p) (h2 : ∀ p < n, ∀ s < n, ∀ k < 2, ∀ l < 2, rv (p,true,k) (s,false,l) = rv' (p,true,k) (s,false,l) ∧ cn (p,true,k) (s,false,l) = cn' (p,true,k) (s,false,l)) :
    skel n ch sw te rv cn = skel n ch' sw' te' rv' cn' := by
  unfold skel
  congr 1
  · rw [List.flatMap_def, List.flatMap_def]
    refine congrArg _ (List.map_congr_left fun p hp => ?_)
    obtain ⟨a,b,c⟩ := h1 p (List.mem_range.1 hp)
    unfold own; rw [a,b,c]
  · rw [List.flatMap_def, List.flatMap_def]
    refine congrArg _ (List.map_congr_left fun s hs => ?_)
    rw [List.flatMap_def, List.flatMap_def]
    refine congrArg _ (List.map_congr_left fun t ht => ?_)
    obtain ⟨p,hp,k,hk,rfl⟩ := mem_ports.1 hs
    obtain ⟨r,hr,l,hl,rfl⟩ := mem_ports.1 ht
    obtain ⟨a,b⟩ := h2 p hp r hr k hk l hl
    unfold pair; rw [a,b]

/-- The numbers are different for different positions. -/
structure Sharp (n : ℕ) (ch sw : ℕ → Bool) (g c w : ℕ → ℕ) : Prop where
  g : ∀ p < n, ∀ s < n, g p = g s → p = s
  c : ∀ p < n, ∀ s < n, ch p = true → ch s = true → p < s → c p < c s
  w : ∀ p < n, ∀ s < n, sw p = true → sw s = true → w p = w s → p = s

variable {g c w : ℕ → ℕ}

theorem Sharp.c_inj (h : Sharp n ch sw g c w) {p s : ℕ} (hp : p < n) (hs : s < n) (h1 : ch p = true) (h2 : ch s = true) (e : c p = c s) : p = s := by
  rcases lt_trichotomy p s with k | k | k
  · exact absurd e (h.c p hp s hs h1 h2 k).ne
  · exact k
  · exact absurd e (h.c s hs p hp h2 h1 k).ne'

theorem real_inj (h : Sharp n ch sw g c w) {q q' : SlotRowQuery} (hq : Legal n ch sw te q) (hq' : Legal n ch sw te q') (e : real g c w q = real g c w q') : q = q' := by
  cases q <;> cases q' <;> simp only [real, reduceCtorEq, SlotRowQuery.outer.injEq, SlotRowQuery.left.injEq, SlotRowQuery.right.injEq, SlotRowQuery.terminal.injEq, SlotRowQuery.transport.injEq,
    SlotRowQuery.threshold.injEq, Prod.mk.injEq] at e ⊢
  · exact h.c_inj hq.1 hq'.1 hq.2 hq'.2 e
  · exact h.w _ hq.1 _ hq'.1 hq.2 hq'.2 e
  · exact h.w _ hq.1 _ hq'.1 hq.2 hq'.2 e
  · exact h.g _ hq.1 _ hq'.1 e
  all_goals
    obtain ⟨⟨p1,k1,l1,-,rfl⟩,p2,k2,l2,-,rfl⟩ := hq
    obtain ⟨⟨p3,k3,l3,-,rfl⟩,p4,k4,l4,-,rfl⟩ := hq'
    obtain ⟨⟨a1,a2⟩,⟨a3,a4⟩,a5,a6⟩ := e
    obtain rfl := h.g _ k1 _ k3 a1
    obtain rfl := h.g _ k2 _ k4 a3
    exact ⟨Prod.ext rfl a2,Prod.ext rfl a4,a5,a6⟩

theorem dedup_real (h : Sharp n ch sw g c w) : ((skel n ch sw te rv cn).map (real g c w)).dedup = (skel n ch sw te rv cn).dedup.map (real g c w) :=
  P1996.dedup_map_on _ _ fun _ ha _ hb e => real_inj h (mem_skel ha).1 (mem_skel hb).1 e

end

/-! ### Passages and slices of the list -/

def leftOf? : SlotRowQuery → Option ℕ | .left i => some i | _ => none
def termOf? : SlotRowQuery → Option ℕ | .terminal i => some i | _ => none

/-- Positions of the passages, in the order of the rows. -/
def sweepsOf (A : List SlotRowQuery) : List ℕ := (A.filterMap leftOf?).dedup

/-- Positions of the slices, in increasing order. -/
def chunksOf (n : ℕ) (A : List SlotRowQuery) : List ℕ := (List.range n).filter fun p => SlotRowQuery.outer p ∈ A

theorem mem_sweepsOf {A : List SlotRowQuery} {p : ℕ} : p ∈ sweepsOf A ↔ SlotRowQuery.left p ∈ A := by
  simp only [sweepsOf, List.mem_dedup, List.mem_filterMap]
  constructor
  · rintro ⟨q,h1,h2⟩; cases q <;> simp only [leftOf?, reduceCtorEq, Option.some.injEq] at h2; exact h2 ▸ h1
  · exact fun h => ⟨_,h,rfl⟩

section
variable {n : ℕ} {ch sw te : ℕ → Bool} {g c w : ℕ → ℕ} {A : List SlotRowQuery}

theorem sweeps_real (h : Sharp n ch sw g c w) (hA : ∀ q ∈ A, Legal n ch sw te q) : ((A.map (real g c w)).filterMap leftOf?).dedup = (sweepsOf A).map w := by
  have e : (A.map (real g c w)).filterMap leftOf? = (A.filterMap leftOf?).map w := by
    rw [List.filterMap_map, List.map_filterMap]
    refine List.filterMap_congr fun s _ => ?_
    cases s <;> rfl
  rw [e, P1996.dedup_map_on]; · rfl
  intro a ha b hb e
  have key : ∀ {a}, a ∈ A.filterMap leftOf? → a < n ∧ sw a = true := fun {a} ha => by
    obtain ⟨q,h1,h2⟩ := List.mem_filterMap.1 ha
    cases q <;> simp only [leftOf?, reduceCtorEq, Option.some.injEq] at h2
    exact h2 ▸ hA _ h1
  exact h.w a (key ha).1 b (key hb).1 (key ha).2 (key hb).2 e

theorem chunks_real (h : Sharp n ch sw g c w) (hA : ∀ q ∈ A, Legal n ch sw te q) {N : ℕ} (hN : ∀ p, SlotRowQuery.outer p ∈ A → c p < N) :
    ((List.range N).filter fun a => SlotRowQuery.outer a ∈ A.map (real g c w)) = (chunksOf n A).map c := by
  have s1 : ((List.range N).filter fun a => SlotRowQuery.outer a ∈ A.map (real g c w)).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have s2 : ((chunksOf n A).map c).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine (List.pairwise_lt_range.filter (fun p => decide (SlotRowQuery.outer p ∈ A))).imp_of_mem fun {a b} ha hb hab => ?_
    have a1 := hA _ (of_decide_eq_true (List.mem_filter.1 ha).2)
    have b1 := hA _ (of_decide_eq_true (List.mem_filter.1 hb).2)
    exact h.c a a1.1 b b1.1 a1.2 b1.2 hab
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h1 h2 => absurd h1 h2.asymm) s1 s2 ((List.perm_ext_iff_of_nodup (s1.imp fun h => h.ne) (s2.imp fun h => h.ne)).2 fun a => ?_)
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_map, chunksOf]
  constructor
  · rintro ⟨-,q,hq,e⟩
    cases q <;> simp only [real, reduceCtorEq, SlotRowQuery.outer.injEq] at e
    exact ⟨_,⟨(hA _ hq).1,hq⟩,e⟩
  · rintro ⟨p,⟨h1,h2⟩,rfl⟩
    exact ⟨hN p h2,_,h2,rfl⟩

theorem idxOf_real {l : List ℕ} {f : ℕ → ℕ} {p : ℕ} (hp : p ∈ l) (hf : ∀ a ∈ l, f a = f p → a = p) : (l.map f).idxOf (f p) = l.idxOf p := by
  induction l with
  | nil => cases hp
  | cons a l ih =>
    by_cases ha : a = p
    · subst ha; simp
    · have : f a ≠ f p := fun e => ha (hf a List.mem_cons_self e)
      rw [List.map_cons, List.idxOf_cons_ne _ this, List.idxOf_cons_ne _ ha, ih ((List.mem_cons.1 hp).resolve_left (Ne.symm ha)) fun a ha => hf a (List.mem_cons_of_mem _ ha)]

end
end CriticalFK.P2153
