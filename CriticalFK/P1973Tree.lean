import CriticalFK.P1973Trace
import CriticalFK.P1920Defs
import CriticalFK.P1404Agree

/-! P1973: for one map, the tapes which show a given tree of callers are the tapes in a box. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1973
open I01 S03 S08 S48 P490 P656 P659 F14 P952 P1595
open P1302 (CallerCode codeOf stepCaller targetIndex)
open P1920 (slotsOf)

/-- The hypotheses of the gap. -/
structure Setup (A : Finset (List ℕ)) (En : List ℕ → List ℕ) (L : List ℕ → ℕ) (src tgt φ : List ℕ → Bool)
    (o : List ℕ → CallerCode) (π : List ℕ → List ℕ) (β : List ℕ → List ℕ) : Prop where
  tree : IsTree A En L
  self : ∀ a ∈ A, φ a = true → β a = a
  up : ∀ a i, a ++ [i] ∈ A → φ (a ++ [i]) = false → β (a ++ [i]) = β a
  size : ∀ a ∈ A, 0 < (o a).size ∧ L a = (o a).steps.length
  quiet : ∀ a ∈ A, φ a = true → src a = false → L a = 0 ∧ π a = []
  aim : ∀ a ∈ A, 0 < L a → tgt a = true
  index : ∀ a ∈ A, tgt a = true → ∃ q, (o a).target = some q ∧ q.2.1 < (π (β a)).length

variable {k : ℕ} {y : ST1.Sample (ST4.size k)} {u v : Seeds}

theorem cell_iff {p i : ℕ} {r : ℝ} : r ∈ cell p i ↔ (cyclicSlot p r).map Fin.val = some i := Iff.rfl

theorem slot_eq {p i : ℕ} {r s : ℝ} (h : r ∈ cell p i) (h' : s ∈ cell p i) : cyclicSlot p r = cyclicSlot p s :=
  Option.map_injective Fin.val_injective (h.trans h'.symm)

theorem getD_cell {p i : ℕ} {r : ℝ} (hp : 0 < p) : ((cyclicSlot p r).map Fin.val).getD 0 = i ↔ r ∈ cell p i := by
  rw [cell_iff, cyclicSlot, dite_eq_left hp]; simp

/-- The shown entries of a list as cells. -/
theorem slots_iff {d : FanCaller (ST1.representative y.1)} (hn : d.originalRim.Nodup) (hp : 0 < d.originalRim.length) (l : List ℕ) :
    slotsOf (k:=k) (y,u) d l.length = l ↔
      ∀ j (h : j < l.length), u (2, d.poolKey, j) ∈ cell d.originalRim.length l[j] := by
  have key : ∀ j, ((d.targetAt (k:=k) (y,u) j).map d.originalRim.idxOf).getD 0 =
      ((cyclicSlot d.originalRim.length (u (2, d.poolKey, j))).map Fin.val).getD 0 := by
    intro j
    change (((cyclicSlot d.originalRim.length (u (2, d.poolKey, j))).bind fun i => d.originalRim[i.val]?).map d.originalRim.idxOf).getD 0 = _
    rw [cyclicSlot, dite_eq_left hp]
    simp only [Option.bind_some, Option.map_some, Option.getD_some]
    rw [List.getElem?_eq_getElem (Nat.mod_lt _ hp), Option.map_some, Option.getD_some, hn.idxOf_getElem]
  rw [slotsOf, List.ext_getElem_iff]
  simp only [List.length_map, List.length_range, true_and, List.getElem_map, List.getElem_range, key]
  exact ⟨fun h j hj => (getD_cell hp).1 (h j hj hj), fun h j hj _ => (getD_cell hp).2 (h j hj)⟩

/-- A birth reads only its slot. -/
theorem fresh_eq {D : EmbeddedDisk (ST1.representative y.1)} {b : Bool}
    (h : (freshCaller (k:=k) (y,u) D b).sourceIndex = (freshCaller (k:=k) (y,v) D b).sourceIndex) :
    freshCaller (k:=k) (y,u) D b = freshCaller (k:=k) (y,v) D b := by
  simp only [freshCaller] at h ⊢
  rw [h]

theorem index_agree {c : FanCaller (ST1.representative y.1)} {n j : ℕ}
    (h : ∀ i < n, c.targetAt (k:=k) (y,u) i = c.targetAt (k:=k) (y,v) i) (hj : targetIndex (k:=k) (y,v) c = some j) (hn : j < n) :
    targetIndex (k:=k) (y,u) c = some j ∧ c.target (k:=k) (y,u) = c.target (k:=k) (y,v) := by
  unfold targetIndex at hj ⊢
  split_ifs at hj with he
  obtain rfl := Option.some.inj hj
  have he' : ∃ j, ∃ t, c.targetAt (k:=k) (y,u) j = some t ∧ t ∈ c.eligible ∧ t ≠ c.active :=
    ⟨Nat.find he, by rw [h _ hn]; exact Nat.find_spec he⟩
  have hf : Nat.find he' = Nat.find he := by
    refine (Nat.find_eq_iff he').2 ⟨by rw [h _ hn]; exact Nat.find_spec he, fun i hi => ?_⟩
    rw [h _ (hi.trans hn)]; exact Nat.find_min he hi
  refine ⟨by rw [dite_eq_left he', hf], ?_⟩
  rw [FanCaller.target, FanCaller.target, dite_eq_left he', dite_eq_left he, hf, h _ hn]

/-- One caller of the tape u is as asked. -/
def NodeOk (y : ST1.Sample (ST4.size k)) (L : ℕ) (En : List ℕ) (src tgt φ : Bool) (o : CallerCode) (l : List ℕ) (u : Seeds)
    (d : FanCaller (ST1.representative y.1)) : Prop :=
  codeOf (k:=k) (y,u) d L En src tgt = o ∧ d.fresh = φ ∧ (φ = true → slotsOf (k:=k) (y,u) d l.length = l)

/-- Equal callers, up to the source of a birth whose source is not recorded. -/
def Same (y : ST1.Sample (ST4.size k)) (src φ : Bool) (u u₀ : Seeds) (d d₀ : FanCaller (ST1.representative y.1)) : Prop :=
  d = d₀ ∨ φ = true ∧ src = false ∧ ∃ D b, d₀ = freshCaller (k:=k) (y,u₀) D b ∧ d = freshCaller (k:=k) (y,u) D b

variable {A : Finset (List ℕ)} {En : List ℕ → List ℕ} {L : List ℕ → ℕ} {src tgt φ : List ℕ → Bool}
  {o : List ℕ → CallerCode} {π : List ℕ → List ℕ} {β : List ℕ → List ℕ}

/-- The cells which are read at the address a. -/
structure BoxAt (y : ST1.Sample (ST4.size k)) (src φ : List ℕ → Bool) (o : List ℕ → CallerCode) (π : List ℕ → List ℕ)
    (d₀ : List ℕ → FanCaller (ST1.representative y.1)) (u : Seeds) (a : List ℕ) : Prop where
  source : src a = true → φ a = true → u (1, (d₀ a).disk.key, 0) ∈ cell (o a).size (d₀ a).sourceIndex
  list : φ a = true → ∀ j (h : j < (π a).length), u (2, (d₀ a).disk.key, j) ∈ cell (o a).size (π a)[j]
  coins : Coins y u (d₀ a) ((o a).steps.map Prod.fst)

section tree
variable {R : EmbeddedDisk (ST1.representative y.1)} {u₀ : Seeds} {d₀ : List ℕ → FanCaller (ST1.representative y.1)}
  (S : Setup A En L src tgt φ o π β) (G : Good (k:=k) A En L src tgt o (y,u₀) R d₀)
  (hφ : ∀ a ∈ A, (d₀ a).fresh = φ a) (hπ : ∀ a ∈ A, φ a = true → slotsOf (k:=k) (y,u₀) (d₀ a) (π a).length = π a)
include S G hφ

theorem per_eq {a} (ha : a ∈ A) : (d₀ a).disk.filling.1 = (o a).size := congrArg CallerCode.size (G.code a ha)

/-- The birth of an address. -/
theorem birth_at (a : List ℕ) : a ∈ A → β a ∈ A ∧ φ (β a) = true ∧ (d₀ a).poolKey = (d₀ (β a)).disk.key ∧
    (d₀ a).originalRim = (d₀ (β a)).originalRim := by
  have self : ∀ a ∈ A, φ a = true → β a ∈ A ∧ φ (β a) = true ∧ (d₀ a).poolKey = (d₀ (β a)).disk.key ∧
      (d₀ a).originalRim = (d₀ (β a)).originalRim := fun a ha hf => by
    rw [S.self a ha hf]
    exact ⟨ha, hf, ((G.shape a ha).1 ((hφ a ha).trans hf)).2.1, rfl⟩
  induction a using List.reverseRecOn with
  | nil => intro ha; exact self _ ha (by rw [← hφ _ ha, G.root]; rfl)
  | append_singleton a i ih =>
    intro ha
    cases hf : φ (a ++ [i]) with
    | true => exact self _ ha hf
    | false =>
      obtain ⟨h1, h2, h3, h4⟩ := ih (S.tree.parent ha)
      obtain ⟨e, -, -, hd, -⟩ := G.event S.tree ha
      rw [S.up a i ha hf]
      have hfr := (hφ _ ha).trans hf
      rcases P1595.detached_cases (x := (y,u₀)) (d₀ a) e with ⟨b, hb⟩ | hb
      · rw [hd, hb] at hfr; simp [freshCaller] at hfr
      · rw [hd, hb]; exact ⟨h1, h2, h3, h4⟩

theorem rim_fresh {a} (ha : a ∈ A) (hf : φ a = true) : (d₀ a).originalRim.Nodup ∧ (d₀ a).originalRim.length = (o a).size := by
  have h := ((G.shape a ha).1 ((hφ a ha).trans hf)).2.2.1
  rw [h, List.length_rotate, List.nodup_rotate, boundary_length]
  exact ⟨boundary_nodup _ (G.valid S.tree a ha).1.1, per_eq S G hφ ha⟩

/-- A caller with a step or a recorded target is the same one. -/
theorem same_loud {a d} (ha : a ∈ A) (h : Same y (src a) (φ a) u u₀ d (d₀ a)) (ht : tgt a = true) : d = d₀ a := by
  rcases h with h | ⟨h1, h2, -⟩
  · exact h
  · obtain ⟨q, -, hq⟩ := S.index a ha ht
    rw [S.self a ha h1, (S.quiet a ha h1 h2).2] at hq
    simp at hq

/-- The list of a birth, for a caller which is the same up to its source. -/
theorem list_iff {a d} (ha : a ∈ A) (h : Same y (src a) (φ a) u u₀ d (d₀ a)) (hf : φ a = true) :
    slotsOf (k:=k) (y,u) d (π a).length = π a ↔
      ∀ j (h : j < (π a).length), u (2, (d₀ a).disk.key, j) ∈ cell (o a).size (π a)[j] := by
  obtain ⟨h1, h2⟩ := rim_fresh S G hφ ha hf
  have hk := ((G.shape a ha).1 ((hφ a ha).trans hf)).2.1
  rcases h with rfl | ⟨-, hs, -⟩
  · rw [slots_iff h1 (by rw [h2]; exact (S.size a ha).1), h2, hk]
  · rw [(S.quiet a ha hf hs).2]; simp [slotsOf]

include hπ

/-- The target. -/
theorem target_same {a} (ha : a ∈ A) (ht : tgt a = true)
    (hl : ∀ j (h : j < (π (β a)).length), u (2, (d₀ (β a)).disk.key, j) ∈ cell (o (β a)).size (π (β a))[j]) :
    (d₀ a).target (k:=k) (y,u) = (d₀ a).target (k:=k) (y,u₀) ∧ targetIndex (k:=k) (y,u) (d₀ a) = targetIndex (k:=k) (y,u₀) (d₀ a) ∧
      ∀ j, targetIndex (k:=k) (y,u₀) (d₀ a) = some j → (d₀ a).targetAt (k:=k) (y,u) j = (d₀ a).targetAt (k:=k) (y,u₀) j := by
  obtain ⟨h1, h2, h3, h4⟩ := birth_at S G hφ a ha
  obtain ⟨q, hq, hn⟩ := S.index a ha ht
  have hl₀ := (list_iff S G hφ h1 (.inl rfl) h2).1 (hπ _ h1 h2)
  obtain ⟨-, hi, -⟩ := G.aim S.tree ha hq
  have hr := (rim_fresh S G hφ h1 h2).2
  have hat : ∀ i < (π (β a)).length, (d₀ a).targetAt (k:=k) (y,u) i = (d₀ a).targetAt (k:=k) (y,u₀) i := by
    intro i hi
    have := slot_eq (hl i hi) (hl₀ i hi)
    rw [← h3, ← hr, ← h4] at this
    change (cyclicSlot _ (u (2, (d₀ a).poolKey, i))).bind _ = (cyclicSlot _ (u₀ (2, (d₀ a).poolKey, i))).bind _
    rw [this]
  obtain ⟨g1, g2⟩ := index_agree hat hi hn
  refine ⟨g2, g1.trans hi.symm, fun j hj => hat j ?_⟩
  obtain rfl := Option.some.inj (hi.symm.trans hj)
  exact hn

/-- The steps. -/
theorem trace_same {a} (ha : a ∈ A)
    (hl : ∀ j (h : j < (π (β a)).length), u (2, (d₀ (β a)).disk.key, j) ∈ cell (o (β a)).size (π (β a))[j])
    (hc : Coins y u (d₀ a) ((o a).steps.map Prod.fst)) :
    (callerTrace (k:=k) (y,u) (d₀ a)).take (L a) = (callerTrace (k:=k) (y,u₀) (d₀ a)).take (L a) := by
  rcases Nat.eq_zero_or_pos (L a) with h0 | h0
  · simp [h0]
  obtain ⟨hv, hlo⟩ := G.valid S.tree a ha
  refine caller_fits hv hlo (target_same S G hφ hπ ha (S.aim a ha h0) hl).1 ?_ (by rw [← G.steps ha]; exact hc)
  have := G.len ha
  rw [← (S.size a ha).2, List.length_take] at this
  omega

/-- One caller in the box is as asked. -/
theorem node_ok {a d} (ha : a ∈ A) (h : Same y (src a) (φ a) u u₀ d (d₀ a))
    (hl : ∀ j (h : j < (π (β a)).length), u (2, (d₀ (β a)).disk.key, j) ∈ cell (o (β a)).size (π (β a))[j])
    (hc : Coins y u (d₀ a) ((o a).steps.map Prod.fst)) : NodeOk y (L a) (En a) (src a) (tgt a) (φ a) (o a) (π a) u d := by
  have hf : d.fresh = φ a := by
    rcases h with rfl | ⟨h1, -, D, b, -, rfl⟩
    · exact hφ a ha
    · exact h1.symm
  refine ⟨?_, hf, fun h1 => (list_iff S G hφ ha h h1).2 fun j hj => ?_⟩
  · rw [← G.code a ha]
    cases ht : tgt a with
    | true =>
      obtain rfl := same_loud S G hφ ha h ht
      obtain ⟨-, h2, h3⟩ := target_same S G hφ hπ ha ht hl
      have h4 : (targetIndex (k:=k) (y,u) (d₀ a)).map (fun j =>
          ((d₀ a).originalRim.length, j, (((d₀ a).targetAt (k:=k) (y,u) j).map (d₀ a).originalRim.idxOf).getD 0)) =
          (targetIndex (k:=k) (y,u₀) (d₀ a)).map (fun j =>
          ((d₀ a).originalRim.length, j, (((d₀ a).targetAt (k:=k) (y,u₀) j).map (d₀ a).originalRim.idxOf).getD 0)) := by
        rw [h2]
        cases hi : targetIndex (k:=k) (y,u₀) (d₀ a) with
        | none => rfl
        | some j => simp only [Option.map_some, h3 j hi]
      unfold codeOf
      rw [trace_same S G hφ hπ ha hl hc, h4]
    | false =>
      have h0 : L a = 0 := by
        by_contra hne
        have := S.aim a ha (by omega)
        rw [ht] at this; cases this
      rcases h with rfl | ⟨-, h1, D, b, h2, rfl⟩
      · simp [codeOf, h0]
      · rw [h2]; simp [codeOf, h0, h1, freshCaller]
  · have := S.self a ha h1
    rw [this] at hl
    exact hl j hj

/-- The child of a caller with the same steps. -/
theorem child_same {a i} (ha : a ++ [i] ∈ A)
    (ht : (callerTrace (k:=k) (y,u) (d₀ a)).take (L a) = (callerTrace (k:=k) (y,u₀) (d₀ a)).take (L a)) :
    ∃ e, (callerTrace (k:=k) (y,u) (d₀ a))[i]? = some e ∧
      ((detachedCaller (k:=k) (y,u) (d₀ a) e = d₀ (a ++ [i])) ∨
        φ (a ++ [i]) = true ∧ ∃ D b, d₀ (a ++ [i]) = freshCaller (k:=k) (y,u₀) D b ∧
          detachedCaller (k:=k) (y,u) (d₀ a) e = freshCaller (k:=k) (y,u) D b) := by
  obtain ⟨e, he, het, hd, -⟩ := G.event S.tree ha
  have hi : i < L a := S.tree.few a (S.tree.parent ha) i ((S.tree.step a i).1 ha).2
  refine ⟨e, ?_, ?_⟩
  · rw [← List.getElem?_take_of_lt hi, ht]; exact het
  · rcases P1404.detached_cases (k:=k) y (d₀ a) e with ⟨D, b, h⟩ | ⟨d', h, -⟩
    · refine .inr ⟨?_, D, b, hd.trans (h u₀), h u⟩
      rw [← hφ _ ha, hd, h u₀]; rfl
    · exact .inl ((h u).trans ((h u₀).symm.trans hd.symm))

end tree
end CriticalFK.P1973
