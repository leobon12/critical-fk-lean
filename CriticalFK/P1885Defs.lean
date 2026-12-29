import CriticalFK.P1801Plan

/-! P1885: `P1801.Gap3`, the good sample has a slot of every class. Vocabulary (`Suc`, `CEnd`, `SEnd`, `Ty`, `Keep`), and the assembly (`filled_of`): if no two ends of a
source follow each other at the good sample except in the pairs which are forced (`Ty`), then every class is there. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1885
open I01 S08 P866 P1649 P1801
open P965 (allEnds endOf sideLen)
open P1800 (labels allLabels labels_mem port_mem)
open P865 (firstAt)
open P873 (child)

variable {c : FiniteChartCode} {x x' : PalmSample} {P P' : ℝ} {m m' : MosaicMarks} {s : BoundaryPort} {v w e e' : ℕ}

section defs
variable (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks)

/-- `w` is the next label after `v` in the interface `s`. -/
def Nxt (s : BoundaryPort) (v w : ℕ) : Prop :=
  ∃ a b, (v, a) ∈ chartInterface x P c.key.requests m s ∧ (w, b) ∈ chartInterface x P c.key.requests m s ∧ a < b ∧
    ∀ u d, (u, d) ∈ chartInterface x P c.key.requests m s → ¬ (a < d ∧ d < b)

/-- `w` follows `v` in the interface `s`, in the direction of the boundary: interfaces with the number 0 run with the boundary, those with the number 1 against it. -/
def Suc (s : BoundaryPort) (v w : ℕ) : Prop := if s.2.2 = 0 then Nxt c x P m s v w else Nxt c x P m s w v

/-- `e` is the first or last label of a consumer interface of the caller `n`. -/
def CEnd (n : S12.Address) (e : ℕ) : Prop :=
  ∃ i r k l, (P865.reqs c)[i]? = some r ∧ r.address = n ∧ (i, false, k) ∈ prts c ∧ endOf (labels x P c.key.requests m (i, false, k)) l = some e

/-- `e` is the first or last label of a source interface. -/
def SEnd (e : ℕ) : Prop := ∃ q ∈ prts c, q.2.1 = true ∧ ∃ l, endOf (labels x P c.key.requests m q) l = some e

/-- **The ends whose neighbour on one side (`true`: after it in the direction of the boundary) is always an end.** The paired slot of a bridge (the next active slot stands below it); the target
(the lowest slot of the right side); the source of a caller which is not fresh (outside stands the active or the paired slot of its bridge); first and last slot of a fresh disk retained at its birth. -/
inductive Ty : ℕ → Bool → Prop
  | paired {i n ε k e} (hi : (P865.reqs c)[i]? = some (.bridge n ε)) (hk : k = 0 ∨ k = 1) (h1 : endOf (labels x P c.key.requests m (i, false, k)) true = some e)
      (h2 : endOf (labels x P c.key.requests m (i, false, k)) false ≠ some e) : Ty e (decide (k = 0))
  | target {i n t e} (hi : (P865.reqs c)[i]? = some (.terminal n t)) (hf : ¬ (t = .start ∧ P866.freshAt x n = some true))
      (h : endOf (labels x P c.key.requests m (i, false, 0)) true = some e) : Ty e true
  | source {i r k e} (hi : (P865.reqs c)[i]? = some r) (hm : moves r = true) (h0 : firstAt x P m (P865.reqs c) i = 0) (hf : P866.freshAt x r.address = some false)
      (hk : k = 0 ∨ k = 1) (h : endOf (labels x P c.key.requests m (i, false, k)) false = some e) : Ty e false
  | first {i n e} (hi : (P865.reqs c)[i]? = some (.terminal n .start)) (hf : P866.freshAt x n = some true)
      (h : endOf (labels x P c.key.requests m (i, false, 0)) false = some e) : Ty e false
  | last {i n e} (hi : (P865.reqs c)[i]? = some (.terminal n .start)) (hf : P866.freshAt x n = some true)
      (h : endOf (labels x P c.key.requests m (i, false, 0)) true = some e) : Ty e true
end defs

/-- The place of a slot on the boundary of the caller `n` at the step `T`, in the direction of the boundary: the target stands at 0, the left side before it, the right side after it, the active slot at both ends. -/
def Cd (x : PalmSample) (n : S12.Address) (T : ℕ) (y : ℤ) (v : ℕ) : Prop :=
  (y = 0 ∧ IsT x n T v) ∨ (∃ g : ℕ, On x n T .left g v ∧ y = -(g + 1)) ∨ (∃ g : ℕ, On x n T .right g v ∧ y = g + 1) ∨
    (IsA x n T v ∧ (y = -((sideLen x n T .left : ℤ) + 1) ∨ y = (sideLen x n T .right : ℤ) + 1))

/-- `w` follows `v` on the boundary of the caller. -/
def Adj (x : PalmSample) (n : S12.Address) (T v w : ℕ) : Prop := ∃ y, Cd x n T y v ∧ Cd x n T (y + 1) w

/-- **Neighbours of a source stay neighbours** as long as both stand on the boundary of a caller, and if one goes first, it is an end of an interface. The same on the rims, read around. -/
structure Keep (c : FiniteChartCode) : Prop where
  ops : ∀ x P m, c.Realized x P m → ∀ s ∈ prts c, s.2.1 = true → ∀ v w, Suc c x P m s v w → ∀ i r n, Work c x i r n →
    (Bd x n (firstAt x P m (P865.reqs c) i) v → Bd x n (firstAt x P m (P865.reqs c) i) w ∨ IsEnd c x P m w) ∧
    (Bd x n (firstAt x P m (P865.reqs c) i) w → Bd x n (firstAt x P m (P865.reqs c) i) v ∨ IsEnd c x P m v) ∧
    (Bd x n (firstAt x P m (P865.reqs c) i) v → Bd x n (firstAt x P m (P865.reqs c) i) w → Adj x n (firstAt x P m (P865.reqs c) i) v w)
  rims : ∀ x P m, c.Realized x P m → ∀ s ∈ prts c, s.2.1 = true → ∀ v w, Suc c x P m s v w → ∀ a, Known c a →
    (v ∈ rim x a → w ∈ rim x a ∨ IsEnd c x P m w) ∧ (w ∈ rim x a → v ∈ rim x a ∨ IsEnd c x P m v) ∧
    ∀ q q' : ℕ, Rim x a q v → Rim x a q' w → q' = (q + 1) % (rim x a).length

/-- The slot `w` lives on the caller `n`: on its rim, or on its boundary when an operation begins. -/
def Liv (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (n : S12.Address) (w : ℕ) : Prop :=
  w ∈ rim x n ∨ ∃ i r, Work c x i r n ∧ Bd x n (firstAt x P m (P865.reqs c) i) w

/-- **The slots of one source are made at once**, so they are old together; two neighbours go down one line of callers; an end of a source which is a label of another source is an end there too. -/
structure Joint (c : FiniteChartCode) : Prop where
  /-- If a slot of a source stands on the caller at an earlier operation, all slots of this source which stand there later stood there already. -/
  same : ∀ x P m, c.Realized x P m → ∀ s ∈ prts c, s.2.1 = true → ∀ v ∈ labels x P c.key.requests m s, ∀ w ∈ labels x P c.key.requests m s,
    ∀ i r i' r' n, Work c x i r n → Work c x i' r' n → firstAt x P m (P865.reqs c) i ≤ firstAt x P m (P865.reqs c) i' →
      Bd x n (firstAt x P m (P865.reqs c) i) v → Bd x n (firstAt x P m (P865.reqs c) i') w → Bd x n (firstAt x P m (P865.reqs c) i) w
  /-- A slot which lives below a child lies on the rim of this child, if a slot of its source lives on the mother. -/
  down : ∀ x P m, c.Realized x P m → ∀ s ∈ prts c, s.2.1 = true → ∀ v ∈ labels x P c.key.requests m s, ∀ w ∈ labels x P c.key.requests m s,
    ∀ a u b, P865.Occurs (P865.reqs c) b → P865.Under (child a u) b → Liv c x P m a v → Liv c x P m b w → w ∈ rim x (child a u)
  /-- The callers on which one slot lives stand in one line. -/
  line : ∀ x P m, c.Realized x P m → ∀ a b w, P865.Occurs (P865.reqs c) a ∨ a = [] ∨ a = [0] → P865.Occurs (P865.reqs c) b →
    Liv c x P m a w → Liv c x P m b w → P865.Under a b ∨ P865.Under b a
  /-- So do the callers of two neighbours. -/
  tree : ∀ x P m, c.Realized x P m → ∀ s ∈ prts c, s.2.1 = true → ∀ v w, Suc c x P m s v w → ∀ a b, P865.Occurs (P865.reqs c) a → P865.Occurs (P865.reqs c) b →
    Liv c x P m a v → Liv c x P m b w → P865.Under a b ∨ P865.Under b a
  /-- Two sources share the active slot after a sweep only, and it is the first label of both. -/
  own : ∀ x P m, c.Realized x P m → ∀ s ∈ prts c, s.2.1 = true → ∀ e ∈ labels x P c.key.requests m s, SEnd c x P m e →
    ∃ l, endOf (labels x P c.key.requests m s) l = some e

/-- **The neighbour of a forced end is an end**, at every realization. -/
def Forced (c : FiniteChartCode) : Prop :=
  ∀ x P m x' P' m', c.Realized x P m → c.Realized x' P' m' → ∀ e e' δ, Ty c x P m e δ → Match c x P m e x' P' m' e' → ∀ s ∈ prts c, s.2.1 = true → ∀ w,
    (if δ = true then Suc c x' P' m' s e' w else Suc c x' P' m' s w e') → IsEnd c x' P' m' w

/-- Two ends follow each other in a source only if the pair is forced. -/
def Rare (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : Prop :=
  ∀ s ∈ prts c, s.2.1 = true → ∀ v w, Suc c x P m s v w → IsEnd c x P m v → IsEnd c x P m w → Ty c x P m v true ∨ Ty c x P m w false

/-! ### Assembly -/

theorem isEnd_iff : IsEnd c x P m e ↔ e ∈ ends c x P m := by
  constructor
  · rintro ⟨q, hq, l, h⟩; exact (ends_mem hq h).1
  · intro h
    unfold ends allEnds at h
    rw [List.mem_dedup, List.mem_flatMap] at h
    obtain ⟨a, h1, h2⟩ := h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h1
    rcases List.mem_append.1 h2 with h2 | h2
    · exact ⟨q, hq, false, show List.head? _ = _ by simpa using h2⟩
    · exact ⟨q, hq, true, show List.getLast? _ = _ by simpa using h2⟩

theorem isEnd_cases (h : IsEnd c x P m e) : SEnd c x P m e ∨ ∃ n, CEnd c x P m n e := by
  obtain ⟨⟨i, o, k⟩, hq, l, h⟩ := h
  cases o with
  | true => exact .inl ⟨_, hq, rfl, l, h⟩
  | false =>
    obtain ⟨hi, -⟩ := port_shape hq
    exact .inr ⟨_, i, _, k, l, List.getElem?_eq_getElem hi, rfl, hq, h⟩

/-- The next label exists. -/
theorem nxt_ex {a d u : ℕ} (h1 : (v, a) ∈ chartInterface x P c.key.requests m s) (h2 : (u, d) ∈ chartInterface x P c.key.requests m s) (h : a < d) :
    ∃ w b, Nxt c x P m s v w ∧ (w, b) ∈ chartInterface x P c.key.requests m s ∧ a < b ∧ b ≤ d := by
  obtain ⟨⟨w, b⟩, hb, hmin⟩ := ((chartInterface x P c.key.requests m s).toFinset.filter fun u => a < u.2).exists_min_image Prod.snd ⟨(u, d), by simpa using ⟨h2, h⟩⟩
  simp only [Finset.mem_filter, List.mem_toFinset] at hb hmin
  exact ⟨w, b, ⟨a, b, h1, hb.1, hb.2, fun u' d' h3 h4 => by have := hmin (u', d') ⟨h3, h4.1⟩; dsimp only at this; omega⟩, hb.1, hb.2, hmin (u, d) ⟨h2, h⟩⟩

theorem nxt_ex' {a d u : ℕ} (h1 : (v, a) ∈ chartInterface x P c.key.requests m s) (h2 : (u, d) ∈ chartInterface x P c.key.requests m s) (h : d < a) :
    ∃ w b, Nxt c x P m s w v ∧ (w, b) ∈ chartInterface x P c.key.requests m s ∧ b < a ∧ d ≤ b := by
  obtain ⟨⟨w, b⟩, hb, hmax⟩ := ((chartInterface x P c.key.requests m s).toFinset.filter fun u => u.2 < a).exists_max_image Prod.snd ⟨(u, d), by simpa using ⟨h2, h⟩⟩
  simp only [Finset.mem_filter, List.mem_toFinset] at hb hmax
  exact ⟨w, b, ⟨b, a, hb.1, h1, hb.2, fun u' d' h3 h4 => by have := hmax (u', d') ⟨h3, h4.2⟩; dsimp only at this; omega⟩, hb.1, hb.2, hmax (u, d) ⟨h2, h⟩⟩

/-- A position which `endAt` shows belongs to an end. -/
theorem endAt_some (H : OnceAll c x P m) {r : BoundaryPort} {l : Bool} {f : ℕ} (h : endAt c s x P m r l = some f) : ∃ e, (e, f) ∈ chartInterface x P c.key.requests m s ∧ IsEnd c x P m e := by
  unfold endAt at h
  obtain ⟨e, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨e1, f1⟩, h3, rfl⟩ := Option.map_eq_some_iff.1 h2
  have h4 := List.mem_of_find?_eq_some h3
  obtain rfl : e1 = e := by simpa using List.find?_some h3
  refine ⟨e1, h4, r, ?_, l, h1⟩
  by_contra hr
  rw [H.other r hr] at h1
  cases l <;> cases h1

/-- An end shows its position. -/
theorem endAt_of (H : OnceAll c x P m) (hs : s ∈ prts c) {q : BoundaryPort} {l : Bool} {a : ℕ} (h1 : endOf (labels x P c.key.requests m q) l = some e)
    (h2 : (e, a) ∈ chartInterface x P c.key.requests m s) : endAt c s x P m q l = some a := by
  unfold endAt
  unfold labels at h1
  rw [h1, Option.bind_some, find_mem (H.nodup s hs) h2]; rfl

theorem filled_of (hx : c.Realized x P m) (H : ∀ x P m, c.Realized x P m → OnceAll c x P m) (hF : Forced c) (hR : Rare c x P m) : Filled c x P m := by
  intro s hs ho x' P' m' hx' ⟨u', d'⟩ hu
  have O := H _ _ _ hx
  have O' := H _ _ _ hx'
  have lab : ∀ {x P m v a}, (v, a) ∈ chartInterface x P c.key.requests m s → v ∈ labels x P c.key.requests m s := fun h => List.mem_map.2 ⟨_, h, rfl⟩
  -- a partner at the good sample
  have part : ∀ {e' a'}, (e', a') ∈ chartInterface x' P' c.key.requests m' s → IsEnd c x' P' m' e' →
      ∃ e a, Match c x P m e x' P' m' e' ∧ (e, a) ∈ chartInterface x P c.key.requests m s ∧ Near c s x P m a x' P' m' a' ∧ IsEnd c x P m e := by
    intro e' a' h1 h2
    obtain ⟨e, h3⟩ := match_ex hx' hx hs (isEnd_iff.1 h2)
    obtain ⟨⟨_, a⟩, h4, rfl⟩ := List.mem_map.1 (match_mem hx' hx hs h3 (lab h1))
    exact ⟨_, a, h3.symm, h4, match_near hx hx' O O' hs ho h3.symm h4 h1, isEnd_iff.2 h3.symm.left⟩
  by_cases hend : IsEnd c x' P' m' u'
  · obtain ⟨e, a, -, h2, h3, -⟩ := part hu hend
    exact ⟨_, h2, h3⟩
  -- the ends on both sides
  have neq : ∀ {e a}, (e, a) ∈ chartInterface x' P' c.key.requests m' s → IsEnd c x' P' m' e → a ≠ d' := by
    rintro e a h1 h2 rfl
    have : e = u' := congrArg Prod.fst (at_pos (O'.sorted s hs ho) h1 hu rfl)
    exact hend (this ▸ h2)
  obtain ⟨f, l, hfl⟩ : ∃ f l, labels x' P' c.key.requests m' s = f :: l := List.exists_cons_of_ne_nil (List.ne_nil_of_mem (lab hu))
  have sorted := O'.sorted s hs ho
  obtain ⟨a0, ha0, ea0, le0⟩ : ∃ a0, (f, a0) ∈ chartInterface x' P' c.key.requests m' s ∧ IsEnd c x' P' m' f ∧ a0 ≤ d' := by
    cases hI : chartInterface x' P' c.key.requests m' s with
    | nil => rw [hI] at hu; cases hu
    | cons z I =>
      have hz : z.1 = f := by unfold labels at hfl; rw [hI] at hfl; exact (List.cons.inj hfl).1
      refine ⟨z.2, by simp [← hz], ⟨s, hs, false, by change (labels _ _ _ _ _).head? = _; rw [hfl]; rfl⟩, ?_⟩
      rw [hI] at hu sorted
      rcases List.mem_cons.1 hu with rfl | hu
      · exact le_rfl
      · exact ((List.pairwise_cons.1 sorted).1 _ hu).le
  obtain ⟨g, b0, hb0, eb0, le1⟩ : ∃ g b0, (g, b0) ∈ chartInterface x' P' c.key.requests m' s ∧ IsEnd c x' P' m' g ∧ d' ≤ b0 := by
    obtain ⟨z, hz⟩ : ∃ z, (labels x' P' c.key.requests m' s).getLast? = some z := by rw [hfl]; exact ⟨_, List.getLast?_eq_getLast_of_ne_nil (by simp)⟩
    obtain ⟨⟨z, b0⟩, h1, rfl⟩ := List.mem_map.1 (List.mem_of_getLast? hz)
    refine ⟨z, b0, h1, ⟨s, hs, true, hz⟩, ?_⟩
    by_cases h : u' = z
    · exact (congrArg Prod.snd (once (O'.nodup s hs) hu h1 h)).le
    · obtain ⟨d, h2, h3⟩ := last_pos sorted hz hu h
      have := congrArg Prod.snd (once (O'.nodup s hs) h1 h2 rfl)
      dsimp only at this; omega
  obtain ⟨⟨e1', a1'⟩, h1, max1⟩ := ((chartInterface x' P' c.key.requests m' s).toFinset.filter fun u => IsEnd c x' P' m' u.1 ∧ u.2 < d').exists_max_image Prod.snd
    ⟨(f, a0), by simpa using ⟨ha0, ea0, lt_of_le_of_ne le0 (neq ha0 ea0)⟩⟩
  obtain ⟨⟨e2', a2'⟩, h2, min2⟩ := ((chartInterface x' P' c.key.requests m' s).toFinset.filter fun u => IsEnd c x' P' m' u.1 ∧ d' < u.2).exists_min_image Prod.snd
    ⟨(g, b0), by simpa using ⟨hb0, eb0, lt_of_le_of_ne le1 (neq hb0 eb0).symm⟩⟩
  simp only [Finset.mem_filter, List.mem_toFinset] at h1 h2 max1 min2
  obtain ⟨i1, E1', l1⟩ := h1
  obtain ⟨i2, E2', l2⟩ := h2
  have out : ∀ {e a}, (e, a) ∈ chartInterface x' P' c.key.requests m' s → IsEnd c x' P' m' e → a ≤ a1' ∨ a2' ≤ a := fun {e a} h h' => by
    rcases lt_or_gt_of_ne (neq h h') with h3 | h3
    · exact .inl (max1 (e, a) ⟨h, h', h3⟩)
    · exact .inr (min2 (e, a) ⟨h, h', h3⟩)
  obtain ⟨e1, a1, M1, j1, N1, E1⟩ := part i1 E1'
  obtain ⟨e2, a2, M2, j2, N2, E2⟩ := part i2 E2'
  have cmp : ∀ {a b a' b' : ℕ}, compare a b = compare a' b' → ((a < b ↔ a' < b') ∧ (b < a ↔ b' < a')) := fun {a b a' b'} h => by
    refine ⟨?_, ?_⟩
    · rw [← compare_lt_iff_lt, ← compare_lt_iff_lt, h]
    · rw [← compare_gt_iff_gt, ← compare_gt_iff_gt, h]
  have l12 : a1 < a2 := by
    obtain ⟨q, hq, l, hl⟩ := E1'
    have k1 := endAt_of O' hs hl i1
    have hl2 : endOf (labels x P c.key.requests m q) l = some e1 := match_end hx' hx hq (O'.nodup q hq) (O.nodup q hq) M1.symm hl
    have k2 := endAt_of O hs hl2 j1
    have := N2 q l
    rw [k1, k2] at this
    exact (cmp (Option.some.inj this)).1.2 (by omega)
  by_cases hbet : ∃ u d, (u, d) ∈ chartInterface x P c.key.requests m s ∧ a1 < d ∧ d < a2
  · obtain ⟨u, d, k1, k2, k3⟩ := hbet
    refine ⟨(u, d), k1, fun r l => ?_⟩
    have n1 := N1 r l
    have n2 := N2 r l
    cases f1 : endAt c s x P m r l with
    | none =>
      rw [f1] at n1
      cases f2 : endAt c s x' P' m' r l with
      | none => rfl
      | some f' => rw [f2] at n1; cases n1
    | some f =>
      rw [f1] at n1 n2
      cases f2 : endAt c s x' P' m' r l with
      | none => rw [f2] at n1; cases n1
      | some f' =>
        rw [f2] at n1 n2
        obtain ⟨p1, p2⟩ := cmp (Option.some.inj n1)
        obtain ⟨p3, p4⟩ := cmp (Option.some.inj n2)
        obtain ⟨e, he, hE⟩ := endAt_some O' f2
        change some (compare f d) = some (compare f' d')
        congr 1
        rcases out he hE with h | h
        · rw [compare_lt_iff_lt.2 (show f < d by omega), compare_lt_iff_lt.2 (show f' < d' by omega)]
        · rw [compare_gt_iff_gt.2 (show f > d by omega), compare_gt_iff_gt.2 (show f' > d' by omega)]
  · exfalso
    push Not at hbet
    have hN : Nxt c x P m s e1 e2 := ⟨a1, a2, j1, j2, l12, fun u d h h' => by have := hbet u d h h'.1; omega⟩
    obtain ⟨w, b, n1, n2, n3, n4⟩ := nxt_ex i1 hu l1
    obtain ⟨w', b', n1', n2', n3', n4'⟩ := nxt_ex' i2 hu l2
    have no1 : ¬ IsEnd c x' P' m' w := fun h => by
      rcases out n2 h with h3 | h3 <;> omega
    have no2 : ¬ IsEnd c x' P' m' w' := fun h => by
      rcases out n2' h with h3 | h3 <;> omega
    by_cases hk : s.2.2 = 0
    · rcases hR s hs ho e1 e2 (by unfold Suc; rwa [ite_eq_left hk]) E1 E2 with h | h
      · exact no1 (hF _ _ _ _ _ _ hx hx' _ _ _ h M1 s hs ho w (by rw [ite_eq_left rfl]; unfold Suc; rwa [ite_eq_left hk]))
      · exact no2 (hF _ _ _ _ _ _ hx hx' _ _ _ h M2 s hs ho w' (by rw [ite_eq_right (by simp)]; unfold Suc; rwa [ite_eq_left hk]))
    · rcases hR s hs ho e2 e1 (by unfold Suc; rwa [ite_eq_right hk]) E2 E1 with h | h
      · exact no2 (hF _ _ _ _ _ _ hx hx' _ _ _ h M2 s hs ho w' (by rw [ite_eq_left rfl]; unfold Suc; rwa [ite_eq_right hk]))
      · exact no1 (hF _ _ _ _ _ _ hx hx' _ _ _ h M1 s hs ho w (by rw [ite_eq_right (by simp)]; unfold Suc; rwa [ite_eq_right hk]))

end CriticalFK.P1885
#print axioms CriticalFK.P1885.filled_of
