import CriticalFK.P2204Shape
import CriticalFK.P2205Defs

/-! P2269, part 5, lists only: a consumer which only has the number 0 meets the source F in the label at the position 0 (if A) and in one label at the position y (if C). Then the branches are these labels, in this order (`branches`); from this the conclusion of `P2205.JumpRule` (`rule_of`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2269
open I01 P965 P1645 P1647 P2181 P2204

section
variable {P : ℕ → ℝ} {F G : ℕ → List (ℕ × ℕ)} {σ : Bool} {A C : Prop} {y : ℕ → ℤ} {B : ℝ}

theorem branches (hP : Tendsto P atTop atTop) (hS : ∀ᶠ j in atTop, (F j).Pairwise fun a b => a.2 < b.2) (h0 : ∀ᶠ j in atTop, ∀ a ∈ G j, a.2 = 0)
    (hH : ∀ᶠ j in atTop, ∀ d b, Hit (F j) (G j) d b ↔ b = 0 ∧ ((A ∧ d = 0) ∨ (C ∧ (d : ℤ) = y j))) (hB : 0 < B) (hy : Tendsto (fun j => (y j : ℝ) / P j) atTop (𝓝 B)) :
    ∃ W : List ℝ, W.Pairwise (· < ·) ∧ (∀ ω, ω ∈ W ↔ (A ∧ ω = 0) ∨ (C ∧ ω = B)) ∧ (∀ᶠ j in atTop, (transportValues (F j) (G j) σ).length = W.length) ∧
      ∀ k ω, W[k]? = some ω → Tendsto (fun j => (lastOf (F j) (G j) σ (P2204.num F G σ k j) : ℝ) / P j) atTop (𝓝 ω) ∧
        Tendsto (fun j => (P2204.num F G σ k j : ℝ) / P j) atTop (𝓝 (-((sg σ : ℝ) * ω))) := by
  let D : List (ℕ → ℤ) := (if A then [fun _ => 0] else []) ++ if C then [y] else []
  let W : List ℝ := (if A then [0] else []) ++ if C then [B] else []
  have hs : sg σ * sg σ = 1 := by unfold sg; split_ifs <;> rfl
  have hyp : ∀ᶠ j in atTop, 0 < y j := by
    filter_upwards [hy.eventually (lt_mem_nhds hB), hP.eventually_gt_atTop 0] with j h1 h2
    exact_mod_cast (div_pos_iff_of_pos_right h2).1 h1
  have V : ∀ᶠ j in atTop, transportValues (F j) (G j) σ = D.map fun f => -(sg σ * f j) := by
    filter_upwards [hS, h0, hH, hyp] with j k1 k2 k3 k4
    have o : One (G j) := fun v b b' h h' => (k2 _ h).trans (k2 _ h').symm
    have e1 : (transportValues (F j) (G j) σ).map (fun z => -(sg σ * z)) = D.map fun f => f j := by
      have p1 : ((transportValues (F j) (G j) σ).map (fun z => -(sg σ * z))).Pairwise (· < ·) := by
        rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem (fun {z z'} hz _ ⟨d', c', q1, q2, q3⟩ => ?_) (values_order k1 o σ)
        obtain ⟨d, c, q4, rfl⟩ := mem_values.1 hz
        have q5 := q3 d c q4 rfl
        have q6 := ((k3 _ _).1 q4).1
        have q7 := ((k3 _ _).1 q1).1
        subst q6; subst q7
        subst q2
        unfold P2181.val
        have : ∀ e : ℕ, -(sg σ * (((0 : ℕ) : ℤ) - sg σ * e)) = e := fun e => by push_cast; linear_combination (e : ℤ) * hs
        rw [this, this]; exact_mod_cast q5
      have p2 : (D.map fun f => f j).Pairwise (· < ·) := by
        dsimp only [D]; split_ifs <;> simp [k4]
      refine p1.eq_of_mem_iff p2 fun z => ?_
      have m2 : z ∈ (D.map fun f => f j) ↔ (A ∧ z = 0) ∨ (C ∧ z = y j) := by
        dsimp only [D]; split_ifs <;> simp_all
      rw [m2, List.mem_map]
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨d, c, q4, rfl⟩ := mem_values.1 hw
        obtain ⟨rfl, q5⟩ := (k3 _ _).1 q4
        have : -(sg σ * P2181.val σ d 0) = d := by unfold P2181.val; push_cast; linear_combination (d : ℤ) * hs
        rw [this]
        exact q5.imp (fun h => ⟨h.1, by exact_mod_cast h.2⟩) id
      · intro h
        have hz : 0 ≤ z := by rcases h with h | h <;> omega
        obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hz
        refine ⟨P2181.val σ d 0, mem_values.2 ⟨d, 0, (k3 _ _).2 ⟨rfl, h.imp (fun h => ⟨h.1, by exact_mod_cast h.2⟩) id⟩, rfl⟩, ?_⟩
        unfold P2181.val; push_cast; linear_combination (d : ℤ) * hs
    have e2 := congrArg (List.map fun z => -(sg σ * z)) e1
    rw [List.map_map, List.map_map] at e2
    have e3 : ((fun z => -(sg σ * z)) ∘ fun z : ℤ => -(sg σ * z)) = id := by
      funext z; simp only [Function.comp_apply, id]; linear_combination z * hs
    rw [e3, List.map_id] at e2
    exact e2
  have DW : ∀ (k : ℕ) (ω : ℝ), W[k]? = some ω → ∃ f : ℕ → ℤ, D[k]? = some f ∧ (∀ᶠ j in atTop, 0 ≤ f j ∧ ((A ∧ f j = 0) ∨ (C ∧ f j = y j))) ∧ Tendsto (fun j => (f j : ℝ) / P j) atTop (𝓝 ω) := by
    have t0 : Tendsto (fun j => ((0 : ℤ) : ℝ) / P j) atTop (𝓝 0) := by simp
    intro k ω h
    dsimp only [W, D] at h ⊢
    by_cases hA : A <;> by_cases hC : C <;> simp only [hA, hC, ite_true, ite_false, List.nil_append, List.append_nil, List.cons_append, true_and, false_and, false_or, or_false] at h ⊢ <;>
      rcases k with - | - | k <;> simp at h
    · subst h; exact ⟨_, rfl, .of_forall fun j => ⟨le_rfl, .inl rfl⟩, t0⟩
    · subst h; exact ⟨_, rfl, hyp.mono fun j hj => ⟨hj.le, .inr rfl⟩, hy⟩
    · subst h; exact ⟨_, rfl, .of_forall fun j => ⟨le_rfl, rfl⟩, t0⟩
    · subst h; exact ⟨_, rfl, hyp.mono fun j hj => ⟨hj.le, rfl⟩, hy⟩
  refine ⟨W, ?_, fun ω => ?_, V.mono fun j hj => ?_, fun k ω h => ?_⟩
  · dsimp only [W]; split_ifs <;> simp [hB]
  · dsimp only [W]; split_ifs <;> simp_all
  · rw [hj, List.length_map]; dsimp only [W, D]; split_ifs <;> rfl
  · obtain ⟨f, h1, h2, h3⟩ := DW k ω h
    have h4 : ∀ᶠ j in atTop, P2204.num F G σ k j = -(sg σ * f j) := V.mono fun j hj => by
      unfold P2204.num; rw [hj, List.getElem?_map, h1]; rfl
    constructor
    · refine h3.congr' ?_
      filter_upwards [h4, h2, hH] with j a b k3
      obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le b.1
      rw [a, hd]
      have e : -(sg σ * (d : ℤ)) = P2181.val σ d 0 := by unfold P2181.val; push_cast; ring
      rw [e, lastOf_eq ⟨(k3 _ _).2 ⟨rfl, by rw [hd] at b; exact b.2.imp (fun h => ⟨h.1, by exact_mod_cast h.2⟩) id⟩, fun d' c' q1 q2 => ?_⟩]
      · simp
      · have := ((k3 _ _).1 q1).1
        subst this
        unfold P2181.val at q2
        have : (d' : ℤ) = d := by linear_combination (-sg σ) * q2 + ((d : ℤ) - d') * hs
        omega
    · have := (h3.const_mul (sg σ : ℝ)).neg
      refine this.congr' (h4.mono fun j a => ?_)
      dsimp only; rw [a]; push_cast; ring
end

/-! ### The rows -/

section rows
variable {c : FiniteChartCode} {b : Fin c.blocks} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- **Which transport rows are in a block.** -/
theorem row_iff (hx : c.Realized x P m) {i u l v : ℕ} (hu : u < 2) (hv : v < 2) {rev : Bool} {k : ℕ} : SlotRowQuery.transport (i,true,u) (l,false,v) rev k ∈ c.rows[b] ↔
    (i ∈ c.groups.getD b.val [] ∧ l ∈ c.groups.getD b.val []) ∧
      rev = transportReversed (chartInterface x P c.key.requests m (i,true,u)) (chartInterface x P c.key.requests m (l,false,v)) ∧
      k < (transportValues (chartInterface x P c.key.requests m (i,true,u)) (chartInterface x P c.key.requests m (l,false,v)) rev).length := by
  rw [P2025.rows_eq hx b, List.mem_dedup, List.mem_append]
  constructor
  · rintro (hr | hr)
    · exfalso
      obtain ⟨j, -, hr⟩ := List.mem_flatMap.1 hr
      unfold pieceRows at hr
      split at hr
      · simp only [List.mem_append] at hr
        rcases hr with (hr | hr) | hr <;> split_ifs at hr <;> simp at hr
      · simp at hr
    · obtain ⟨s, hs, hr⟩ := List.mem_flatMap.1 hr
      obtain ⟨t, ht, hr⟩ := List.mem_flatMap.1 hr
      obtain ⟨k', hk, hr⟩ := List.mem_flatMap.1 hr
      obtain ⟨i', hi', hs⟩ := List.mem_flatMap.1 hs
      obtain ⟨l', hl', ht⟩ := List.mem_flatMap.1 ht
      simp only [List.mem_cons, SlotRowQuery.transport.injEq, List.not_mem_nil, or_false, reduceCtorEq] at hr
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hr
      simp only [piecePorts, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hs ht
      obtain rfl : i = i' := by rcases hs with h | h <;> exact h.1
      obtain rfl : l = l' := by rcases ht with h | h <;> exact h.1
      exact ⟨⟨hi', hl'⟩, rfl, List.mem_range.1 hk⟩
  · rintro ⟨⟨h1, h2⟩, rfl, h3⟩
    refine .inr (List.mem_flatMap.2 ⟨_, List.mem_flatMap.2 ⟨i, h1, ?_⟩, List.mem_flatMap.2 ⟨_, List.mem_flatMap.2 ⟨l, h2, ?_⟩, List.mem_flatMap.2 ⟨k, List.mem_range.2 h3, List.mem_cons_self⟩⟩⟩)
    · interval_cases u <;> simp [piecePorts]
    · interval_cases v <;> simp [piecePorts]
end rows

/-! ### The rule for one jump -/

section rule
open P2025
variable {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (c : FiniteChartCode) (s : Ω × MosaicMarks) (b : Fin c.blocks)

/-- The conclusion of `JumpRule` for one source and one consumer. -/
def Rule (i u l : ℕ) : Prop := ∃ (A C : Prop) (σ : ℕ) (B : ℝ), 0 < B ∧
  (A → ∀ v < 2, ∃ rev k, SlotRowQuery.transport (i,true,u) (l,false,v) rev k ∈ c.rows[b]) ∧
  ∀ v < 2, ∀ rev, (∃ k, SlotRowQuery.transport (i,true,u) (l,false,v) rev k ∈ c.rows[b]) →
    (∀ k, SlotRowQuery.transport (i,true,u) (l,false,v) rev k ∈ c.rows[b] → ∃ ω, LastAt x c s (i,true,u) (l,false,v) rev k ω ∧ ValAt x (P2025.val x c s (i,true,u) (l,false,v) rev k) (-((sgn rev : ℝ) * ω)) ∧
      ¬ LongAt x c s (i,true,u) (l,false,v) rev k ω) ∧
    (∀ k k' ω, SlotRowQuery.transport (i,true,u) (l,false,v) rev k ∈ c.rows[b] → SlotRowQuery.transport (i,true,u) (l,false,v) rev k' ∈ c.rows[b] →
      LastAt x c s (i,true,u) (l,false,v) rev k ω → LastAt x c s (i,true,u) (l,false,v) rev k' ω → k = k') ∧
    ∀ ω, (∃ k, SlotRowQuery.transport (i,true,u) (l,false,v) rev k ∈ c.rows[b] ∧ LastAt x c s (i,true,u) (l,false,v) rev k ω) ↔ (A ∧ ω = 0) ∨ (C ∧ v = σ ∧ ω = B)

/-- What the two lists of a jump meet of the source: the position 0 in both (if A), the position y in one of them (if C). -/
def Meets (i u l : ℕ) : Prop := ∃ (A C : Prop) (σ : ℕ) (y : ℕ → ℤ) (B : ℝ), 0 < B ∧ Tendsto (fun j => (y j : ℝ) / x.primary.scale j) atTop (𝓝 B) ∧
  ∀ᶠ j in atTop, (face x c s (i,true,u) j).Pairwise (fun a b => a.2 < b.2) ∧ ∀ v < 2, (∀ a ∈ face x c s (l,false,v) j, a.2 = 0) ∧
    ∀ d e, Hit (face x c s (i,true,u) j) (face x c s (l,false,v) j) d e ↔ e = 0 ∧ ((A ∧ d = 0) ∨ ((C ∧ v = σ) ∧ (d : ℤ) = y j))

variable {x c s b}

theorem rule_none {i u l : ℕ} (h : ∀ v < 2, ∀ rev k, SlotRowQuery.transport (i,true,u) (l,false,v) rev k ∉ c.rows[b]) : Rule x c s b i u l :=
  ⟨False, False, 0, 1, one_pos, False.elim, fun v hv rev ⟨k, hk⟩ => (h v hv rev k hk).elim⟩

theorem rule_of (hP : Tendsto x.primary.scale atTop atTop) (hx : ∀ᶠ j in atTop, c.Realized (x.primary.finite j s.1) (x.primary.scale j) s.2) {i u l : ℕ} (hu : u < 2)
    (hi : i ∈ c.groups.getD b.val []) (hl : l ∈ c.groups.getD b.val []) (H : Meets x c s i u l) : Rule x c s b i u l := by
  obtain ⟨A, C, σ, y, B, hB, hy, H⟩ := H
  refine ⟨A, C, σ, B, hB, fun hA v hv => ?_, fun v hv rev ⟨k₀, hk₀⟩ => ?_⟩
  · obtain ⟨j, h1, h2⟩ := (hx.and H).exists
    have h3 := ((h2.2 v hv).2 0 0).2 ⟨rfl, .inl ⟨hA, rfl⟩⟩
    refine ⟨_, 0, (row_iff h1 hu hv).2 ⟨⟨hi, hl⟩, rfl, List.length_pos_of_mem (mem_values.2 ⟨0, 0, h3, rfl⟩)⟩⟩
  · obtain ⟨W, w1, w2, w3, w4⟩ := branches (F := face x c s (i,true,u)) (G := face x c s (l,false,v)) (A := A) (C := C ∧ v = σ) (σ := rev) hP (H.mono fun j h => h.1) (H.mono fun j h => (h.2 v hv).1)
      (H.mono fun j h => (h.2 v hv).2) hB hy
    have rows : ∀ k, SlotRowQuery.transport (i,true,u) (l,false,v) rev k ∈ c.rows[b] ↔ k < W.length := fun k => by
      obtain ⟨j, h1, h2⟩ := (hx.and w3).exists
      have h3 := ((row_iff h1 hu hv).1 hk₀).2.1
      rw [row_iff h1 hu hv, ← h2]
      exact ⟨fun h => h.2.2, fun h => ⟨⟨hi, hl⟩, h3, h⟩⟩
    have at_ : ∀ k (hk : k < W.length), LastAt x c s (i,true,u) (l,false,v) rev k W[k] ∧ ValAt x (P2025.val x c s (i,true,u) (l,false,v) rev k) (-((sgn rev : ℝ) * W[k])) := fun k hk =>
      w4 k _ (List.getElem?_eq_getElem hk)
    refine ⟨fun k hk => ?_, fun k k' ω hk hk' h h' => ?_, fun ω => ?_⟩
    · have hk := (rows k).1 hk
      refine ⟨_, (at_ k hk).1, (at_ k hk).2, fun ⟨_, α, h⟩ => ?_⟩
      exact Arc.moves (F := face x c s (i,true,u)) (G := face x c s (l,false,v)) (σ := rev) hP h (H.mono fun j h => (h.2 v hv).1)
    · have hk := (rows k).1 hk
      have hk' := (rows k').1 hk'
      have e : W[k] = W[k'] := (tendsto_nhds_unique (at_ k hk).1 h).trans (tendsto_nhds_unique (at_ k' hk').1 h').symm
      exact (List.Nodup.getElem_inj_iff (w1.imp ne_of_lt)).1 e
    · rw [← and_assoc, ← w2]
      constructor
      · rintro ⟨k, hk, h⟩
        have hk := (rows k).1 hk
        rw [tendsto_nhds_unique h (at_ k hk).1]; exact List.getElem_mem hk
      · intro h
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
        exact ⟨k, (rows k).2 hk, (at_ k hk).1⟩
end rule

end CriticalFK.P2269
#print axioms CriticalFK.P2269.rule_of
