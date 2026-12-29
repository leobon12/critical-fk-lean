import CriticalFK.P1488Names
import CriticalFK.P580Words
import CriticalFK.P580Transfer

/-! P1492: the numbers. Two samples with one record and with open buffers: common steps, common labels, small
oscillation in the omitted middle, and the clearances of an initial wall. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1492
open I01

/-- What the buffers of one sample say when there is no helper. -/
structure Room (e : PassageCase) (r P : ℝ) (w : PassageView) : Prop where
  cut : outerCut e r false < w.base ∧ w.base + outerCut e r true < w.trace.steps.length
  osc : ∀ (j : ℤ) (a : Fin 2), |j| ≤ innerCut e r → |((w.trace.path (w.base + j) a - w.trace.path w.base a : ℤ) : ℝ)| < (e.regime.v : ℝ)*P
  width : 2 * (recordBound e P : ℤ) < w.trace.height w.base - w.trace.floor w.base
  wall : e.kind = .initialWall → ∀ u ≤ w.base - outerCut e r false,
    10 * (e.regime.D : ℝ)*P < ((w.trace.height u - w.label e : ℤ) : ℝ) ∧ 10 * (e.regime.D : ℝ)*P < ((w.label e - w.trace.floor u : ℤ) : ℝ)

theorem of_least {lo hi : ℕ} {f : ℕ → ℤ} {d : ℤ} {c : ℝ} (h : c < leastOn lo hi f d) {u : ℕ} (h1 : lo ≤ u) (h2 : u ≤ hi) : c < f u := by
  have hu : u ∈ Finset.Icc lo hi := Finset.mem_Icc.2 ⟨h1, h2⟩
  unfold leastOn at h
  rw [dite_eq_left ⟨u, hu⟩] at h
  exact h.trans_le (by exact_mod_cast Finset.inf'_le f hu)

theorem of_sup {ι : Type*} {S : Finset ι} {f : ι → ℕ} {c : ℝ} (h : ((S.sup f : ℕ) : ℝ) < c) {i : ι} (hi : i ∈ S) :
    (f i : ℝ) < c := lt_of_le_of_lt (by exact_mod_cast Finset.le_sup hi) h

theorem room_of {e : PassageCase} {d : ℕ} (he : e.Valid d) {r P : ℝ} {grid : ℕ} {w : PassageView} {h t b : Bool}
    (hb : S20.Buffered e.regime r P (buffersOf e r P grid w) h t b) : 0 < r ∧ 0 < P ∧ Room e r P w := by
  obtain ⟨-, q1, -, -, v0, vD, Dx, Ds, i0, -⟩ := id he.1
  have hf0 := he.2.2.2.2.1
  obtain ⟨n1, n2, n3, n4, n5⟩ := P580.regime_nonneg he.1
  have v0' : (0:ℝ) < e.regime.v := by exact_mod_cast v0
  have vD' : 20 * (e.regime.v:ℝ) < e.regime.D := by exact_mod_cast vD
  have Dx' : 10 * (e.regime.D:ℝ) < e.regime.exterior := by exact_mod_cast Dx
  have i0' : (0:ℝ) < e.regime.inset := by exact_mod_cast i0
  set ε : ℝ := if b = true then (e.regime.inset : ℝ) else 0 with hε
  have ε0 : 0 ≤ ε := by rw [hε]; split_ifs <;> linarith
  by_cases hf : w.Fits e
  swap
  · unfold buffersOf at hb
    rw [ite_eq_left hf] at hb
    exact absurd hb (failedBuffers_fail _ (by linarith) i0.le r P hb.2.1 _ _ _)
  unfold buffersOf at hb
  rw [ite_eq_right (not_not.2 hf)] at hb
  obtain ⟨hr, hP, b1, -, b4, -, -, b6, b7⟩ := hb
  dsimp only at b1 b4 b6 b7
  rw [← hε] at b1 b4
  have eP : 0 ≤ ε * P := mul_nonneg ε0 hP.le
  have vP : 0 < (e.regime.v:ℝ) * P := mul_pos v0' hP
  have hR : (0:ℝ) ≤ recordBound e P := Nat.cast_nonneg _
  have hDP : 10 * (e.regime.D:ℝ) * P < e.regime.exterior * P := mul_lt_mul_of_pos_right Dx' hP
  have hcut : outerCut e r false < w.base ∧ w.base + outerCut e r true < w.trace.steps.length := by
    have g : ∀ {a : ℚ}, (0:ℝ) < a → (⌊(a:ℝ)*r⌋₊ : ℝ) ≤ a*r := fun h => Nat.floor_le (mul_nonneg h.le hr.le)
    simp only [Nat.cast_zero, zero_add, add_zero, Int.cast_natCast] at b6 b7
    constructor
    · have : (outerCut e r false : ℝ) < w.base := (g n4).trans_lt b6
      exact_mod_cast this
    · have h1 : (outerCut e r true : ℝ) ≤ (e.regime.outerAfter : ℝ)*r := g n5
      have : (w.base : ℝ) + outerCut e r true < w.trace.steps.length := by linarith
      exact_mod_cast this
  refine ⟨hr, hP, hcut, fun j a hj => ?_, ?_, fun hk u hu => ?_⟩
  · have h1 := of_sup b1 (i := j) (Finset.mem_Icc.2 (abs_le.1 hj))
    have h2 := of_sup h1 (Finset.mem_univ a)
    rw [Nat.cast_natAbs, Int.cast_abs] at h2
    refine lt_trans h2 ?_
    nlinarith
  · have c3 := b4 3
    simp only [Fin.isValue, ite_true] at c3
    have c4 : ((e.regime.exterior : ℝ) + ε)*P + 2*(recordBound e P : ℝ) <
        (leastOn (w.base - outerCut e r false) (w.base + outerCut e r true) (fun u => w.trace.height u - w.trace.floor u) 0 : ℤ) := by
      push_cast at c3 ⊢; linarith
    have h0 := of_least c4 (u := w.base) (by omega) (by omega)
    have h1 : (2 * (recordBound e P : ℤ) : ℝ) < ((w.trace.height w.base - w.trace.floor w.base : ℤ) : ℝ) := by
      push_cast at h0 ⊢; nlinarith
    exact_mod_cast h1
  · have hk0 : ¬ e.kind = .none := by rw [hk]; decide
    have hw : e.half.forward = false := hf0 (.inr hk)
    have hkA : w.aperture.kind = .initialWall := by
      have h1 := hf.1
      rw [hk] at h1
      split_ifs at h1
      exact h1
    have c0 := b4 0
    have c1 := b4 1
    simp only [Fin.isValue, hk0, ite_false, ite_true, one_ne_zero, show ¬ (0 : Fin 4) = 3 by decide, show ¬ (1 : Fin 4) = 3 by decide, hw, hkA, Bool.false_eq_true] at c0 c1
    have d0 := of_least c0 (Nat.zero_le u) hu
    have d1 := of_least c1 (Nat.zero_le u) hu
    exact ⟨lt_trans (by nlinarith) d0, lt_trans (by nlinarith) d1⟩

/-- Two traces with one record. -/
structure Nums (T T' : SegmentTrace) (t t' o₁ o₂ i : ℕ) (Λ κ : ℤ) : Prop where
  io₁ : i ≤ o₁
  io₂ : i ≤ o₂
  cut : o₁ < t ∧ t + o₂ < T.steps.length
  cut' : o₁ < t' ∧ t' + o₂ < T'.steps.length
  steps₁ : ∀ k < o₁ - i, T'.steps[t'-o₁+k]? = T.steps[t-o₁+k]?
  steps₂ : ∀ k < o₂ - i, T'.steps[t'+i+k]? = T.steps[t+i+k]?
  path₁ : ∀ k ≤ o₁ - i, ∀ a, T'.path (t'-o₁+k : ℕ) a - T'.path t' a = T.path (t-o₁+k : ℕ) a - T.path t a
  path₂ : ∀ k ≤ o₂ - i, ∀ a, T'.path (t'+i+k : ℕ) a - T'.path t' a = T.path (t+i+k : ℕ) a - T.path t a
  lab₁ : ∀ k ≤ o₁ - i, ∀ a, |T.path (t-o₁+k : ℕ) a - T.path t a| ≤ Λ
  lab₂ : ∀ k ≤ o₂ - i, ∀ a, |T.path (t+i+k : ℕ) a - T.path t a| ≤ Λ
  osc : ∀ x, t - i ≤ x → x ≤ t + i → ∀ a, |T.path x a - T.path t a| ≤ κ
  osc' : ∀ x, t' - i ≤ x → x ≤ t' + i → ∀ a, |T'.path x a - T'.path t' a| ≤ κ
  kl : κ ≤ Λ
  sep : T.floor t + Λ ≤ T.height t - Λ
  sep' : T'.floor t' + Λ ≤ T'.height t' - Λ

theorem bound_large {e : PassageCase} {r P : ℝ} {R : PassageRecord} (hR : RegularRecord e r P R) : 10 * (e.regime.D : ℝ) * P < e.bound * P := by
  obtain ⟨-, -, -, -, -, -, -, h8, h9, -⟩ := hR
  obtain ⟨b, hb⟩ : ∃ b : S21.Bit, e.kind = .none ∨ b ≠ e.half := ⟨⟨e.half.coordinate, !e.half.forward⟩, .inr fun h => by
    have := congrArg S21.Bit.forward h; simp at this⟩
  obtain ⟨i, hi, h⟩ := h9 b hb
  have := (abs_lt.1 (h8 b i hi)).1
  linarith

theorem nums_of {e : PassageCase} {d : ℕ} (he : e.Valid d) {r P : ℝ} {w w' : PassageView} (hr : 0 < r) (hP : 0 < P) (h : Room e r P w) (h' : Room e r P w')
    (hR : RegularRecord e r P (passageRecord e r P w)) (hE : passageRecord e r P w' = passageRecord e r P w) :
    Nums w.trace w'.trace w.base w'.base (outerCut e r false) (outerCut e r true) (innerCut e r) (recordBound e P) ⌊2*((e.regime.v : ℝ)*P)⌋ := by
  have hbig := bound_large hR
  obtain ⟨-, q1, -, -, v0, vD, -⟩ := id he.1
  have v0' : (0:ℝ) < e.regime.v := by exact_mod_cast v0
  have vD' : 20 * (e.regime.v:ℝ) < e.regime.D := by exact_mod_cast vD
  have vP : 0 < (e.regime.v:ℝ) * P := mul_pos v0' hP
  have vDP : 20 * (e.regime.v:ℝ) * P < e.regime.D * P := mul_lt_mul_of_pos_right vD' hP
  obtain ⟨q2, q3⟩ := lt_min_iff.1 q1
  have key : ∀ {a b : ℚ}, a < b → ⌊(a : ℝ)*r⌋₊ ≤ ⌊(b : ℝ)*r⌋₊ := fun h =>
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right (by exact_mod_cast h.le) hr.le)
  have io₁ : innerCut e r ≤ outerCut e r false := key q2
  have io₂ : innerCut e r ≤ outerCut e r true := key q3
  obtain ⟨c1, c2⟩ := h.cut
  obtain ⟨c1', c2'⟩ := h'.cut
  obtain ⟨-, -, -, -, -, -, -, h8, -⟩ := hR
  have hL : ∀ {z : ℤ}, |(z:ℝ)| < e.bound * P → |z| ≤ (recordBound e P : ℤ) := fun {z} hz => by
    have h1 : (e.bound:ℝ) * P ≤ (recordBound e P : ℝ) := Nat.le_ceil _
    have h2 : ((|z| : ℤ) : ℝ) < ((recordBound e P : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast h2.le
  have eo : ∀ j a, _ = _ := fun j a => congrFun (congrFun (congrArg S20.BufferedRecord.mainOffsets hE) j) a
  have eb := congrArg (fun R => S20.RawBlock.moves (S20.BufferedRecord.before R)) hE
  have ea := congrArg (fun R => S20.RawBlock.moves (S20.BufferedRecord.after R)) hE
  have plain_inj : Function.Injective plainMove := fun x y h => Prod.ext (congrArg S20.RetainedMove.step h) (congrArg S20.RetainedMove.filling h)
  generalize hi : innerCut e r = i at *
  generalize ho₁ : outerCut e r false = o₁ at *
  generalize ho₂ : outerCut e r true = o₂ at *
  simp only [passageRecord, hi, ho₁, ho₂] at eb ea eo
  have eo0 : ∀ a, w'.trace.path (w'.base - i : ℕ) a - w'.trace.path w'.base a = w.trace.path (w.base - i : ℕ) a - w.trace.path w.base a := fun a => by
    have := eo 0 a
    simp only [ite_true] at this
    rw [show ((w'.base - i : ℕ) : ℤ) = (w'.base : ℤ) + -(i:ℤ) by omega, show ((w.base - i : ℕ) : ℤ) = (w.base : ℤ) + -(i:ℤ) by omega]; exact this
  have eo1 : ∀ a, w'.trace.path (w'.base + i : ℕ) a - w'.trace.path w'.base a = w.trace.path (w.base + i : ℕ) a - w.trace.path w.base a := fun a => by
    have := eo 1 a
    simp only [one_ne_zero, ite_false] at this
    push_cast; exact this
  have ms : ∀ k ≤ o₁ - i, ∀ a, w'.trace.path (w'.base-o₁+k : ℕ) a - w'.trace.path (w'.base-o₁ : ℕ) a = w.trace.path (w.base-o₁+k : ℕ) a - w.trace.path (w.base-o₁ : ℕ) a := fun k hk a => by
    rw [← P580.movesSum_take w'.trace hk (-(o₁:ℤ)) a, ← P580.movesSum_take w.trace hk (-(o₁:ℤ)) a, eb]
  have ms' : ∀ k ≤ o₂ - i, ∀ a, w'.trace.path (w'.base+i+k : ℕ) a - w'.trace.path (w'.base+i : ℕ) a = w.trace.path (w.base+i+k : ℕ) a - w.trace.path (w.base+i : ℕ) a := fun k hk a => by
    rw [← P580.movesSum_take w'.trace hk (i:ℤ) a, ← P580.movesSum_take w.trace hk (i:ℤ) a, ea]
  have oscil : ∀ {w : PassageView}, Room e r P w → i ≤ w.base → ∀ x, w.base - i ≤ x → x ≤ w.base + i → ∀ a, |w.trace.path x a - w.trace.path w.base a| ≤ ⌊2*((e.regime.v : ℝ)*P)⌋ := by
    intro w h hb x h1 h2 a
    have h3 := h.osc ((x:ℤ) - w.base) a (by rw [hi, abs_le]; omega)
    rw [add_sub_cancel] at h3
    rw [Int.le_floor]; push_cast at h3 ⊢; linarith
  refine ⟨io₁, io₂, ⟨c1, c2⟩, ⟨c1', c2'⟩, fun k hk => ?_, fun k hk => ?_, fun k hk a => ?_, fun k hk a => ?_, fun k hk a => ?_, fun k hk a => ?_,
    oscil h (by omega), oscil h' (by omega), ?_, by have := h.width; omega, by have := h'.width; omega⟩
  · have h1 := congrArg (fun l => l[k]?) eb
    simp only [SegmentTrace.block, List.getElem?_map, List.getElem?_take_of_lt hk, List.getElem?_drop] at h1
    exact Option.map_injective plain_inj h1
  · have h1 := congrArg (fun l => l[k]?) ea
    simp only [SegmentTrace.block, List.getElem?_map, List.getElem?_take_of_lt hk, List.getElem?_drop] at h1
    exact Option.map_injective plain_inj h1
  · have h1 := ms k hk a
    have h2 := ms (o₁ - i) le_rfl a
    have h3 := eo0 a
    rw [show w'.base - o₁ + (o₁ - i) = w'.base - i by omega, show w.base - o₁ + (o₁ - i) = w.base - i by omega] at h2
    linarith
  · have h1 := ms' k hk a
    have h3 := eo1 a
    linarith
  · have h1 := h8 ⟨a, false⟩ (o₁ - i - k) (by unfold cutLength; rw [hi, ho₁]; exact Nat.sub_le _ _)
    simp only [cutValue, passageRecord, Bool.false_eq_true, ite_false, ite_true, hi, ho₁] at h1
    rw [P580.movesSum_last w.trace (Nat.sub_le (o₁-i) k) _ a (by omega)] at h1
    rw [show ((w.base - o₁ + (o₁ - i) : ℕ) : ℤ) = (w.base : ℤ) + -(i:ℤ) by omega, show w.base - o₁ + (o₁ - i) - (o₁ - i - k) = w.base - o₁ + k by omega] at h1
    refine hL ?_
    convert h1 using 3; ring
  · have h1 := h8 ⟨a, true⟩ k (by unfold cutLength; rw [hi, ho₂]; exact hk)
    simp only [cutValue, passageRecord, ite_true, one_ne_zero, ite_false, hi, ho₂] at h1
    rw [P580.movesSum_take w.trace hk _ a] at h1
    refine hL ?_
    convert h1 using 3; push_cast; ring
  · have h1 : ((⌊2*((e.regime.v : ℝ)*P)⌋ : ℤ) : ℝ) ≤ ((recordBound e P : ℤ) : ℝ) := by
      have h2 : (e.bound:ℝ) * P ≤ (recordBound e P : ℝ) := Nat.le_ceil _
      have h3 := Int.floor_le (2*((e.regime.v : ℝ)*P))
      push_cast; linarith
    exact_mod_cast h1

end CriticalFK.P1492
