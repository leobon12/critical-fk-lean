import CriticalFK.P1488Names
import CriticalFK.P580Words
import CriticalFK.P580Scales

/-! P1927: the numbers of two stages with one record: common steps, common labels, small oscillation in the gap; and the
sizes in integers (`Big`). The structure `Nums` is the one of P1492. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1927
open I01 S03 P1488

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


/-- The oscillation of the gap and the displacement of the helper, in integers. -/
def osc (e : PassageCase) (P : ℝ) : ℤ := ⌊(e.regime.v : ℝ)/5*P⌋
def dsp (e : PassageCase) (P : ℝ) : ℤ := ⌊(e.regime.v : ℝ)/10*P⌋
def ext (e : PassageCase) (P : ℝ) : ℤ := ⌊(e.regime.exterior : ℝ)*P⌋

/-- The sizes, for large units. -/
structure Big (e : PassageCase) (r P : ℝ) : Prop where
  r0 : 0 < r
  P0 : 0 < P
  v0 : 0 < (e.regime.v : ℝ)*P
  inner : 1 ≤ innerCut e r
  helper : 1 ≤ helperInner e r
  helper2 : helperInner e r ≤ helperOuterCut e r
  io₁ : innerCut e r ≤ outerCut e r false
  io₂ : innerCut e r ≤ outerCut e r true
  osc0 : 0 ≤ osc e P
  dsp0 : 0 ≤ dsp e P
  small : osc e P + dsp e P + 3 ≤ seamNear e P
  near : (seamNear e P : ℤ) + 3 ≤ seamFar e P
  far : 10 * (seamFar e P : ℤ) ≤ ext e P

theorem big_large {e : PassageCase} (he : e.regime.Valid) : ∃ L : ℝ, ∀ r P : ℝ, L ≤ r → L ≤ P → Big e r P := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := he
  obtain ⟨h2, h2'⟩ := lt_min_iff.1 h2
  have g1 : (0:ℝ) < e.regime.eta := by exact_mod_cast h1
  have g3 : (0:ℝ) < e.regime.helperEta := by exact_mod_cast h3
  have g5 : (0:ℝ) < e.regime.v := by exact_mod_cast h5
  have g6 : 20 * (e.regime.v:ℝ) < e.regime.D := by exact_mod_cast h6
  have g7 : 10 * (e.regime.D:ℝ) < e.regime.exterior := by exact_mod_cast h7
  refine ⟨max 1 (max (1/(e.regime.eta:ℝ)) (max (1/(e.regime.helperEta:ℝ)) (10/(e.regime.v:ℝ)))), fun r P hr hP => ?_⟩
  simp only [max_le_iff] at hr hP
  obtain ⟨r1, r2, r3, -⟩ := hr
  obtain ⟨p1, -, -, p4⟩ := hP
  rw [div_le_iff₀ g1] at r2
  rw [div_le_iff₀ g3] at r3
  rw [div_le_iff₀ g5] at p4
  have r0 : 0 < r := by linarith
  have P0 : 0 < P := by linarith
  have key : ∀ {a b : ℚ}, a < b → ⌊(a : ℝ)*r⌋₊ ≤ ⌊(b : ℝ)*r⌋₊ := fun h =>
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right (by exact_mod_cast h.le) r0.le)
  have vP : (10:ℝ) ≤ e.regime.v * P := by linarith
  have DP : 20 * ((e.regime.v:ℝ) * P) < e.regime.D * P := by nlinarith
  have XP : 10 * ((e.regime.D:ℝ) * P) < e.regime.exterior * P := by nlinarith
  have f1 := Int.floor_le ((e.regime.v : ℝ)/5*P)
  have f2 := Int.floor_le ((e.regime.v : ℝ)/10*P)
  have f3 : (e.regime.v:ℝ)*P ≤ (seamNear e P : ℝ) := Nat.le_ceil _
  have f4 : (seamNear e P : ℝ) < (e.regime.v:ℝ)*P + 1 := Nat.ceil_lt_add_one (by linarith)
  have f5 : (seamFar e P : ℝ) ≤ (e.regime.D:ℝ)*P := Nat.floor_le (by linarith)
  have f6 : (e.regime.D:ℝ)*P < (seamFar e P : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨r0, P0, by linarith, Nat.le_floor (by push_cast; linarith), Nat.le_floor (by push_cast; linarith), key h4, key h2, key h2',
    Int.floor_nonneg.2 (by positivity), Int.floor_nonneg.2 (by positivity), ?_, ?_, ?_⟩
  · have : ((osc e P + dsp e P + 3 : ℤ) : ℝ) ≤ ((seamNear e P : ℤ) : ℝ) := by
      push_cast; unfold osc dsp; linarith
    exact_mod_cast this
  · have : (((seamNear e P : ℤ) + 3 : ℤ) : ℝ) ≤ ((seamFar e P : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · unfold ext; rw [Int.le_floor]; push_cast; linarith

/-- The bound of the record is at least ten times the far radius. -/
theorem bound_ge {e : PassageCase} {r P : ℝ} {R : PassageRecord} (hb : Big e r P) (hR : RegularRecord e r P R) :
    10 * (seamFar e P : ℤ) ≤ recordBound e P := by
  have h1 := bound_large hR
  have h2 : (e.bound:ℝ) * P ≤ (recordBound e P : ℝ) := Nat.le_ceil _
  have h3 : (seamFar e P : ℝ) ≤ (e.regime.D:ℝ)*P := by
    refine Nat.floor_le ?_
    by_contra h
    have : seamFar e P = 0 := Nat.floor_of_nonpos (not_le.1 h).le
    have := hb.near; omega
  have : ((10 * (seamFar e P : ℤ) : ℤ) : ℝ) ≤ ((recordBound e P : ℤ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

theorem twin_nums {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'} {W : Stage M} {W' : Stage M'} {e : PassageCase} {r P : ℝ}
    {R : PassageRecord} (hb : Big e r P) (tw : Twins W W' e r P R) :
    Nums W.trace W'.trace W.base W'.base (outerCut e r false) (outerCut e r true) (innerCut e r) (recordBound e P) (osc e P) := by
  have hbd := bound_ge hb tw.regular
  have io₁ := hb.io₁
  have io₂ := hb.io₂
  obtain ⟨c1, c2⟩ := tw.ok.cuts
  obtain ⟨c1', c2'⟩ := tw.ok'.cuts
  obtain ⟨-, -, -, -, -, -, -, h8, -⟩ := tw.regular
  have hL : ∀ {z : ℤ}, |(z:ℝ)| < e.bound * P → |z| ≤ (recordBound e P : ℤ) := fun {z} hz => by
    have h1 : (e.bound:ℝ) * P ≤ (recordBound e P : ℝ) := Nat.le_ceil _
    have h2 : ((|z| : ℤ) : ℝ) < ((recordBound e P : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast h2.le
  have wid : ∀ {n : ℕ+} {M : ST1.Decorated n} {W : Stage M}, W.Ok e r P → outerCut e r false < W.base →
      W.trace.floor W.base + (recordBound e P : ℤ) ≤ W.trace.height W.base - recordBound e P := fun {n M W} ok hc => by
    have h1 := ok.width W.base (by omega) (by omega)
    have h2 : (0:ℝ) ≤ (e.regime.exterior : ℝ)*P := by
      have h3 := hb.far
      have h4 := hb.near
      have : (0:ℤ) ≤ ext e P := by omega
      exact (by exact_mod_cast this : (0:ℝ) ≤ (ext e P : ℝ)).trans (Int.floor_le _)
    have h3 : ((2 * (recordBound e P : ℤ) : ℤ) : ℝ) < ((W.trace.height W.base - W.trace.floor W.base : ℤ) : ℝ) := by
      push_cast at h1 ⊢; linarith
    have h4 : 2 * (recordBound e P : ℤ) < W.trace.height W.base - W.trace.floor W.base := by exact_mod_cast h3
    omega
  have oscil : ∀ {n : ℕ+} {M : ST1.Decorated n} {W : Stage M}, W.Ok e r P → innerCut e r ≤ W.base →
      ∀ x, W.base - innerCut e r ≤ x → x ≤ W.base + innerCut e r → ∀ a, |W.trace.path x a - W.trace.path W.base a| ≤ osc e P := by
    intro n M W ok hb x h1 h2 a
    have h3 := ok.central ((x:ℤ) - W.base) a (by rw [abs_le]; omega)
    rw [add_sub_cancel] at h3
    unfold osc; rw [Int.le_floor]; push_cast at h3 ⊢; exact h3.le
  have eb := (congrArg S20.RawBlock.moves tw.reads.before).symm.trans (congrArg S20.RawBlock.moves tw.reads'.before)
  have ea := (congrArg S20.RawBlock.moves tw.reads.after).symm.trans (congrArg S20.RawBlock.moves tw.reads'.after)
  have o := tw.reads.offsets
  have eo : ∀ j a, _ = _ := fun j a => (tw.reads'.offsets j a).symm.trans (o j a)
  have rb := tw.reads.before
  have ra := tw.reads.after
  have plain_inj : Function.Injective plainMove := fun x y h => Prod.ext (congrArg S20.RetainedMove.step h) (congrArg S20.RetainedMove.filling h)
  have osc1 := oscil tw.ok (by omega)
  have osc2 := oscil tw.ok' (by omega)
  have wid1 := wid tw.ok c1
  have wid2 := wid tw.ok' c1'
  have kl : osc e P ≤ (recordBound e P : ℤ) := by have := hb.small; have := hb.dsp0; have := hb.near; omega
  generalize W.base = t at *
  generalize W'.base = t' at *
  generalize W.trace = T at *
  generalize W'.trace = T' at *
  generalize hii : innerCut e r = i at *
  generalize ho₁ : outerCut e r false = o₁ at *
  generalize ho₂ : outerCut e r true = o₂ at *
  have eo0 : ∀ a, T'.path (t' - i : ℕ) a - T'.path t' a = T.path (t - i : ℕ) a - T.path t a := fun a => by
    have := eo 0 a
    simp only [ite_true] at this
    rw [show ((t' - i : ℕ) : ℤ) = (t' : ℤ) + -(i:ℤ) by omega, show ((t - i : ℕ) : ℤ) = (t : ℤ) + -(i:ℤ) by omega]; exact this
  have eo1 : ∀ a, T'.path (t' + i : ℕ) a - T'.path t' a = T.path (t + i : ℕ) a - T.path t a := fun a => by
    have := eo 1 a
    simp only [one_ne_zero, ite_false] at this
    push_cast; exact this
  have ms : ∀ k ≤ o₁ - i, ∀ a, T'.path (t'-o₁+k : ℕ) a - T'.path (t'-o₁ : ℕ) a = T.path (t-o₁+k : ℕ) a - T.path (t-o₁ : ℕ) a := fun k hk a => by
    rw [← P580.movesSum_take T' hk (-(o₁:ℤ)) a, ← P580.movesSum_take T hk (-(o₁:ℤ)) a, eb]
  have ms' : ∀ k ≤ o₂ - i, ∀ a, T'.path (t'+i+k : ℕ) a - T'.path (t'+i : ℕ) a = T.path (t+i+k : ℕ) a - T.path (t+i : ℕ) a := fun k hk a => by
    rw [← P580.movesSum_take T' hk (i:ℤ) a, ← P580.movesSum_take T hk (i:ℤ) a, ea]
  refine ⟨io₁, io₂, ⟨c1, c2⟩, ⟨c1', c2'⟩, fun k hk => ?_, fun k hk => ?_, fun k hk a => ?_, fun k hk a => ?_, fun k hk a => ?_, fun k hk a => ?_,
    osc1, osc2, kl, wid1, wid2⟩
  · have h1 := congrArg (fun l => l[k]?) eb
    simp only [SegmentTrace.block, List.getElem?_map, List.getElem?_take_of_lt hk, List.getElem?_drop] at h1
    exact (Option.map_injective plain_inj h1).symm
  · have h1 := congrArg (fun l => l[k]?) ea
    simp only [SegmentTrace.block, List.getElem?_map, List.getElem?_take_of_lt hk, List.getElem?_drop] at h1
    exact (Option.map_injective plain_inj h1).symm
  · have h1 := ms k hk a
    have h2 := ms (o₁ - i) le_rfl a
    have h3 := eo0 a
    rw [show t' - o₁ + (o₁ - i) = t' - i by omega, show t - o₁ + (o₁ - i) = t - i by omega] at h2
    linarith
  · have h1 := ms' k hk a
    have h3 := eo1 a
    linarith
  · have h1 := h8 ⟨a, false⟩ (o₁ - i - k) (by unfold cutLength; rw [ho₁, hii]; exact Nat.sub_le _ _)
    simp only [cutValue, Bool.false_eq_true, ite_false, o, ite_true] at h1
    rw [rb, P580.movesSum_last T (Nat.sub_le (o₁-i) k) _ a (by omega)] at h1
    rw [show ((t - o₁ + (o₁ - i) : ℕ) : ℤ) = (t : ℤ) + -(i:ℤ) by omega, show t - o₁ + (o₁ - i) - (o₁ - i - k) = t - o₁ + k by omega] at h1
    refine hL ?_
    convert h1 using 3; ring
  · have h1 := h8 ⟨a, true⟩ k (by unfold cutLength; rw [ho₂, hii]; exact hk)
    simp only [cutValue, ite_true, o, one_ne_zero, ite_false] at h1
    rw [ra, P580.movesSum_take T hk _ a] at h1
    refine hL ?_
    convert h1 using 3; push_cast; ring

end CriticalFK.P1927
