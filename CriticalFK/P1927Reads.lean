import CriticalFK.P1927Flags
import CriticalFK.P1927Word
import CriticalFK.P1927Used

/-! P1927: two stages with one record: equal steps give equal names; the numbers of the helper (kind `.negative`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1927
open I01 S03 ST1 P490 P506 P579 P1487 P1492 P1488

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'}
  {W : Stage M} {W' : Stage M'} {e : PassageCase} {r P : ℝ} {R : PassageRecord}

theorem plain_inj : Function.Injective plainMove := fun _ _ h =>
  Prod.ext (congrArg S20.RetainedMove.step h) (congrArg S20.RetainedMove.filling h)

section Steps
variable (tw : Twins W W' e r P R)
include tw

theorem reads_steps {j : Fin 3} {k : ℕ} (hk : k < count e r j) :
    (W'.drawn j).trace.steps[W'.first e r j + k]? = (W.drawn j).trace.steps[W.first e r j + k]? := by
  have h1 := congrArg (fun l => l[k]?) ((tw.reads'.moves j).symm.trans (tw.reads.moves j))
  simp only [List.getElem?_map, List.getElem?_take_of_lt hk, List.getElem?_drop] at h1
  exact Option.map_injective plain_inj h1

theorem step_data {j : Fin 3} {k : ℕ} (hk : k < count e r j) :
    stp (W'.drawn j).trace (W'.first e r j + k) = stp (W.drawn j).trace (W.first e r j + k) ∧
    ((W.drawn j).child (W.first e r j + k)).filling = ((W'.drawn j).child (W'.first e r j + k)).filling := by
  have h1 := reads_steps tw hk
  refine ⟨by unfold stp; rw [h1], ?_⟩
  obtain ⟨x, h2, -⟩ := stp_some (tw.ok.inside hk)
  rw [((tw.ok.drawn j).2.2.1 _ x h2).1, ((tw.ok'.drawn j).2.2.1 _ x (h1.trans h2)).1]

theorem named_rel {j : Fin 3} {k : ℕ} (hk : k < count e r j) {u : Flag n} {u' : Flag n'}
    (h : StepRel ((W.drawn j).state (W.first e r j + k)) ((W.drawn j).child (W.first e r j + k)) ((W'.drawn j).state (W'.first e r j + k))
      ((W'.drawn j).child (W'.first e r j + k)) (stp (W.drawn j).trace (W.first e r j + k)) u u') : Rel W W' e r P u u' := by
  have h1 := reads_steps tw hk
  obtain ⟨x, h2, h3⟩ := stp_some (tw.ok.inside hk)
  rcases h with ⟨m, h4, h5⟩ | ⟨side, runs, i, b, h4, h5, h6⟩
  · exact ⟨.child j k m, ⟨hk, h4⟩, hk, h5⟩
  · have h7 : (W.drawn j).trace.steps[W.first e r j + k]?.map Prod.fst = some (.face side runs) := by rw [h2, ← h4, h3]; rfl
    exact ⟨.ring j k i b, ⟨hk, side, runs, h7, h5⟩, hk, side, runs, by rw [h1]; exact h7, h6⟩

theorem main_steps {x x' : ℕ} (hx : Ret (W.base - outerCut e r false) (W'.base - outerCut e r false) (outerCut e r false - innerCut e r) (2*innerCut e r) (outerCut e r true - innerCut e r) x x')
    (hb : Big e r P) : ∃ (j : Fin 3) (k : ℕ), k < count e r j ∧ x = W.first e r j + k ∧ x' = W'.first e r j + k ∧ W.drawn j = W.main ∧ W'.drawn j = W'.main := by
  have c := tw.ok.cuts
  have c' := tw.ok'.cuts
  have i₁ := hb.io₁
  have i₂ := hb.io₂
  rcases hx with ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
  · exact ⟨0, i, by simpa [count] using hi, by simp [Stage.first], by simp [Stage.first], by simp [Stage.drawn], by simp [Stage.drawn]⟩
  · exact ⟨1, i, by simpa [count] using hi, by simp [Stage.first]; omega, by simp [Stage.first]; omega, by simp [Stage.drawn], by simp [Stage.drawn]⟩

theorem inner_steps {y y' : ℕ} (hx : Ret 0 0 0 (helperInner e r) (helperOuterCut e r - helperInner e r) y y') :
    ∃ k < count e r 2, y = W.first e r 2 + k ∧ y' = W'.first e r 2 + k := by
  rcases hx with ⟨i, hi, -⟩ | ⟨i, hi, rfl, rfl⟩
  · omega
  · exact ⟨i, by simpa [count] using hi, by simp [Stage.first], by simp [Stage.first]⟩

theorem main_eq (hb : Big e r P) : ∀ x x', Ret (W.base - outerCut e r false) (W'.base - outerCut e r false) (outerCut e r false - innerCut e r) (2*innerCut e r) (outerCut e r true - innerCut e r) x x' →
    stp W'.trace x' = stp W.trace x ∧ (W.main.child x).filling = (W'.main.child x').filling := by
  intro x x' hx
  obtain ⟨j, k, hk, rfl, rfl, e1, e2⟩ := main_steps tw hx hb
  have := step_data tw hk
  rwa [e1, e2] at this

theorem inner_eq : ∀ y y', Ret 0 0 0 (helperInner e r) (helperOuterCut e r - helperInner e r) y y' →
    stp W'.run y' = stp W.run y ∧ (W.inner.child y).filling = (W'.inner.child y').filling := by
  intro x x' hx
  obtain ⟨k, hk, rfl, rfl⟩ := inner_steps tw hx
  exact step_data tw hk

theorem main_rel (hb : Big e r P) {x x' : ℕ} (hx : Ret (W.base - outerCut e r false) (W'.base - outerCut e r false) (outerCut e r false - innerCut e r) (2*innerCut e r) (outerCut e r true - innerCut e r) x x')
    {u : Flag n} {u' : Flag n'} (h : StepRel (W.main.state x) (W.main.child x) (W'.main.state x') (W'.main.child x') (stp W.trace x) u u') : Rel W W' e r P u u' := by
  obtain ⟨j, k, hk, rfl, rfl, e1, e2⟩ := main_steps tw hx hb
  refine named_rel tw hk ?_
  rw [e1, e2]; exact h

theorem inner_rel {y y' : ℕ} (hx : Ret 0 0 0 (helperInner e r) (helperOuterCut e r - helperInner e r) y y')
    {u : Flag n} {u' : Flag n'} (h : StepRel (W.inner.state y) (W.inner.child y) (W'.inner.state y') (W'.inner.child y') (stp W.run y) u u') : Rel W W' e r P u u' := by
  obtain ⟨k, hk, rfl, rfl⟩ := inner_steps tw hx
  exact named_rel tw hk h

/-- Ring triangles of the recorded chunks at the same corner. -/
theorem corner_rel (hp : e.kind = .positive) {c : Bool} {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ seamFar e P - seamNear e P) {b : Bool}
    (hl : W.corner e P c + j < (W.trace.seam W.step (W.label e)).1.length)
    (hl2 : W.corner e P c + (seamFar e P - seamNear e P + 1) ≤ (W.trace.seam W.step (W.label e)).1.length)
    (hl2' : W'.corner e P c + (seamFar e P - seamNear e P + 1) ≤ (W'.trace.seam W'.step (W'.label e)).1.length) {t : Flag n} {t' : Flag n'}
    (ht : W.Seam e (basePos (W.trace.seam W.step (W.label e)).1 (W.corner e P c + j)) b t)
    (ht' : W'.Seam e (basePos (W'.trace.seam W'.step (W'.label e)).1 (W'.corner e P c + j)) b t') : Rel W W' e r P t t' := by
  have h3 := (tw.reads.seam hp).symm.trans (tw.reads'.seam hp)
  have h4 : ((W.trace.seam W.step (W.label e)).1.drop (W.corner e P c)).take (seamFar e P - seamNear e P + 1) =
      ((W'.trace.seam W'.step (W'.label e)).1.drop (W'.corner e P c)).take (seamFar e P - seamNear e P + 1) := by
    have h5 := Option.some.inj h3
    cases c
    · exact congrArg S20.SeamChunk.runs (congrArg Prod.fst h5)
    · exact congrArg S20.SeamChunk.runs (congrArg Prod.snd h5)
  have q := fun j hj => chunk_place (j := j) h4 hj
  have q1 := q j (by omega)
  have q2 := q (seamFar e P - seamNear e P + 1) le_rfl
  have a1 := basePos_lt (l := (W.trace.seam W.step (W.label e)).1) (m := W.corner e P c) (m' := W.corner e P c + j) (by omega) (by omega)
  have a2 := basePos_lt (l := (W.trace.seam W.step (W.label e)).1) (m := W.corner e P c + j) (m' := W.corner e P c + (seamFar e P - seamNear e P + 1)) (by omega) (by omega)
  have a1' := basePos_lt (l := (W'.trace.seam W'.step (W'.label e)).1) (m := W'.corner e P c) (m' := W'.corner e P c + j) (by omega) (by omega)
  have a2' := basePos_lt (l := (W'.trace.seam W'.step (W'.label e)).1) (m := W'.corner e P c + j) (m' := W'.corner e P c + (seamFar e P - seamNear e P + 1)) (by omega) (by omega)
  refine ⟨.chunk c (basePos (W.trace.seam W.step (W.label e)).1 (W.corner e P c + j) - basePos (W.trace.seam W.step (W.label e)).1 (W.corner e P c) - 1) b, ⟨by omega, ?_⟩, by omega, ?_⟩
  · convert ht using 1; omega
  · convert ht' using 1; omega
end Steps

/-! ### The numbers of the helper -/

/-- The numbers of the runs of two helpers. -/
structure InnerNums (T T' : SegmentTrace) (o o' : ℤ) (hi ho : ℕ) (B κ d : ℤ) : Prop where
  path0 : ∀ y, hi ≤ y → y ≤ ho → T'.path y 0 + o' = T.path y 0 + o ∧ -B ≤ T.path y 0 + o
  path1 : ∀ y, hi ≤ y → y ≤ ho → T'.path y 1 - o' = T.path y 1 - o ∧ -B ≤ T.path y 1 - o
  osc : ∀ y ≤ hi, ∀ a, |T.path y a| ≤ κ
  osc' : ∀ y ≤ hi, ∀ a, |T'.path y a| ≤ κ
  off : |o| ≤ d
  off' : |o'| ≤ d
  per : 2 * B ≤ (T.perimeter : ℤ) - 1
  per' : 2 * B ≤ (T'.perimeter : ℤ) - 1

theorem inner_nums (hb : Big e r P) (hs : 0 ≤ (e.regime.separation : ℝ)*P) (hp : e.kind = .negative) (tw : Twins W W' e r P R) :
    InnerNums W.run W'.run W.offset W'.offset (helperInner e r) (helperOuterCut e r) (recordBound e P) (osc e P) (dsp e P) := by
  have h2 := hb.helper2
  have anch : ∀ {n : ℕ+} {M : ST1.Decorated n} {W : Stage M}, W.Ok e r P → W.Reads e r P R →
      R.helperOffsets 0 = W.run.path (helperInner e r) 0 + (W.offset + seamNear e P) ∧ R.helperOffsets 1 = W.run.path (helperInner e r) 1 + (seamNear e P - W.offset) := by
    intro n M W hk hr
    have D := used_data hk hb hp
    obtain ⟨δ₀, δ₁, ⟨p0, l0⟩, ⟨p1, l1⟩, a0, a1, e0, e1⟩ := hr.anchors
    simp only [hp, reduceCtorEq, ite_false] at a0 a1
    have l0' : δ₀ ≤ (seamFar e P : ℤ) := by
      have : ((δ₀.toNat : ℕ) : ℝ) ≤ (e.regime.D : ℝ)*P := by rw [show ((δ₀.toNat : ℕ) : ℝ) = ((δ₀.toNat : ℤ) : ℝ) by norm_cast, Int.toNat_of_nonneg p0.le]; exact l0
      have := Nat.le_floor this
      unfold seamFar; omega
    have l1' : δ₁ ≤ (seamFar e P : ℤ) := by
      have : ((δ₁.toNat : ℕ) : ℝ) ≤ (e.regime.D : ℝ)*P := by rw [show ((δ₁.toNat : ℕ) : ℝ) = ((δ₁.toNat : ℤ) : ℝ) by norm_cast, Int.toNat_of_nonneg p1.le]; exact l1
      have := Nat.le_floor this
      unfold seamFar; omega
    have dl := D.left
    have dr := D.right
    have q0 := (D.anchor _ _ a0).2
    have q1 := (D.anchor _ _ a1).2
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at q0 q1
    rw [e0, e1, show δ₀ = seamNear e P by omega, show δ₁ = seamNear e P by omega]
    exact ⟨rfl, rfl⟩
  obtain ⟨a0, a1⟩ := anch tw.ok tw.reads
  obtain ⟨a0', a1'⟩ := anch tw.ok' tw.reads'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h12⟩ := tw.regular
  have hh : e.hasHelper = true := by simp [PassageCase.hasHelper, hp]
  rw [ite_eq_left hh] at h12
  obtain ⟨B, hB, -, hB2, -, hB3⟩ := h12
  have eB := Option.some.inj (hB.symm.trans tw.reads.helper)
  have eB' := Option.some.inj (hB.symm.trans tw.reads'.helper)
  have mv : ∀ {n : ℕ+} {M : ST1.Decorated n} {W : Stage M}, B = W.run.block (helperInner e r) (helperOuterCut e r - helperInner e r) (helperInner e r) → ∀ y, helperInner e r ≤ y → y ≤ helperOuterCut e r → ∀ a,
      movesSum (B.moves.take (y - helperInner e r)) a = W.run.path y a - W.run.path (helperInner e r) a := by
    intro n M W h y h1 h2 a
    rw [h, P580.movesSum_take W.run (by omega) _ a, show helperInner e r + (y - helperInner e r) = y by omega]
  have hL : ∀ {z : ℤ}, |(z:ℝ)| < e.bound * P → |z| ≤ (recordBound e P : ℤ) := fun {z} hz => by
    have h1 : (e.bound:ℝ) * P ≤ (recordBound e P : ℝ) := Nat.le_ceil _
    have h2 : ((|z| : ℤ) : ℝ) < ((recordBound e P : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast h2.le
  have os : ∀ {n : ℕ+} {M : ST1.Decorated n} {W : Stage M}, W.Ok e r P → ∀ y ≤ helperInner e r, ∀ a, |W.run.path y a| ≤ osc e P := fun hk y hy a => by
    have := hk.polyCentral y a hy
    unfold osc; rw [Int.le_floor]; push_cast; exact this.le
  have of : ∀ {n : ℕ+} {M : ST1.Decorated n} {W : Stage M}, W.Ok e r P → |W.offset| ≤ dsp e P := fun hk => by
    have := hk.offset
    unfold dsp; rw [Int.le_floor]; push_cast; exact this.le
  have pe : ∀ {n : ℕ+} {M : ST1.Decorated n} {W : Stage M}, W.Ok e r P → 2 * (recordBound e P : ℤ) ≤ (W.run.perimeter : ℤ) - 1 := fun {n M W} hk => by
    have h1 := hk.polyWidth 0 (Nat.zero_le _)
    have h3 : W.run.height 0 - W.run.floor 0 = (W.run.perimeter : ℤ) - 1 := by simp [SegmentTrace.height, SegmentTrace.floor, SegmentTrace.path]
    rw [h3] at h1
    have h4 : ((2 * (recordBound e P : ℤ) : ℤ) : ℝ) < (((W.run.perimeter : ℤ) - 1 : ℤ) : ℝ) := by push_cast at h1 ⊢; linarith
    exact_mod_cast h4.le
  refine ⟨fun y h3 h4 => ?_, fun y h3 h4 => ?_, os tw.ok, os tw.ok', of tw.ok, of tw.ok', pe tw.ok, pe tw.ok'⟩
  · have m := mv eB y h3 h4 0
    have m' := mv eB' y h3 h4 0
    have b := abs_le.1 (hL ((hB3 0).1 (y - helperInner e r) (by omega)))
    exact ⟨by linarith, by linarith [b.1]⟩
  · have m := mv eB y h3 h4 1
    have m' := mv eB' y h3 h4 1
    have b := abs_le.1 (hL ((hB3 1).1 (y - helperInner e r) (by omega)))
    exact ⟨by linarith, by linarith [b.1]⟩

end CriticalFK.P1927
