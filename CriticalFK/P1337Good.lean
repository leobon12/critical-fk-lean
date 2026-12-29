import CriticalFK.P1337Frame
import CriticalFK.P881Base

/-! P1337: affine expressions without target marks; lengths along a history; the step of a bridge. -/
noncomputable section
open Set MeasureTheory Filter Topology CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P1337
open I01 S08 P965 P1645 P872
open P881 (val disc outerTotal innerTotal Expr Op run lens)

section algebra
variable {c : FiniteChartCode}

/-- Affine, without target marks. -/
def Good (c : FiniteChartCode) (F : IntVec c.key.schema.first.length → IntVec c.key.schema.chunks → ℤ) : Prop :=
  ∃ e : Expr c, (∀ Y E, e.eval Y E = F Y E) ∧
    ∀ (i : Fin c.key.schema.first.length) (b n : ℕ), c.key.schema.first[i] = .freshMark b (n + 1) → e.compile.first (Pi.single i 1) = 0

theorem Good.const (n : ℤ) : Good c fun _ _ => n := ⟨.unit n, fun _ _ => rfl, fun _ _ _ _ => by simp [S12.SlotExpression.compile]⟩
theorem Good.add {F G} (hF : Good c F) (hG : Good c G) : Good c fun Y E => F Y E + G Y E := by
  obtain ⟨e, he, h⟩ := hF
  obtain ⟨g, hg, h'⟩ := hG
  exact ⟨.add e g, fun Y E => by simp only [S12.SlotExpression.eval, he, hg], fun i b n hi => by
    simp [S12.SlotExpression.compile, h i b n hi, h' i b n hi]⟩
theorem Good.neg {F} (hF : Good c F) : Good c fun Y E => -F Y E := by
  obtain ⟨e, he, h⟩ := hF
  exact ⟨.neg e, fun Y E => by simp only [S12.SlotExpression.eval, he], fun i b n hi => by simp [S12.SlotExpression.compile, h i b n hi]⟩
theorem Good.sub {F G} (hF : Good c F) (hG : Good c G) : Good c fun Y E => F Y E - G Y E := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg
theorem Good.sum {ι : Type} (T : Finset ι) {F : ι → _ → _ → ℤ} (h : ∀ i, Good c (F i)) : Good c fun Y E => ∑ i ∈ T, F i Y E := by
  induction T using Finset.induction_on with
  | empty => simpa using Good.const (c := c) 0
  | insert a T ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih

/-- Every coordinate which is not a target mark. -/
theorem Good.val {k : S12.CoordinateKey} (hk : ∀ b n, k ≠ .freshMark b n) : Good c fun Y _ => val c Y k := by
  unfold P881.val
  split
  · next h =>
    refine ⟨.first _, fun _ _ => rfl, fun i b n hi => ?_⟩
    have hne : i ≠ ⟨c.key.schema.first.idxOf k, List.idxOf_lt_length_iff.mpr h⟩ := by
      rintro rfl
      exact hk b _ ((List.getElem_idxOf (List.idxOf_lt_length_iff.mpr h)).symm.trans hi)
    simp [S12.SlotExpression.compile, hne.symm]
  · exact Good.const 0
theorem Good.disc (r : ℕ) : Good c fun _ E => disc c E r := by
  unfold P881.disc
  split
  · exact ⟨.discrepancy _, fun _ _ => rfl, fun _ _ _ _ => by simp [S12.SlotExpression.compile]⟩
  · exact Good.const 0
theorem Good.outer (R i) : Good c fun Y _ => outerTotal c R Y i := Good.sum _ fun _ => Good.val (by simp)
theorem Good.size (R) (k : P881.Source) : Good c fun Y E => k.size c R Y E := by
  cases k with
  | bridge i => exact Good.val (by simp)
  | outer i => exact Good.outer R i
  | inner i => exact Good.sum _ fun _ => (Good.val (by simp)).add (Good.disc _)

/-- The lengths are the lengths at birth plus changes. -/
theorem run_add (R : ℕ → Finset ℕ) (Y) (ops : List Op) (v : ℤ × ℤ) (n : ℕ) : run c R Y ops v n = v + run c R Y ops 0 n := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    simp only [run]
    cases ops[n]? with
    | none => exact ih
    | some o =>
      dsimp only
      rw [ih]
      rcases o with i | ⟨i, _ | _⟩ | ⟨i, _ | _⟩ <;> simp only [Op.step, P881.shift] <;> ext <;> simp <;> ring

theorem Good.run (R : ℕ → Finset ℕ) (ops : List Op) (n : ℕ) :
    Good c (fun Y _ => (run c R Y ops 0 n).1) ∧ Good c fun Y _ => (P881.run c R Y ops 0 n).2 := by
  induction n with
  | zero => exact ⟨Good.const 0, Good.const 0⟩
  | succ n ih =>
    simp only [P881.run]
    cases ops[n]? with
    | none => exact ih
    | some o =>
      rcases o with i | ⟨i, _ | _⟩ | ⟨i, _ | _⟩
      · exact ⟨ih.1.add (Good.val (by simp)), ih.2.add (Good.val (by simp))⟩
      · exact ⟨ih.1.add ((Good.val (by simp)).neg.sub (Good.const 2)), ih.2⟩
      · exact ⟨ih.1, ih.2.add ((Good.val (by simp)).neg.sub (Good.const 2))⟩
      · exact ⟨ih.1.add ((Good.outer _ _).sub (Good.const 2)), ih.2⟩
      · exact ⟨ih.1, ih.2.add ((Good.outer _ _).sub (Good.const 2))⟩
end algebra

section finite
variable {x : PalmSample} {n : S12.Address}

theorem lens_side (l : ℕ) : lens (mosaicState x n l) = ((sideLen x n l .left : ℤ), (sideLen x n l .right : ℤ)) := by
  unfold P881.lens sideLen
  cases mosaicState x n l <;> rfl

/-- A bridge eats slots of its own side. -/
theorem bridge_lens {l : ℕ} {z e s k} (hz : mosaicState x n l = some z) (he : (mosaicTrace x n)[l]? = some e) (hs : e.step = .bridge s k) :
    sideLen x n (l + 1) s < sideLen x n l s := by
  obtain ⟨c, hc⟩ : ∃ c, mosaicCaller x n = some c := by
    obtain ⟨c, hc, -⟩ := Option.bind_eq_some_iff.mp hz
    exact ⟨c, hc⟩
  obtain ⟨z', hz', hv, -, -, h1⟩ := step_data hc he
  cases hz.symm.trans hz'
  obtain ⟨-, -, -, hl, -⟩ := hv
  have e1 : sideLen x n (l + 1) s = e.after.frame.lengths.get s := by simp only [sideLen, h1]; cases s <;> rfl
  have e2 : sideLen x n l s = z.frame.lengths.get s := by simp only [sideLen, hz]; cases s <;> rfl
  rw [hs] at hl
  simp only [lengthStep] at hl
  split_ifs at hl with h3
  rw [e1, e2, ← Option.some.inj hl]
  cases s <;> simp only [SideLengths.get, SideLengths.set] at h3 ⊢ <;> omega

theorem rim_sides {c u} (hc : mosaicCaller x n = some c) (hu : c.target x.2.1 = some u) :
    rimLen x n = sideLen x n 0 .left + sideLen x n 0 .right + 2 := by
  have K := P964.clear_mosaic n hc
  obtain ⟨-, -, h3, -, -, -⟩ := first_frame hc hu
  exact (rim_facts hc ⟨K.inj, fun t ht => ((K.el t).1 ht).2, .inl (by rw [← P656.boundary_length]; exact h3)⟩ (by rw [hu]; rfl)).1
end finite

end CriticalFK.P1337
