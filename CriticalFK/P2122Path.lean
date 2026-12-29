import CriticalFK.P2122Limit
import CriticalFK.P1693Index
import CriticalFK.P1645Finite
import CriticalFK.P1567Path

/-! P2122: the word of a window of steps, and its running infimum. -/
noncomputable section
open Set Filter Topology
open scoped Classical NNReal
namespace CriticalFK.P2122
open I01 S08 P965 P656 P1192 F14

variable {x : PalmSample} {n : S12.Address}

/-- One step changes the length of its own side only. -/
theorem len_step {l : ℕ} {z e} (hz : mosaicState x n l = some z) (he : (mosaicTrace x n)[l]? = some e) (σ : Side) :
    (sideLen x n (l+1) σ : ℤ) = sideLen x n l σ + if e.step.side = σ then e.step.increment else 0 := by
  obtain ⟨c,hc⟩ : ∃ c, mosaicCaller x n = some c := by
    obtain ⟨c,hc,-⟩ := Option.bind_eq_some_iff.mp hz
    exact ⟨c,hc⟩
  obtain ⟨z',hz',hv,-,-,h1⟩ := P872.step_data hc he
  cases hz.symm.trans hz'
  obtain ⟨-,-,-,hl,-⟩ := hv
  have e1 : ∀ s, sideLen x n (l + 1) s = e.after.frame.lengths.get s := fun s => by simp only [sideLen, h1]; cases s <;> rfl
  have e2 : ∀ s, sideLen x n l s = z.frame.lengths.get s := fun s => by simp only [sideLen, hz]; cases s <;> rfl
  rw [e1, e2]
  cases hs : e.step with
  | bridge s k =>
    rw [hs] at hl
    simp only [lengthStep] at hl
    split_ifs at hl with h3
    have h4 := Option.some.inj hl
    rw [← h4]
    cases s <;> cases σ <;> simp [SideLengths.get, SideLengths.set, Step.side, Step.increment] at h3 ⊢ <;> omega
  | face s runs =>
    rw [hs] at hl
    simp only [lengthStep] at hl
    split_ifs at hl with h3
    have h4 := Option.some.inj hl
    rw [← h4]
    cases s <;> cases σ <;> simp [SideLengths.get, SideLengths.set, Step.side, Step.increment] at h3 ⊢ <;> omega

/-- The moves of the steps l, ..., r-1. -/
def word (x : PalmSample) (n : S12.Address) (l r : ℕ) : List RawMove :=
  (((mosaicTrace x n).drop l).take (r-l)).map fun e => forgetStep e.step

/-- The change of one side after k moves. -/
def rise (W : List RawMove) (σ : Side) (k : ℕ) : ℤ := ((W.take k).map fun z => if z.1 = σ then z.2 else 0).sum

theorem len_word (hd : ∃ c, mosaicCaller x n = some c) {l r : ℕ} (hr : r ≤ (mosaicTrace x n).length) (σ : Side) :
    ∀ k, l + k ≤ r → (sideLen x n (l+k) σ : ℤ) = sideLen x n l σ + rise (word x n l r) σ k := by
  intro k
  induction k with
  | zero => intro _; simp [rise]
  | succ k ih =>
    intro hk
    have hlt : l + k < (mosaicTrace x n).length := by omega
    have he := List.getElem?_eq_getElem hlt
    obtain ⟨c,hc⟩ := hd
    obtain ⟨z,hz,-⟩ := P872.step_data hc he
    have hW : (word x n l r)[k]? = some (forgetStep (mosaicTrace x n)[l+k].step) := by
      simp only [word, List.getElem?_map]
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, he]; rfl
    rw [← Nat.add_assoc, len_step hz he, ih (by omega)]
    have : rise (word x n l r) σ (k+1) = rise (word x n l r) σ k + if (mosaicTrace x n)[l+k].step.side = σ then (mosaicTrace x n)[l+k].step.increment else 0 := by
      unfold rise
      rw [List.take_add_one, hW]
      simp [forgetStep]
    rw [this]; ring

def num : Side → Fin 2 | .left => 0 | .right => 1

theorem path_apply {P : ℝ} (hP : 1 < P) (W : List RawMove) (σ : Side) (t : ℝ≥0) :
    stepWordPath P W t (num σ) = (rise W σ ⌊t / P163.clockMesh P⌋₊ : ℝ) / P := by
  have h : 0 < Real.toNNReal (1 / F05.peelingTime P) := P163.clockMesh_pos hP
  unfold stepWordPath GMCTilings.stepPath rise
  rw [dite_eq_left h]
  cases σ <;> rfl

/-- **The infimum of the path of a word is the loss.** -/
theorem word_inf {P : ℝ} (hP : 1 < P) (hd : ∃ c, mosaicCaller x n = some c) {l r : ℕ} (hlr : l ≤ r) (hr : r ≤ (mosaicTrace x n).length) (σ : Side) :
    BddBelow (range fun t => stepWordPath P (word x n l r) t (num σ)) ∧
      (⨅ t, stepWordPath P (word x n l r) t (num σ)) = - ((loss x n l r σ : ℝ) / P) := by
  have hP0 : 0 < P := by linarith
  have hm := P163.clockMesh_pos hP
  have hL : (word x n l r).length = r - l := by simp [word]; omega
  have hlow := (low_le (x := x) (n := n) l r hlr σ).1
  have hloss : ((loss x n l r σ : ℕ) : ℤ) = sideLen x n l σ - low x n l r σ := by unfold loss; omega
  have big : ∀ k, r - l ≤ k → rise (word x n l r) σ k = rise (word x n l r) σ (r-l) := fun k hk => by
    unfold rise; rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
  have lower : ∀ k, -((loss x n l r σ : ℕ) : ℤ) ≤ rise (word x n l r) σ k := by
    have : ∀ k ≤ r - l, -((loss x n l r σ : ℕ) : ℤ) ≤ rise (word x n l r) σ k := fun k hk => by
      have h1 := len_word (l := l) (r := r) hd hr σ k (by omega)
      have h2 : low x n l r σ ≤ sideLen x n (l+k) σ := Nat.sInf_le ⟨l+k,by omega,by omega,rfl⟩
      omega
    intro k
    rcases le_total k (r-l) with hk | hk
    · exact this k hk
    · rw [big k hk]; exact this _ le_rfl
  have lowR : ∀ t, - ((loss x n l r σ : ℝ) / P) ≤ stepWordPath P (word x n l r) t (num σ) := fun t => by
    rw [path_apply hP, ← neg_div]
    gcongr
    exact_mod_cast lower _
  have hb : BddBelow (range fun t => stepWordPath P (word x n l r) t (num σ)) := ⟨_,by rintro _ ⟨t,rfl⟩; exact lowR t⟩
  refine ⟨hb,le_antisymm ?_ (le_ciInf lowR)⟩
  obtain ⟨i,h1,h2,h3⟩ := Nat.sInf_mem (s := {k | ∃ i, l ≤ i ∧ i ≤ r ∧ k = sideLen x n i σ}) ⟨_,l,le_rfl,hlr,rfl⟩
  have h3' : low x n l r σ = sideLen x n i σ := h3
  refine (ciInf_le hb (((i-l : ℕ) : ℝ≥0) * P163.clockMesh P)).trans (le_of_eq ?_)
  rw [path_apply hP, mul_div_cancel_right₀ _ hm.ne', Nat.floor_natCast, ← neg_div]
  congr 1
  have h4 := len_word (l := l) (r := r) hd hr σ (i-l) (by omega)
  rw [Nat.add_sub_cancel' h1] at h4
  exact_mod_cast (show rise (word x n l r) σ (i-l) = -((loss x n l r σ : ℕ) : ℤ) by omega)

/-- The path of a word stops with the word. -/
theorem word_stop {P : ℝ} (hP : 1 < P) (W : List RawMove) {N : ℝ≥0} (hN : (W.length : ℝ) / F05.peelingTime P ≤ N) {t : ℝ≥0} (ht : N ≤ t) :
    stepWordPath P W t = stepWordPath P W N := by
  have hm := P163.clockMesh_pos hP
  have hT := P163.clock_pos hP
  have hmT : (P163.clockMesh P : ℝ) = 1 / F05.peelingTime P := Real.coe_toNNReal _ (by positivity)
  have key : ∀ u, N ≤ u → W.length ≤ ⌊u / P163.clockMesh P⌋₊ := fun u hu => by
    refine Nat.le_floor ((le_div_iff₀ hm).2 ?_)
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [hmT, mul_one_div]
    exact hN.trans (by exact_mod_cast hu)
  have : ∀ u, N ≤ u → ∀ σ, stepWordPath P W u (num σ) = (rise W σ W.length : ℝ) / P := fun u hu σ => by
    rw [path_apply hP]; unfold rise
    rw [List.take_of_length_le (key u hu), List.take_length]
  ext k
  fin_cases k
  · exact (this t ht .left).trans (this N le_rfl .left).symm
  · exact (this t ht .right).trans (this N le_rfl .right).symm

end CriticalFK.P2122
