import CriticalFK.P1311Supply
import CriticalFK.P659FaceCoins
import CriticalFK.P659Chosen

/-! P1311: a stretch of an exposed ring is a prefix of the ring word of its loop, read from a suitable start.
Both words are read off the original flags by one step `turn`: cross the link, then go through the triangle. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1311
open I01 S03 S08 S48 P490 P656 P659 P84

section flags
variable {n : ℕ+} (M : ST1.Decorated n)

/-- To the next triangle of the loop. The bit of a flag decides the direction. -/
def turn (t : ST1.Flag n) : ST1.Flag n := seam M (ST1.across M.1.val 1 t)

/-- The letter of the triangle at a flag: +1 for `true`. -/
def letter (t : ST1.Flag n) : Bool := decide (t.2 = decide (t.1.1 ∉ M.2))

def sg (b : Bool) : ℤ := if b then 1 else -1

theorem sg_not (b : Bool) : sg (!b) = -sg b := by cases b <;> simp [sg]

theorem turn_back (t : ST1.Flag n) : turn M (seam M (turn M t)) = seam M t := by
  simp only [turn, P70.seam_involutive M _, P70.across_involutive _ _ _]

theorem turn_bit (t : ST1.Flag n) : (turn M t).2 = t.2 := by
  rw [turn, P70.seam_bit, P70.across_bit, Bool.not_not]

theorem iterate_bit (t : ST1.Flag n) (j : ℕ) : ((turn M)^[j] t).2 = t.2 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', turn_bit, ih]

theorem letter_seam (t : ST1.Flag n) : letter M (seam M t) = !letter M t := by
  unfold letter
  rw [P70.seam_bit, P70.seam_edge]
  cases t.2 <;> cases decide (t.1.1 ∉ M.2) <;> rfl

theorem letter_first {t : ST1.Flag n} (h : tutteNext M (.inl t) = .inl (seam M t)) : letter M t = true := by
  unfold letter
  by_contra hc
  rw [decide_eq_true_iff] at hc
  simp only [tutteNext, ite_eq_right hc] at h
  cases h

/-- Read backwards from the other link of the last triangle. -/
theorem back (t : ST1.Flag n) (m : ℕ) : ∀ j ≤ m, (turn M)^[j] (seam M ((turn M)^[m] t)) = seam M ((turn M)^[m - j] t)
  | 0, _ => rfl
  | j + 1, h => by
    rw [Function.iterate_succ_apply', back t m j (by omega), show m - j = (m - (j + 1)) + 1 by omega,
      Function.iterate_succ_apply', turn_back]

/-- A closed strip of triangles, with its letters and one link flag for each triangle. -/
structure Strand (m : ℕ) (w : Fin m → Bool) (φ : Fin m → ST1.Flag n) : Prop where
  inj : Function.Injective φ
  step : ∀ i, φ (cyclicNext i) = turn M (φ i)
  read : ∀ i, letter M (φ i) = w i

variable {M}

theorem strand_of {m : ℕ} {w : Fin m → Bool} {f : Fin m × Bool → TutteSide M} (hi : Function.Injective f)
    (hc : ∀ i b, ∃ t, f (i, b) = .inl t) (hf : ∀ i, f (cyclicNext i, false) = tutteFlip M (f (i, true)))
    (hn : ∀ i, tutteNext M (f (i, w i)) = f (i, !w i)) : ∃ φ, Strand M m w φ ∧ ∀ i, f (i, true) = .inl (φ i) := by
  choose φ hφ using fun i => hc i true
  have key : ∀ i, letter M (φ i) = w i ∧ f (i, false) = .inl (seam M (φ i)) := by
    intro i
    obtain ⟨u, hu⟩ := hc i false
    have h1 := hn i
    cases hw : w i <;> simp only [hw, Bool.not_false, Bool.not_true, hφ i, hu] at h1
    · rcases next_cases M u with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h2] at h1
      · have h3 : seam M u = φ i := Sum.inl.inj h1
        refine ⟨?_, by rw [hu, ← h3, P70.seam_involutive M]⟩
        rw [← h3, letter_seam, letter_first M h2]; rfl
      · cases h1
    · rcases next_cases M (φ i) with ⟨h2, _⟩ | ⟨h2, _⟩
      · rw [h2] at h1
        exact ⟨letter_first M h2, by rw [hu, h1]⟩
      · rw [h2] at h1; cases h1
  refine ⟨φ, ⟨fun i j h => ?_, fun i => ?_, fun i => (key i).1⟩, hφ⟩
  · have := hi ((hφ i).trans ((congrArg Sum.inl h).trans (hφ j).symm))
    exact (Prod.mk.inj this).1
  · have h1 := hf i
    rw [(key _).2, hφ i] at h1
    have h2 : seam M (φ (cyclicNext i)) = ST1.across M.1.val 1 (φ i) := Sum.inl.inj h1
    rw [turn, ← h2, P70.seam_involutive M]

theorem Strand.iterate {m : ℕ} {w : Fin m → Bool} {φ} (h : Strand M m w φ) (i : ℕ) :
    ∀ j (hj : i + j < m), φ ⟨i + j, hj⟩ = (turn M)^[j] (φ ⟨i, by omega⟩)
  | 0, _ => rfl
  | j + 1, hj => by
    rw [Function.iterate_succ_apply', ← h.iterate i j (by omega), ← h.step]
    congr 1
    ext
    simp only [cyclicNext]
    rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem Strand.period {m : ℕ} {w : Fin m → Bool} {φ} (h : Strand M m w φ) (hm : 0 < m) :
    (turn M)^[m] (φ ⟨0, hm⟩) = φ ⟨0, hm⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h1 := h.iterate 0 k (by omega)
  rw [Function.iterate_succ_apply', ← h1, ← h.step]
  congr 1
  ext
  simp [cyclicNext]

/-- **A stretch is a prefix.** For a stretch of `len` triangles of one strip there is a start with bit `false` such that every strip
which begins there has at least `len` triangles, and its first `len` letters have the same balance up to the sign. -/
theorem stretch {m : ℕ} {w : Fin m → Bool} {φ} (h : Strand M m w φ) (i len : ℕ) (hl : 0 < len) (hi : i + len ≤ m) :
    ∃ t : ST1.Flag n, t.2 = false ∧ ∀ (N : ℕ) (v : Fin N → Bool) (ψ) (hN : 0 < N), Strand M N v ψ → ψ ⟨0, hN⟩ = t →
      ∃ hle : len ≤ N, |∑ j : Fin len, sg (v ⟨j, by omega⟩)| = |∑ j : Fin len, sg (w ⟨i + j, by omega⟩)| := by
  set a := φ ⟨i, by omega⟩ with ha
  have hw : ∀ j : Fin len, sg (w ⟨i + j, by omega⟩) = sg (letter M ((turn M)^[(j : ℕ)] a)) := fun j => by
    rw [← h.read, h.iterate i j (by omega)]
  have hne : ∀ p q, p < q → q < len → (turn M)^[p] a ≠ (turn M)^[q] a := fun p q h1 h2 h3 => by
    rw [ha, ← h.iterate i p (by omega), ← h.iterate i q (by omega)] at h3
    have := congrArg Fin.val (h.inj h3)
    simp only at this; omega
  have hv : ∀ (N : ℕ) (v : Fin N → Bool) (ψ) (hN : 0 < N), Strand M N v ψ → ∀ j (hj : j < N),
      sg (v ⟨j, hj⟩) = sg (letter M ((turn M)^[j] (ψ ⟨0, hN⟩))) := fun N v ψ hN hs j hj => by
    rw [← hs.read, ← hs.iterate 0 j (by omega)]
    congr 3; ext; simp
  cases hb : a.2
  · refine ⟨a, hb, fun N v ψ hN hs h0 => ?_⟩
    have hle : len ≤ N := by
      by_contra hc
      have h1 := hs.period hN
      rw [h0] at h1
      exact hne 0 N hN (by omega) h1.symm
    refine ⟨hle, congrArg abs (Finset.sum_congr rfl fun j _ => ?_)⟩
    rw [hv N v ψ hN hs j (by omega), h0, hw]
  · refine ⟨seam M ((turn M)^[len - 1] a), by rw [P70.seam_bit, iterate_bit, hb]; rfl, fun N v ψ hN hs h0 => ?_⟩
    have hle : len ≤ N := by
      by_contra hc
      have h1 := hs.period hN
      rw [h0, back M a (len - 1) N (by omega)] at h1
      exact hne (len - 1 - N) (len - 1) (by omega) (by omega) ((P70.seam_involutive M).injective h1)
    refine ⟨hle, ?_⟩
    rw [← abs_neg, ← Finset.sum_neg_distrib, Finset.sum_congr rfl fun j _ => hw j,
      ← Equiv.sum_comp Fin.revPerm fun j : Fin len => sg (letter M ((turn M)^[(j : ℕ)] a))]
    refine congrArg abs (Finset.sum_congr rfl fun j _ => ?_)
    rw [hv N v ψ hN hs j (by omega), h0, back M a (len - 1) j (by omega), letter_seam, sg_not, neg_neg]
    simp only [Fin.revPerm_apply, Fin.val_rev]
    rw [show len - 1 - (j : ℕ) = len - (j + 1) by omega]

end flags

/-- The strip of an exposed face. -/
theorem face_strand {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)} (hz : Located z.disk)
    (hi : Function.Injective z.disk.dart) {p q : ℕ} {A : Disk p} {B : Disk q} {w : List Bool}
    {e : FaceDart A B w.length ≃ DiskDart z.disk.filling.2}
    (hm : ActiveModel z (faceFlip A B) (faceNext A B w) (faceCrossed A B) (.inl (.inr false)) e) :
    ∃ φ, Strand (ST1.representative x.1.1) w.length (fun i => w[i]) φ := by
  have hc : ∀ i b, diskCrossed z.disk.filling.2 (e (.inr (i,b))) := fun i b => (hm.2.2.1 _).1 trivial
  obtain ⟨φ, h, -⟩ := strand_of (M := ST1.representative x.1.1) (w := fun i : Fin w.length => w[i])
    (f := fun y => z.disk.dart (e (.inr y))) (fun a b h => Sum.inr_injective (e.injective (hi h)))
    (fun i b => (hz.cross _).1 (hc i b)) (fun i => by rw [← hz.flip,← hm.1]; rfl)
    (fun i => by rw [← hz.next _ (fun h => h.uncrossed (hc i (w[i]))),← hm.2.1,next_ring,ite_eq_left rfl])
  exact ⟨φ, h⟩

/-- The strip of the cut ring of a loop. -/
theorem ring_strand {n : ℕ+} {m : MarkedLoop n} {k l : ℕ} {w : RingWord k l} {D : Disk k} {E : Disk l}
    {e : TutteSide (ST1.representative m.map) ≃ RingDart D E} (h : RingInOriginal m w D E e) :
    ∃ φ, Strand (ST1.representative m.map) (k + l) w.val φ ∧ ∃ h0 : 0 < k + l, φ ⟨0, h0⟩ = m.start := by
  obtain ⟨hf, hn, hc, i, hi, h0⟩ := h
  obtain ⟨φ, h, hφ⟩ := strand_of (M := ST1.representative m.map) (w := w.val) (f := fun y => e.symm (.inr y))
    (fun a b h => Sum.inr_injective (e.symm.injective h))
    (fun i b => (hc _).2 (by rw [e.apply_symm_apply]; trivial))
    (fun i => by rw [Equiv.symm_apply_eq, hf, e.apply_symm_apply]; rfl)
    (fun i => by rw [eq_comm, Equiv.symm_apply_eq, hn, e.apply_symm_apply]; simp [ringNext])
  refine ⟨φ, h, by omega, ?_⟩
  have h1 := hφ i
  have h2 : i = ⟨0, by omega⟩ := Fin.ext hi
  rw [← h0, e.symm_apply_apply] at h1
  rw [← h2]; exact (Sum.inl.inj h1).symm

end CriticalFK.P1311
