import CriticalFK.P1311Central
import CriticalFK.P1311Words

/-! P1189: prefixes of ring words are balanced up to `L √N`, where `N` is the length of the ring itself (`P1311` has the
area of the map in place of `N`). A stretch of a ring is read in the word of its loop, whose length is not larger. -/
noncomputable section
open Finset Real
open scoped Classical ENNReal
namespace CriticalFK.P1189
open I01 S03 S08 S48 P656 P659 P487 P1311

/-- Some prefix of a word of length `N` has a balance of size `L √N`. -/
def Loud (L : ℝ) {N : ℕ} (w : Fin N → Bool) : Prop := PreBad (L * √N) w

theorem loud_of_nonpos {L : ℝ} {N : ℕ} (w : Fin N → Bool) (h : L * √N ≤ 0) : Loud L w :=
  ⟨0, Nat.zero_le _, by rw [show pre w 0 = 0 from rfl, Int.cast_zero, abs_zero]; exact h⟩

/-- One ring word of the map, read from some start, is loud. -/
def MapLoud (L : ℝ) {n : ℕ+} (M : ST1.F n) : Prop :=
  ∃ t : ST1.Flag n, t.2 = false ∧ ∃ q, selectedCut ⟨M, (ST1.interfaceGraph (ST1.representative M).1.val (ST1.representative M).2).connectedComponentMk t, t, rfl⟩
      (bluePerimeter (ST1.representative M) ((ST1.interfaceGraph (ST1.representative M).1.val (ST1.representative M).2).connectedComponentMk t))
      (redPerimeter (ST1.representative M) ((ST1.interfaceGraph (ST1.representative M).1.val (ST1.representative M).2).connectedComponentMk t)) = some q ∧
    Loud L q.1.val

theorem kernel_loud {k l : ℕ} (hN : 0 < k + l) {L : ℝ} (hL : 0 ≤ L) :
    ENNReal.ofReal (ringKernel k l) * ringWordLaw k l {w | Loud L w.val} ≤
      ENNReal.ofReal (2 * (((k + l : ℕ) : ℝ) + 1) * exp (-(L ^ 2 / 2))) := by
  have hN' : (0 : ℝ) < ((k + l : ℕ) : ℝ) := by exact_mod_cast hN
  refine (kernel_bad hN (d := L * √((k + l : ℕ) : ℝ)) (by positivity)).trans_eq ?_
  congr 4
  rw [mul_pow, sq_sqrt hN'.le]
  field_simp

section flags
variable {n : ℕ+} {M : ST1.Decorated n}

/-- `P1311.stretch`; moreover the strip through the start has at most `m` triangles. -/
theorem stretch_short {m : ℕ} {w : Fin m → Bool} {φ} (h : Strand M m w φ) (i len : ℕ) (hl : 0 < len) (hi : i + len ≤ m) :
    ∃ t : ST1.Flag n, t.2 = false ∧ ∀ (N : ℕ) (v : Fin N → Bool) (ψ) (hN : 0 < N), Strand M N v ψ → ψ ⟨0, hN⟩ = t →
      N ≤ m ∧
      ∃ hle : len ≤ N, |∑ j : Fin len, sg (v ⟨j, by omega⟩)| = |∑ j : Fin len, sg (w ⟨i + j, by omega⟩)| := by
  have hm : 0 < m := by omega
  -- every triangle of the strip comes back after `m` steps
  have hper : ∀ q (hq : q < m), (turn M)^[m] (φ ⟨q, hq⟩) = φ ⟨q, hq⟩ := fun q hq => by
    have h1 := h.iterate 0 q (by omega)
    have h2 := h.period hm
    simp only [Nat.zero_add] at h1
    rw [h1, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, h2]
  have short : ∀ (N : ℕ) (v : Fin N → Bool) (ψ) (hN : 0 < N), Strand M N v ψ →
      (turn M)^[m] (ψ ⟨0, hN⟩) = ψ ⟨0, hN⟩ → N ≤ m := fun N v ψ hN hs h0 => by
    by_contra hc
    have h1 := hs.iterate 0 m (by omega)
    rw [h0] at h1
    have := congrArg Fin.val (hs.inj h1)
    simp only at this; omega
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
  · refine ⟨a, hb, fun N v ψ hN hs h0 => ⟨short N v ψ hN hs (by rw [h0]; exact hper _ _), ?_⟩⟩
    have hle : len ≤ N := by
      by_contra hc
      have h1 := hs.period hN
      rw [h0] at h1
      exact hne 0 N hN (by omega) h1.symm
    refine ⟨hle, congrArg abs (Finset.sum_congr rfl fun j _ => ?_)⟩
    rw [hv N v ψ hN hs j (by omega), h0, hw]
  · set b := (turn M)^[len - 1] a with hbd
    have hbp : (turn M)^[m] b = b := by
      rw [hbd, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hper]
    refine ⟨seam M b, by rw [P70.seam_bit, iterate_bit, hb]; rfl, fun N v ψ hN hs h0 => ⟨short N v ψ hN hs ?_, ?_⟩⟩
    · rw [h0]
      have := back M b m m le_rfl
      rwa [hbp, Nat.sub_self] at this
    have hle : len ≤ N := by
      by_contra hc
      have h1 := hs.period hN
      rw [h0, hbd, back M a (len - 1) N (by omega)] at h1
      exact hne (len - 1 - N) (len - 1) (by omega) (by omega) ((P70.seam_involutive M).injective h1)
    refine ⟨hle, ?_⟩
    rw [← abs_neg, ← Finset.sum_neg_distrib, Finset.sum_congr rfl fun j _ => hw j,
      ← Equiv.sum_comp Fin.revPerm fun j : Fin len => sg (letter M ((turn M)^[(j : ℕ)] a))]
    refine congrArg abs (Finset.sum_congr rfl fun j _ => ?_)
    rw [hv N v ψ hN hs j (by omega), h0, hbd, back M a (len - 1) j (by omega), letter_seam, sg_not, neg_neg]
    simp only [Fin.revPerm_apply, Fin.val_rev]
    rw [show len - 1 - (j : ℕ) = len - (j + 1) by omega]

end flags

/-- Every stretch of a strip of `m` triangles is balanced up to `L √m`, if no ring word is loud. -/
theorem stretch_quiet {n : ℕ+} {M : ST1.F n} {L : ℝ} (hL : 0 < L) (hM : ¬ MapLoud L M) {m : ℕ} (hm : 0 < m)
    {w : Fin m → Bool} {φ} (h : Strand (ST1.representative M) m w φ) (i len : ℕ) (hi : i + len ≤ m) :
    |((∑ j : Fin len, sg (w ⟨i + j, by omega⟩) : ℤ) : ℝ)| < L * √m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rcases Nat.eq_zero_or_pos len with rfl | hl
  · simpa using mul_pos hL (sqrt_pos.2 hm')
  obtain ⟨t, ht, H⟩ := stretch_short h i len hl hi
  by_contra hc
  obtain ⟨q, hq⟩ := P85.selected_exists P660.ring_law (m := ⟨M, _, t, rfl⟩) ht rfl rfl
  obtain ⟨e, he⟩ := P505.ringInOriginal_of_cut (P85.selected_spec hq)
  obtain ⟨ψ, h1, h0, h2⟩ := ring_strand he
  obtain ⟨hNm, hle, h3⟩ := H _ _ ψ h0 h1 h2
  refine hM ⟨t, ht, q, hq, len, hle, ?_⟩
  rw [pre_eq _ hle, ← Int.cast_abs, h3, Int.cast_abs]
  refine le_trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) hL.le) (not_lt.1 hc)
  exact_mod_cast hNm

/-- Slices of an exposed ring. -/
theorem face_quiet {k : ℕ} {x : FiniteSample k} {L : ℝ} (hL : 0 < L) (hM : ¬ MapLoud L x.1.1)
    {z : PeelState (ST1.representative x.1.1)} (hz : Located z.disk) {e} (he : IsPeelEvent x z e)
    {side : F14.Side} {runs : List ℕ} (hs : e.step = .face side runs) {lo hi : ℕ} (h1 : lo ≤ hi) (h2 : hi ≤ runs.length) :
    |((((runs.drop lo).take (hi - lo)).sum : ℕ) : ℝ) - ((hi : ℝ) - lo)| < L * √((runs.length + runs.sum : ℕ) : ℝ) := by
  rcases e with ⟨step, inst, C, Z⟩
  dsimp only at hs
  subst hs
  have hinj := he.1.1
  obtain ⟨-, -, -, -, hm⟩ := he
  cases inst with
  | bridge => cases hm
  | face s' degree xs co =>
    obtain ⟨-, -, ⟨h0, -, -, e, hm, -⟩, -⟩ := hm
    obtain ⟨φ, hφ⟩ := face_strand hz hinj hm
    obtain ⟨i, len, hl, hsum⟩ := slice_stretch side runs h1 h2
    have h3 := stretch_quiet hL hM (by rw [P487.run_length]; omega) hφ i len hl
    replace h3 := (congrArg (fun a : ℤ => |(a : ℝ)|) hsum).symm.trans_lt h3
    rw [P487.run_length] at h3
    rw [abs_sub_comm]
    generalize ((runs.drop lo).take (hi - lo)).sum = S at h3 ⊢
    push_cast at h3 ⊢
    exact h3

/-- `P1311.sliced_central`, from the prefixes of the word of the marked loop only. -/
theorem sliced_central_of {x : PalmSample} (hx : x.2.2.2 = false) {D : ℝ}
    (h : ∀ q, selectedCut (markedLoop x) (palmBlue x) (palmRed x) = some q →
      ∀ m ≤ palmBlue x + palmRed x, |(pre q.1.val m : ℝ)| < D) : Sliced 1 (2 * D) x none := by
  intro lo hi h1 h2
  obtain ⟨q, hq⟩ := P85.selected_exists P660.ring_law (m := markedLoop x) hx rfl rfl
  have hex := P505.ringInOriginal_of_cut (P85.selected_spec hq)
  have e : centralCount x lo hi = ((List.finRange (palmBlue x + palmRed x)).filter fun i =>
      lo ≤ trues q.1.val (i.val + 1) - 1 ∧ trues q.1.val (i.val + 1) - 1 < hi).length := by
    have e1 : centralPanel x = ⟨palmBlue x + palmRed x, palmBlue x, fun i => trues q.1.val (i.val + 1) - 1,
        fun i => crossedFlag (hex.choose.symm (.inr (i, q.1.val i))),
        fun i => (ringBase q.1 q.2.1 q.2.2 i).map (fun a => sideNumber (hex.choose.symm a)), q.1.val⟩ := by
      unfold centralPanel
      dsimp only
      rw [show selectedCut (markedLoop x) (palmBlue x) (palmRed x) = some q from hq]
      exact dite_eq_left hex
    unfold centralCount
    rw [e1]
  obtain ⟨p, r, hpr, hr, e1, e2, e3⟩ := count_place q.1.val (trues_all q.1) h1 h2
  have good : ∀ m ≤ palmBlue x + palmRed x, |(pre q.1.val m : ℝ)| < D := h q hq
  have g1 := abs_lt.1 (good p (hpr.trans hr))
  have g2 := abs_lt.1 (good r hr)
  rw [pre_trues _ (hpr.trans hr), e1] at g1
  rw [pre_trues _ hr, e2] at g2
  rw [show centralCount x lo hi = r - p from e.trans e3, Nat.cast_sub hpr, abs_lt]
  push_cast at g1 g2 ⊢
  constructor <;> linarith [g1.1, g1.2, g2.1, g2.2]

/-- Slices of the central ring: the number of its triangles with base index in `[lo, hi)`. -/
theorem central_quiet {x : PalmSample} (hx : x.2.2.2 = false) {L : ℝ} (h : ¬ MapLoud L x.2.1.1.1)
    {lo hi : ℕ} (h1 : lo ≤ hi) (h2 : hi ≤ palmBlue x) :
    |(centralCount x lo hi : ℝ) - 2 * ((hi : ℝ) - lo)| < 2 * (L * √((palmBlue x + palmRed x : ℕ) : ℝ)) := by
  by_cases hd : 0 < L * √((palmBlue x + palmRed x : ℕ) : ℝ)
  swap
  · exfalso
    obtain ⟨q, hq⟩ := P85.selected_exists P660.ring_law (m := markedLoop x) hx rfl rfl
    exact h ⟨x.2.2, hx, q, hq, loud_of_nonpos _ (not_lt.1 hd)⟩
  have key : Sliced 1 (2 * (L * √((palmBlue x + palmRed x : ℕ) : ℝ))) x none := by
    refine sliced_central_of hx ?_
    intro q hq m hm
    by_contra hc
    exact h ⟨x.2.2, hx, q, hq, m, hm, not_lt.1 hc⟩
  have := key lo hi h1 h2
  rwa [one_mul] at this

end CriticalFK.P1189
