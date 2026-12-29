import CriticalFK.P873Small

/-! P873: the explicit schedule of one caller treats every step once: pieces of `chartBlock`,
their order, and `BlockSteps`. List combinatorics at one sample; no geometry, no limits. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P873
open I01
open P872 (Cut CutsGood InteriorSeeds StepChart)

theorem find_interval {g : ℕ → ℕ} {o : ℕ} (h0 : g 0 ≤ o) : ∀ {D : ℕ}, o < g D →
    ∃ j < D, g j ≤ o ∧ o < g (j + 1)
  | 0, h => by omega
  | D + 1, h => by
    rcases Nat.lt_or_ge o (g D) with h1 | h1
    · obtain ⟨j, hj, h2⟩ := find_interval h0 h1
      exact ⟨j, by omega, h2⟩
    · exact ⟨D, by omega, h1, h⟩

theorem state_some {x : PalmSample} {n : S12.Address} {c l} (hc : mosaicCaller x n = some c)
    (hl : l ≤ (mosaicTrace x n).length) : (mosaicState x n l).isSome = true := by
  have ht : mosaicTrace x n = callerTrace x.2.1 c := by simp [mosaicTrace, hc]
  rw [ht] at hl
  rcases l with - | l
  · simp [mosaicState, hc]
  · simp [mosaicState, hc, List.getElem?_eq_getElem (show l < (callerTrace x.2.1 c).length by omega)]

theorem ringCut_cut (D i : ℕ) : (ringCut D i).isJumpCut = false := by
  unfold ringCut; split_ifs <;> rfl

section ring
variable {D : ℕ} (hD : 0 < D) {u : Seeds} (hu : InteriorSeeds u) (L : List ℕ)
include hD hu

theorem ringCut_interior (i : ℕ) : (ringCut D i).Interior (u, L) := by
  unfold ringCut
  split_ifs with h0 h1
  · trivial
  · trivial
  · obtain ⟨u0, u1⟩ := hu i
    have hD' : (0:ℚ) < 4 * D := by positivity
    have hi : (1:ℚ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
    have hlt : ((4 * i - 1 : ℚ) / (4 * D)) < (4 * i + 1 : ℚ) / (4 * D) :=
      (div_lt_div_iff_of_pos_right hD').mpr (by linarith)
    have hlt' : (((4 * i - 1 : ℚ) / (4 * D) : ℚ) : ℝ) < ((4 * i + 1 : ℚ) / (4 * D) : ℚ) := by
      exact_mod_cast hlt
    refine ⟨?_, hlt, ?_, ?_⟩
    · have : (0:ℚ) ≤ (4 * i - 1 : ℚ) / (4 * D) := div_nonneg (by linarith) hD'.le
      exact_mod_cast this
    · simp only [mosaicTime]
      nlinarith
    · simp only [mosaicTime]
      nlinarith

theorem ringCut_unit {i : ℕ} (hi : i ≤ D) : 0 ≤ mosaicTime (u, L) (ringCut D i) ∧
    mosaicTime (u, L) (ringCut D i) ≤ 1 := by
  obtain ⟨h1, h2⟩ := ringCut_time hD hi hu L
  have hD' : (0:ℝ) < 4 * D := by positivity
  constructor
  · rcases Nat.eq_zero_or_pos i with rfl | h
    · simp [ringCut, mosaicTime]
    · have : (1:ℝ) ≤ i := by exact_mod_cast h
      exact le_trans (div_nonneg (by linarith) hD'.le) h1
  · rcases hi.eq_or_lt with rfl | h
    · simp [ringCut, mosaicTime, hD.ne']
    · refine h2.trans ((div_le_one hD').mpr ?_)
      have : (i:ℝ) + 1 ≤ D := by exact_mod_cast h
      linarith

/-- Slices of a long ring are not empty. -/
theorem ringCut_strict {i R : ℕ} (hi : i < D) (hR : 8 * D ≤ R) :
    ⌊(R:ℝ) * mosaicTime (u, L) (ringCut D i)⌋₊ < ⌊(R:ℝ) * mosaicTime (u, L) (ringCut D (i + 1))⌋₊ := by
  obtain ⟨-, h1⟩ := ringCut_time hD hi.le hu L
  obtain ⟨h2, -⟩ := ringCut_time hD (Nat.succ_le_of_lt hi) hu L
  have h0 := (ringCut_unit hD hu L hi.le).1
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  have hR' : (8:ℝ) * D ≤ R := by exact_mod_cast hR
  have h3 : 1 / (2 * D) ≤ mosaicTime (u, L) (ringCut D (i + 1)) - mosaicTime (u, L) (ringCut D i) := by
    have : (4 * ((i + 1 : ℕ) : ℝ) - 1) / (4 * D) - (4 * i + 1) / (4 * D) = 1 / (2 * D) := by
      push_cast; field_simp; ring
    linarith
  have h4 : 1 ≤ (R:ℝ) * (1 / (2 * D)) := by
    rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
  have h5 := h4.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg R))
  rw [mul_sub] at h5
  have h6 := Nat.floor_add_one (mul_nonneg (Nat.cast_nonneg R) h0)
  have h7 : ⌊(R:ℝ) * mosaicTime (u, L) (ringCut D i) + 1⌋₊ ≤
      ⌊(R:ℝ) * mosaicTime (u, L) (ringCut D (i + 1))⌋₊ := Nat.floor_mono (by linarith)
  omega

theorem ringCut_mono {R i j : ℕ} (hR : 8 * D ≤ R) (hij : i ≤ j) (hj : j ≤ D) :
    ⌊(R:ℝ) * mosaicTime (u, L) (ringCut D i)⌋₊ ≤ ⌊(R:ℝ) * mosaicTime (u, L) (ringCut D j)⌋₊ := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (ringCut_strict hD hu L (by omega) hR).le
end ring

/-- A designated jump read by one of its requests. -/
theorem jump_read {x : PalmSample} {P : ℝ} {n a : S12.Address} {κ : ℚ} {D : ℕ} {u : Seeds}
    {b : Block} {f : Bool} {i j ρ l : ℕ} {r : MosaicRequest} {ev} {θ : ℕ → ℕ}
    (hs : mosaicTrace x n = requestTrace x a) (hL : b.l[i]? = some ρ)
    (hr : (jumpAt θ n κ D f)[j]? = some r) (h1 : (jumpIndices x a P κ f)[ρ]? = some l)
    (h2 : (requestTrace x a)[l]? = some ev) :
    (b.piece x P u i r).first = l ∧ (b.piece x P u i r).last = l + 1 ∧
    (b.piece x P u i r).events = [ev] ∧ (b.piece x P u i r).before = mosaicState x n l ∧
    (b.piece x P u i r).after = some ev.after ∧
    ((f = false ∧ j = 0 ∧ r = .bridge n κ) ∨
      (f = true ∧ j < D ∧ r = .chunk n κ (renTime id θ (ringCut D j)) (renTime id θ (ringCut D (j + 1))) ∧
        ∀ side runs, ev.step = .face side runs →
          (b.piece x P u i r).outerStart = ⌊(runs.length:ℝ) * mosaicTime (pull θ u, b.l) (ringCut D j)⌋₊ ∧
          (b.piece x P u i r).outerStop =
            ⌊(runs.length:ℝ) * mosaicTime (pull θ u, b.l) (ringCut D (j + 1))⌋₊)) := by
  have hj : mosaicJump x n P κ f ρ = some (l, ev) := by
    have h3 : (mosaicJumpIndices x n P κ f)[ρ]? = some l := by
      rw [← h1]; unfold mosaicJumpIndices jumpIndices; rw [hs]
    simp [mosaicJump, h3, hs, h2]
  unfold jumpAt jumpRequests at hr
  cases f
  · simp only [Bool.false_eq_true, if_false, List.map_cons, List.map_nil, renReq] at hr
    rcases j with - | j
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
      subst hr
      simp [Block.piece, readMosaicPiece, MosaicRequest.address, hL, hj]
    · simp at hr
  · simp only [if_true, List.map_map, List.getElem?_map, Option.map_eq_some_iff] at hr
    obtain ⟨k, hk, rfl⟩ := hr
    obtain ⟨hjD, hk⟩ := List.getElem?_eq_some_iff.mp hk
    simp only [List.getElem_range] at hk
    subst hk
    simp only [List.length_range] at hjD
    refine ⟨?_, ?_, ?_, ?_, ?_, Or.inr ⟨rfl, hjD, rfl, fun side runs hst => ?_⟩⟩ <;>
      simp only [Function.comp, renReq, Block.piece, readMosaicPiece, MosaicRequest.address, hL,
        Option.getD_some, hj]
    simp only [hst, mosaicTime_ren (l := b.l), and_self]

theorem separate_of_order {x : PalmSample} {p q : MosaicPiece x}
    (h : p.last ≤ q.first ∨ (p.request.isJump = true ∧ q.request.isJump = true ∧
      p.first = q.first ∧ p.outerStop ≤ q.outerStart))
    (hp : ∀ a t, p.request ≠ .terminal a t) (hc : ¬ IsCentral p.request) : p.Separate q := by
  obtain ⟨r, a, b, c, d, e, f, g⟩ := p
  obtain ⟨r', a', b', c', d', e', f', g'⟩ := q
  cases r
  case terminal m t => exact absurd rfl (hp m t)
  case central t s => exact absurd ⟨t, s, rfl⟩ hc
  all_goals
    cases r' <;> simp only [MosaicPiece.Separate, MosaicRequest.isJump, MosaicRequest.address,
      Bool.false_eq_true, false_and, and_false, or_false, true_and] at h ⊢ <;> tauto

end CriticalFK.P873
