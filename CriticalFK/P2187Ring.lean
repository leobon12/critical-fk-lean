import CriticalFK.P2187Jump

/-! P2187: the cuts of the rings in the limit: fractions (`Env.fracs`), slices of designated rings (`Env.slice`) and of the central ring (`Env.central`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2187
open S08 I01 P598 P1645 P2069 P2114 P2110
open P965 (innerBefore)
open P2036 (nd)

variable {Ω : Type} [MeasurableSpace Ω]

theorem endOf_cut {r : MosaicRequest} (hc : r.isChunk = true) (e : Bool) : endOf r e = P2110.cutOf r e := by
  cases r <;> first | rfl | cases hc

namespace Env
variable {x : RawSurfaceData Ω} {h : ℕ} {ω : Ω} {u : MosaicMarks} (E : Env x h ω u) {A b : S12.Address}
include E

/-- **The two cuts of a slice are fractions.** -/
theorem fracs {t t' : MosaicTime} {N : ℕ} (i1 : t.Interior u) (i2 : t'.Interior u) (c1 : t.isJumpCut = false) (c2 : t'.isJumpCut = false) (h0 : 0 ≤ mosaicTime u t) (h1 : mosaicTime u t' ≤ 1)
    (hlt : ⌊(N : ℝ) * mosaicTime u t⌋₊ < ⌊(N : ℝ) * mosaicTime u t'⌋₊) (e : Bool) :
    FracOf (mosaicTime u (if e then t' else t)) (if e then t' else t) (mosaicTime u (if e then t' else t)) ∧ mosaicTime u (if e then t' else t) ∈ Icc (0:ℝ) 1 := by
  have h2 : mosaicTime u t < mosaicTime u t' := by
    by_contra hn
    exact absurd hlt (not_lt.2 (Nat.floor_le_floor (mul_le_mul_of_nonneg_left (not_lt.1 hn) (Nat.cast_nonneg _))))
  have key : ∀ s : MosaicTime, s.Interior u → s.isJumpCut = false → 0 ≤ mosaicTime u s → mosaicTime u s ≤ 1 → FracOf (mosaicTime u s) s (mosaicTime u s) := fun s a1 a2 a3 a4 => by
    cases s with
    | start => rfl
    | stop => rfl
    | beforeJump => cases a2
    | afterJump => cases a2
    | mark lo hi k => exact ⟨rfl, a1.1.trans_lt a1.2.2.1, lt_of_le_of_ne a4 (E.one lo hi k a1.2.1)⟩
  cases e
  · exact ⟨key t i1 c1 h0 (h2.le.trans h1), h0, h2.le.trans h1⟩
  · exact ⟨key t' i2 c2 (h0.trans h2.le) h1, h0.trans h2.le, h1⟩

/-- The fraction of a cut of a request which cuts a ring. -/
theorem frac {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (hc : r.isChunk = true) (e : Bool) :
    FracOf (cutsOf (mosaicRequests h) u i e) (endOf r e) (mosaicTime u (endOf r e)) ∧ mosaicTime u (endOf r e) ∈ Icc (0:ℝ) 1 := by
  have h1 : cutsOf (mosaicRequests h) u i e = mosaicTime u (endOf r e) := by simp [cutsOf, hr]
  rw [h1]
  obtain ⟨j, hj⟩ := (E.legal.at hr).exists
  obtain ⟨-, -, -, hV⟩ := hj
  rw [P562.readMosaicPiece_request] at hV
  cases r with
  | chunk A ε t t' =>
    obtain ⟨-, a1, a2, a3, a4, a5, a6, a7, a8, -⟩ := hV
    simp only [readMosaicPiece, MosaicRequest.address] at a7 a8
    split at a7
    · exact absurd a7 (lt_irrefl _)
    · exact E.fracs a1 a2 a3 a4 a5 a6 a7 e
  | central t t' =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, -⟩ := hV
    exact E.fracs a1 a2 a3 a4 a5 a6 a7 e
  | face A ε => cases e <;> simp [endOf, FracOf, mosaicTime]
  | _ => cases hc

/-- **The cuts of the ring of a designated jump**, outside and inside. -/
theorem slice {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (hc : r.isChunk = true) (hf : P873.Follows x.primary ω r.address b) {f n s τ L} (F : Lims x h ω u i r b f n s τ L) (e : Bool) :
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ z e' s' runs, P965.jumpAt (x.primary.finite j ω) (x.primary.scale j) h u r.address i z e' → e'.step = .face s' runs →
      |((stages x h (ω,u) j).slice i e : ℝ) / x.primary.scale j - mosaicTime u (endOf r e) * L| ≤ ε ∧
      |(innerBefore (facePanel (x.primary.finite j ω).2.1 z e') ((stages x h (ω,u) j).slice i e) : ℝ) / x.primary.scale j - mosaicTime u (endOf r e) * L| ≤ ε := by
  intro ε hε
  obtain ⟨-, c0, c1⟩ := E.frac hr hc e
  set c := mosaicTime u (endOf r e) with hcdef
  obtain ⟨κ, k1, k2⟩ := F.jump
  have one : ∀ᶠ j in atTop, 1 / x.primary.scale j ≤ ε / 4 := ((tendsto_const_nhds.div_atTop E.scale).eventually_lt_const (by positivity : (0:ℝ) < ε / 4)).mono fun _ h => h.le
  filter_upwards [k2, F.face (ε/4) (by positivity), one, (E.slices (ε/4) (by positivity)).2 b, hf, E.scale.eventually_gt_atTop 0] with j ⟨k, e₀, q1, q2⟩ q3 q4 q5 q6 hP z e' s' runs q7 q8
  obtain ⟨rfl, q9⟩ := q2 z e' q7
  obtain ⟨hff, -, q10, -⟩ := q3 z e' s' runs q7 q8
  subst hff
  have r1 := slice_eq (S := stages x h (ω,u) j) hr hc (fun _ ε' h' => by
    have := k1.symm.trans h'
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at this
    subst this
    exact ⟨k, e', q1⟩) e
  rw [ring_eq (S := stages x h (ω,u) j) hr hc k1 q1, q8, ← endOf_cut hc] at r1
  change (stages x h (ω,u) j).slice i e = ⌊(runs.length : ℝ) * c⌋₊ at r1
  set o := (stages x h (ω,u) j).slice i e with ho
  have o1 : (o : ℝ) ≤ runs.length * c := by rw [r1]; exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) c0)
  have o2 : (runs.length : ℝ) * c < o + 1 := by rw [r1]; exact Nat.lt_floor_add_one _
  have o3 : o ≤ runs.length := by
    have : (o : ℝ) ≤ runs.length := o1.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) c1)
    exact_mod_cast this
  have p1 : (o : ℝ) / x.primary.scale j ≤ c * (runs.length / x.primary.scale j) := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hP]; linarith
  have p2 : c * (runs.length / x.primary.scale j) ≤ o / x.primary.scale j + 1 / x.primary.scale j := by
    rw [mul_div_assoc', ← add_div, div_le_div_iff_of_pos_right hP]; linarith
  have p3 : |c * (runs.length / x.primary.scale j) - c * L| ≤ ε / 4 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg c0]
    exact (mul_le_of_le_one_left (abs_nonneg _) c1).trans q10
  have p4 : |(o : ℝ) / x.primary.scale j - c * L| ≤ ε / 2 := by
    rw [abs_le] at p3 ⊢; constructor <;> linarith
  refine ⟨p4.trans (by linarith), ?_⟩
  have tr := q9
  rw [P1374.trace_same q6] at tr
  have p5 := q5 e' (List.mem_of_getElem? tr) s' runs q8 0 o (Nat.zero_le _) o3
  have hz := q7.1
  have he := q7.2
  rw [P1681.inner_face q8 ((step_lengths hz he).2 s' runs q8).2.2 o3]
  simp only [List.drop_zero, Nat.sub_zero, Nat.cast_zero, sub_zero] at p5
  have p6 : |((runs.take o).sum : ℝ) / x.primary.scale j - o / x.primary.scale j| ≤ ε / 4 := by
    rw [← sub_div, abs_div, abs_of_pos hP, div_le_iff₀ hP]; exact p5.le
  rw [abs_le] at p4 p6 ⊢
  constructor <;> linarith

/-- **The cuts of the central ring**, on both rims. -/
theorem central {i : ℕ} {t t' : MosaicTime} (hr : (mosaicRequests h)[i]? = some (.central t t')) (e : Bool) :
    Tendsto (fun j => ((stages x h (ω,u) j).slice i e : ℝ) / x.primary.scale j) atTop (𝓝 (mosaicTime u (if e then t' else t) * perimOf (nd (surfaceInput x ω) []))) ∧
    Tendsto (fun j => ((palmRed (x.primary.finite j ω) : ℝ) - innerBefore (centralPanel (x.primary.finite j ω)) ((stages x h (ω,u) j).slice i e)) / x.primary.scale j) atTop
      (𝓝 ((1 - mosaicTime u (if e then t' else t)) * perimOf (nd (surfaceInput x ω) [0]))) := by
  obtain ⟨-, c0, c1⟩ := E.frac hr rfl e
  change 0 ≤ mosaicTime u (if e then t' else t) at c0
  change mosaicTime u (if e then t' else t) ≤ 1 at c1
  obtain ⟨y, -, h1, h2⟩ := P1681.ring_limits E.set3.ready E.slices E.legal hr (.inl ⟨t, t', rfl⟩)
  obtain ⟨f1, f2⟩ := P873.follows_root x.primary ω
  have hb := palm_blue E.set3.ready
  obtain rfl : y = perimOf (nd (surfaceInput x ω) []) := by
    refine tendsto_nhds_unique h1 ((E.rim_lim f1).congr' (hb.mono fun j hj => ?_))
    beta_reduce
    rw [P1681.ringLen_central hr, hj.1]; simp
  have h3 := h2 true .stop zero_le_one le_rfl
  have e0 : perimOf (nd (surfaceInput x ω) []) = perimOf (nd (surfaceInput x ω) [0]) := by
    have h4 : mosaicTime u .stop = 1 := rfl
    rw [h4, mul_one] at h3
    refine tendsto_nhds_unique h3 ((E.rim_lim f2).congr' (hb.mono fun j hj => ?_))
    beta_reduce
    rw [P1681.ringNum_central hr, h4, mul_one, Nat.floor_natCast, hj.2.1, hj.2.2]; simp
  have h5 := h2 false _ c0 c1
  have h6 := h2 true _ c0 c1
  have sl : ∀ j, (stages x h (ω,u) j).slice i e = ⌊(palmBlue (x.primary.finite j ω) : ℝ) * mosaicTime u (if e then t' else t)⌋₊ := fun j => (central_ends (S := stages x h (ω,u) j) hr).2.2 e
  refine ⟨?_, ?_⟩
  · rw [mul_comm]
    refine h5.congr fun j => ?_
    rw [sl j]
    simp only [P1681.ringNum, P1681.ringLen_central hr, Bool.false_eq_true, ite_false]
  · have h7 := ((E.rim_lim f2).congr' (hb.mono fun j hj => by rw [hj.2.1])).sub h6
    rw [e0] at h7
    have h8 : perimOf (nd (surfaceInput x ω) [0]) - perimOf (nd (surfaceInput x ω) [0]) * mosaicTime u (if e then t' else t) = (1 - mosaicTime u (if e then t' else t)) * perimOf (nd (surfaceInput x ω) [0]) := by ring
    rw [h8] at h7
    refine h7.congr fun j => ?_
    rw [sl j, P1681.ringNum_central hr]
    push_cast; ring

end Env
end CriticalFK.P2187
