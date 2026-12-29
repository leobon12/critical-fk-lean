import CriticalFK.P290Path
import CriticalFK.P290Comb

/-! P290, 25: the exponents of the ordered lists of pieces converge along one good sample. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P290
open CriticalFK.S41
open CriticalFK.P287 (per)
open MoT.S13V (PieceOn sumOf)
open MoT.Anc (outerImage)

/-! ## Lists -/

def occ (r : RawChain HField) : Set ℕ := {m | (r m).isSome}

/-- The exponent of a chain with all positions moved by `τ`. -/
def expoR (γ : ℝ) (t : Side) (r : RawChain HField) (fn : ℝ × S04.DiskState → ℝ) (τ : ℝ) : ℝ :=
  expo (occ r) (lab r) (fun m => len γ t (fieldAt r m)) (fun m => state γ (fieldAt r m)) fn τ

theorem before_eq (γ : ℝ) (t : Side) (r : RawChain HField) (m : ℕ) :
    before (occ r) (lab r) (fun m => len γ t (fieldAt r m)) m = chainStart γ r t m := by
  unfold before chainStart
  refine tsum_congr fun j => ?_
  by_cases h : (r j).isSome ∧ lab r j < lab r m
  · rw [ite_eq_left (show j ∈ occ r ∧ _ from h), ite_eq_left h]
  · rw [ite_eq_right (show ¬ (j ∈ occ r ∧ _) from h), ite_eq_right h]

theorem laplace_expo (γ : ℝ) (t : Side) (g : BeadTest) (r : RawChain HField) : laplace γ t g r = Real.exp (-expoR γ t r g.fn 0) := by
  unfold laplace expoR expo
  congr 2
  refine tsum_congr fun m => ?_
  cases h : r m with
  | none => rw [ite_eq_right (by simp [occ, h])]; rfl
  | some p =>
    have e : fieldAt r m = p.2 := by rw [P285.fieldAt_eq, h]; rfl
    rw [ite_eq_left (show m ∈ occ r by simp [occ, h])]
    show g.fn (_, state γ p.2) = g.fn (_ + 0, state γ (fieldAt r m))
    rw [e, add_zero, before_eq]

theorem chainLen_occ (γ : ℝ) (t : Side) (r : RawChain HField) : chainLen γ t r = ∑' m, if m ∈ occ r then len γ t (fieldAt r m) else 0 := by
  refine tsum_congr fun m => ?_
  rw [P285.fieldAt_eq]
  cases h : r m with
  | none => rw [ite_eq_right (by simp [occ, h])]; rfl
  | some p => rw [ite_eq_left (show m ∈ occ r by simp [occ, h])]; rfl

theorem state_mass {γ : ℝ} {M : NSet γ} {h : HField} (hh : h ∈ M.N) : ((state γ h).2.2 : Measure ℂ).real univ = (per γ h).toReal := by
  have g := M.reg _ hh
  have g' := (M.reg _ (canon_mem M hh)).2
  have e : P283.disc γ (canon γ h) univ = per γ h := by
    rw [P283.disc_univ, P285.lenM_univ, canon_eq_dil, len_dil g.1 (P285.med_pos g.2), len_dil g.1 (P285.med_pos g.2)]; rfl
  rw [state_len, Measure.real, P283.coe_fv, e]
  rw [e]; exact ENNReal.add_lt_top.2 ⟨(g.2 _).2, (g.2 _).2⟩

/-- A list of the pieces of one cut on the side `s`. -/
abbrev LOf (γ : ℝ) (s : Side) (p : Cut) (d : CutData) : Prop := d.Of γ half (walls (sideOf s)) p.raw

theorem LOf.entry {γ : ℝ} {s : Side} {p : Cut} {d : CutData} (hd : LOf γ s p d) {m : ℕ} (hm : m ∈ occ d.out) :
    PieceOn p.2 s (d.piece m) ∧ fieldAt d.out m = fd γ p.1 (d.piece m) ∧ d.idx m = 0 := by
  obtain ⟨⟨l, g⟩, hg⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨l', h', c', e1, e2, e3⟩ := hd.1 m l g hg
  obtain ⟨a, -, eh, ec⟩ := P291.raw_some e1
  rw [ec] at e2
  rw [eh] at e3
  refine ⟨e2, ?_, a⟩
  rw [P285.fieldAt_eq, hg]; exact e3

theorem LOf.ord {γ : ℝ} {s : Side} {p : Cut} {d : CutData} (hd : LOf γ s p d) {m m' : ℕ} (hm : m ∈ occ d.out) (hm' : m' ∈ occ d.out) :
    lab d.out m < lab d.out m' ↔ (d.piece m).a .left < (d.piece m').a .left := by
  rw [hd.2.2.2 m m' hm hm', (hd.entry hm).2.2, (hd.entry hm').2.2]
  simp

theorem LOf.inj {γ : ℝ} {s : Side} {p : Cut} {d : CutData} (hd : LOf γ s p d) {m m' : ℕ} (hm : m ∈ occ d.out) (hm' : m' ∈ occ d.out)
    (hU : (d.piece m).U = (d.piece m').U) : m = m' :=
  hd.2.1 m m' hm hm' ((hd.entry hm).2.2.trans (hd.entry hm').2.2.symm) hU

theorem LOf.all {γ : ℝ} {s : Side} {p : Cut} {d : CutData} (hd : LOf γ s p d) {q : Piece} (hq : PieceOn p.2 s q) : ∃ m ∈ occ d.out, (d.piece m).U = q.U := by
  obtain ⟨m, hm, -, hU⟩ := hd.2.2.1 0 _ _ _ (P291.raw_zero p) q hq
  exact ⟨m, hm, hU⟩

theorem LOf.side_eq {γ : ℝ} {s : Side} {p : Cut} {d : CutData} (hc : Good p.2) (hd : LOf γ s p d) : p.side γ s = plainBeads γ d.out :=
  (exists_list hc γ p.1 s).2 d hd

/-- The sum of `wt` over the pieces. -/
theorem LOf.sum_wt {γ : ℝ} {M : NSet γ} {s : Side} {p : Cut} {d : CutData} (hc : Good p.2) (hd : LOf γ s p d)
    (hN : ∀ q, PieceOn p.2 s q → fd γ p.1 q ∈ M.N) :
    sumOf (wtB M) (p.side γ s) = ∑' m, if m ∈ occ d.out then wt (per γ (fieldAt d.out m)) else 0 := by
  rw [hd.side_eq hc, S13V.sumOf_beads]
  refine tsum_congr fun m => ?_
  by_cases hm : m ∈ occ d.out
  · have h1 : fieldAt d.out m ∈ M.N := by rw [(hd.entry hm).2.1]; exact hN _ (hd.entry hm).1
    rw [ite_eq_left hm, ite_eq_left (show (d.out m).isSome from hm)]
    unfold wtB; rw [lenB_of M _ h1, lenB_of M _ h1]; rfl
  · rw [ite_eq_right hm, ite_eq_right (show ¬ (d.out m).isSome from hm)]

/-! ## Two pieces -/

variable {γ : ℕ → ℝ} {M : ∀ n, NSet (γ n)} {M₂ : NSet 2} {p : ℕ → Cut} {p₀ : Cut}

/-- Different limit pieces have different approximations. -/
theorem Close.ne (S : Smpl γ M M₂ p p₀) {s : Side} {q q' : Piece} {Q Q' : ℕ → Piece} (hq : PieceOn p₀.2 s q) (hq' : PieceOn p₀.2 s q')
    (C : Close γ p p₀ s q Q) (C' : Close γ p p₀ s q' Q') (hU : q.U ≠ q'.U) : ∀ᶠ n in atTop, (Q n).U ≠ (Q' n).U := by
  by_contra hcon
  obtain ⟨R, R1, R2⟩ := C.med
  obtain ⟨R', R1', R2'⟩ := C'.med
  have hf := (not_eventually.1 hcon).and_eventually ((C.piece.and C'.piece).and (R2.and R2'))
  obtain ⟨φ, hφ, h⟩ := extraction_of_frequently_atTop hf
  have R0 : 0 < R := one_pos.trans_le R1
  have R0' : 0 < R' := one_pos.trans_le R1'
  -- the ratio of the charts
  have h1 : ∀ m, ∃ a : ℝ, a ∈ Icc (R'⁻¹ * R⁻¹) (R' * R) ∧ ∀ z ∈ H, localCoord (Q (φ m)).F z = localCoord (Q' (φ m)).F (a * z) := fun m => by
    obtain ⟨hU', ⟨hp, hp'⟩, r, r'⟩ := h m
    obtain ⟨a, ha, h2, h3⟩ := dom_dil (S.out (φ m)).good hp hp' (not_not.1 hU')
    refine ⟨a, ?_, h2⟩
    have g' := (M (φ m)).reg _ (S.inN _ s _ hp')
    have e : medianRadius (γ (φ m)) (fd (γ (φ m)) (p (φ m)).1 (Q (φ m))) = a⁻¹ * medianRadius (γ (φ m)) (fd (γ (φ m)) (p (φ m)).1 (Q' (φ m))) := by
      rw [h3]; exact P282.median_dil g'.1 ha
    rw [e] at r
    set x := medianRadius (γ (φ m)) (fd (γ (φ m)) (p (φ m)).1 (Q' (φ m))) with hx
    have x0 : 0 < x := P285.med_pos g'.2
    have e1 : a = x * (a⁻¹ * x)⁻¹ := by field_simp
    have y0 : 0 < a⁻¹ * x := mul_pos (inv_pos.2 ha) x0
    have b1 : R⁻¹ ≤ (a⁻¹ * x)⁻¹ := inv_anti₀ y0 r.2
    have b2 : (a⁻¹ * x)⁻¹ ≤ R := by have := inv_anti₀ (inv_pos.2 R0) r.1; rwa [inv_inv] at this
    rw [e1]
    exact ⟨mul_le_mul r'.1 b1 (inv_pos.2 R0).le x0.le, mul_le_mul r'.2 b2 (inv_pos.2 y0).le R0'.le⟩
  choose a ha ha' using h1
  obtain ⟨b, hb, χ, hχ, hl⟩ := isCompact_Icc.tendsto_subseq ha
  have b0 : 0 < b := (mul_pos (inv_pos.2 R0') (inv_pos.2 R0)).trans_le hb.1
  have hi : Tendsto (fun m => φ (χ m)) atTop atTop := (hφ.comp hχ).tendsto_atTop
  have hI : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  have hbI : (b : ℂ) * Complex.I ∈ H := by show 0 < ((b : ℂ) * Complex.I).im; simp [b0]
  have t1 : Tendsto (fun m => localCoord (Q (φ (χ m))).F Complex.I) atTop (𝓝 (localCoord q.F Complex.I)) := (C.chart.tendsto_at hI).comp hi
  have hO : IsOpen H := hWin.isOpen
  have t2 : Tendsto (fun m => localCoord (Q' (φ (χ m))).F ((a (χ m) : ℂ) * Complex.I)) atTop (𝓝 (localCoord q'.F (b * Complex.I))) := by
    have h5 : Tendsto (fun m => (a (χ m) : ℂ) * Complex.I) atTop (𝓝 ((b : ℂ) * Complex.I)) := ((Complex.continuous_ofReal.tendsto _).comp hl).mul_const _
    have h6 : TendstoLocallyUniformlyOn (fun m => localCoord (Q' (φ (χ m))).F) (localCoord q'.F) atTop H := fun u hu x hx => by
      obtain ⟨t, ht, h⟩ := C'.chart u hu x hx
      exact ⟨t, ht, hi.eventually h⟩
    refine h6.tendsto_comp (((fd_conf hq').diff.continuousOn) _ hbI) hbI (tendsto_nhdsWithin_iff.2 ⟨h5, h5.eventually (hO.mem_nhds hbI)⟩)
  have e : localCoord q.F Complex.I = localCoord q'.F (b * Complex.I) := tendsto_nhds_unique t1 (t2.congr fun m => (ha' (χ m) _ hI).symm)
  exact hU (same_dom S.good₀ hq hq' (chart_mem hq hI) (by rw [e]; exact chart_mem hq' hbI)).2

/-- The order is kept. -/
theorem Close.ord (S : Smpl γ M M₂ p p₀) {s : Side} {q q' : Piece} {Q Q' : ℕ → Piece} (hq : PieceOn p₀.2 s q) (hq' : PieceOn p₀.2 s q')
    (C : Close γ p p₀ s q Q) (C' : Close γ p p₀ s q' Q') (hU : q.U ≠ q'.U) :
    ∀ᶠ n in atTop, (q.a .left < q'.a .left ↔ (Q n).a .left < (Q' n).a .left) := by
  obtain ⟨v, v₀, h1, h2, h3⟩ := C.outer
  obtain ⟨w, w₀, k1, k2, k3⟩ := C'.outer
  have hne : v₀ ≠ w₀ := fun h => disjoint_left.1 (S13P1.outer_disjoint S.good₀ hq hq' hU) h1 (h ▸ k1)
  have hne' : s.sign * v₀ ≠ s.sign * w₀ := fun h => hne (mul_left_cancel₀ (P291.sgn_ne s) h)
  have h3' := h3.const_mul s.sign
  have k3' := k3.const_mul s.sign
  have key : ∀ᶠ n in atTop, (s.sign * v₀ < s.sign * w₀ ↔ s.sign * v n < s.sign * w n) := by
    rcases lt_or_gt_of_ne hne' with h | h
    · exact (h3'.eventually_lt k3' h).mono fun n hn => iff_of_true h hn
    · exact (k3'.eventually_lt h3' h).mono fun n hn => iff_of_false (not_lt.2 h.le) (not_lt.2 hn.le)
  filter_upwards [C.piece, C'.piece, h2, k2, key, C.ne S hq hq' C' hU] with n a b a' b' e hn
  rw [ord_out S.good₀ hq hq' hU h1 k1, ord_out (S.out n).good a b hn a' b', e]

end CriticalFK.P290
