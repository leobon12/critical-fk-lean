import CriticalFK.P466Hsam
import CriticalFK.P201FillMain

/-!
# The loops of a component which is not explored

`rev_of`: the explored layer at the stopping time is a revealed layer. `fill_rest`: in an unexplored component (label `c`) the two-valued set of the
field is the two-valued set of the field of the component. This is the filling theorem of `P201` with uniqueness.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P466
open S44 S10
open S07 (SignedRecord signedStopPast signedPast CompletedPositive)
open P201 (IsRev idx ix off cel)

/-- The two-valued set with heights `c ± 2λ`. -/
abbrev TW (U : Window) (c : ℝ) : Fld U → Layer := twoValued U c (2 * heightGap) (2 * heightGap)

variable {c : ℝ} {x y : ℂ}

theorem label_three {g : S05.Geometry} {t : ℝ≥0} {A : Layer} {n : ℕ} (h : LabelRule c x y g t A n) :
    A.label n ∈ ({c, c - 2 * heightGap, c + 2 * heightGap} : Set ℝ) := by
  by_cases hc : CompletedPositive x y g t (cell dWin A n)
  · obtain ⟨j, a, b, h1, h2, h3⟩ := hc
    rw [h.1 _ ⟨j, a, b, h1, h2, h3, rfl⟩]
    split_ifs <;> simp
  · rw [h.2 hc]; simp

/-- The layer at the stopping time is an observable of the past. -/
theorem lay_past (τ : SignedRecord → ℝ≥0) : Measurable[signedStopPast τ] fun e : SignedRecord => e.revealed (τ e) := by
  have h0 : Measurable[signedStopPast τ] (fun e : SignedRecord =>
      (τ e, fun s : ℝ≥0 => (e.geometry.full (min s (τ e)), e.revealed (min s (τ e))))) := comap_measurable _
  intro C hC
  have e : (fun e : SignedRecord => e.revealed (τ e)) ⁻¹' C =
      ⋃ n : ℕ, {e | τ e ≤ n} ∩ {e | e.revealed (min (n : ℝ≥0) (τ e)) ∈ C} := by
    ext e
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := exists_nat_ge (τ e)
      exact ⟨n, hn, by rwa [min_eq_right hn]⟩
    · rintro ⟨n, hn, h⟩; rwa [min_eq_right hn] at h
  rw [e]
  refine MeasurableSet.iUnion fun n => MeasurableSet.inter ?_ ?_
  · exact (measurable_fst.comp h0) measurableSet_Iic
  · exact ((measurable_snd.comp ((measurable_pi_apply (n : ℝ≥0)).comp (measurable_snd.comp h0)))) hC

/-- The explored layer. -/
def lay (c : ℝ) (x y : ℂ) (τ : SignedRecord → ℝ≥0) (J : Fld dWin) : Layer :=
  (signedExploration c x y J).revealed (τ (signedExploration c x y J))

theorem rev_of (hT : Q13_transport) (hd : GoodMarks x y) {τ : SignedRecord → ℝ≥0} (hτ : Measurable τ) (hL : LocalAt c x y τ)
    (hs : ∀ᵐ J ∂levelLaw c, Hs (chordField c x y J) (crit (chordField c x y J))) :
    IsRev dWin (levelLaw c) {c, c - 2 * heightGap, c + 2 * heightGap} (lay c x y τ) where
  meas := (lay_past τ).comp (past_meas hT.1 hd (hT.2.1 c x y hd).1 hτ)
  reg := by
    filter_upwards [hL.1, hs] with J h1 h2
    rw [← show geo c x y J = _ from geometry_eq c x y J hd] at h2
    exact h2.reg hd _ h1.2.1
  lab := by
    filter_upwards [hL.1] with J h1 n hn
    exact label_three (h1.2.2 n ((P201.cellIndex_iff _ _ _).2 hn))
  ident C hC φ := by
    have h := hL.2 _ (lay_past τ hC) φ
    refine h.trans ?_
    show ∫ J in lay c x y τ ⁻¹' C, _ ∂levelLaw c = _
    refine integral_congr_ae (ae_of_all _ fun J => ?_)
    show charGaussian _ (greenCov (IGBlueprint.D \ _) φ φ) = charGaussian _ (greenCov (points dWin \ _) φ φ)
    rw [ptsD]; rfl

/-- **The unexplored components.** -/
theorem fill_rest (h1 : P201.TV) {A : Fld dWin → Layer} (hA : IsRev dWin (levelLaw c) {c, c - 2 * heightGap, c + 2 * heightGap} A) :
    ∀ᵐ J ∂levelLaw c, ∀ n, idx (off dWin (A J)) n → (A J).label n = c → ∀ z ∈ cel (off dWin (A J)) n,
      (z ∈ (TW dWin c J).trace ↔ z ∈ (TW (cel (off dWin (A J)) n) c (restrictField (cel (off dWin (A J)) n) J)).trace) ∧
      layerMean dWin (TW dWin c J) z =
        layerMean (cel (off dWin (A J)) n) (TW (cel (off dWin (A J)) n) c (restrictField (cel (off dWin (A J)) n) J)) z := by
  have hg := P201.gap_pos
  have bd : Bornology.IsBounded (points dWin) := round_isJordanWindow.2
  have hP : IsProbabilityMeasure (gffLaw dWin fun _ => c) := P201.gff_prob bd c
  have i1 : 0 < 2 * heightGap := by linarith
  have i2 : 2 * heightGap ≤ 2 * heightGap + 2 * heightGap := by linarith
  set S : Set ℝ := {c, c - 2 * heightGap, c + 2 * heightGap} with hS
  have fS : S.Finite := Set.toFinite _
  have hf := P201.fill_fin h1 round_isJordanWindow (Sel := {c}) (α := 2 * heightGap) (β := 2 * heightGap) i1 i1
    i2 fS (measurableSet_singleton c) hA
  have hS' : P201.newS S {c} (2 * heightGap) (2 * heightGap) ⊆ {c - 2 * heightGap, c + 2 * heightGap} := by
    rintro s (⟨h2, h3⟩ | ⟨u, -, h3, h4⟩)
    · exact h2.resolve_left h3
    · rw [mem_singleton_iff.1 h3] at h4; exact h4
  have h2 := h1.2 dWin (P201.jordan_dir round_isJordanWindow) c (2 * heightGap) (2 * heightGap) i1 i1 i2
  have h4 := ae_of_ae_map (measurable_id.prodMk hf.meas).aemeasurable (h2.2 _ (P201.rev_tv hP bd (hf.mono hS')))
  obtain ⟨B0, hB0⟩ := fS.isBounded.exists_norm_le
  have hcg := P201.ae_cellGood bd (abs_nonneg B0) (fun s hs => (hB0 s hs).trans (le_abs_self _)) fS.measurableSet (measurableSet_singleton c)
    (P201.filler h1 dWin i1 i1 i2) hA
  filter_upwards [h4, hA.reg, hcg] with J h5 h6 h7 n hn hl z hz
  set X : P201.Rec := P201.recA dWin {c} (P201.HH (2 * heightGap) (2 * heightGap)) A J with hX
  set V := cel (off dWin (A J)) n with hV
  have hG : P201.GR dWin {c} X := ⟨h6, fun k hk hk' => (h7 k ⟨hk, hk'⟩).1⟩
  have eX : X.2 n = TW V c (restrictField V J) := by
    show P201.FF dWin {c} _ n (A J) J = _
    unfold P201.FF
    rw [ite_eq_left (show P201.SelAt dWin {c} (A J) n from ⟨hn, hl⟩), hl]; rfl
  have t1 : (P201.fillL dWin {c} X).trace = (TW dWin c J).trace := h5.1
  have eO : off dWin (TW dWin c J) = off dWin (P201.fillL dWin {c} X) := by
    ext w; show w ∈ off _ _ ↔ w ∈ off _ _; rw [P201.mem_off, P201.mem_off, t1]
  have k1 : z ∈ (TW dWin c J).trace ↔ z ∈ (TW V c (restrictField V J)).trace := by
    rw [← t1, P201.fill_cell hG hz, eX]
    exact and_iff_right hl
  refine ⟨k1, ?_⟩
  rw [P201.layerMean_eq, P201.layerMean_eq]
  have hzD : z ∈ dWin := (P201.mem_cel.1 hz).1.1
  by_cases ht : z ∈ (TW dWin c J).trace
  · rw [ite_eq_right fun h => h.2 ht, ite_eq_right fun h => h.2 (k1.1 ht)]
  · have q1 : z ∈ off dWin (TW dWin c J) := ⟨hzD, ht⟩
    have q2 : z ∈ off V (TW V c (restrictField V J)) := ⟨hz, fun h => ht (k1.2 h)⟩
    rw [ite_eq_left q1, ite_eq_left q2]
    have q3 := (P201.ix_spec q1).1
    rw [eO] at q3
    have q4 := h5.2 _ ((P201.cellIndex_iff _ _ _).2 q3)
    have q5 : (TW dWin c J).label (ix (off dWin (TW dWin c J)) z) =
        (P201.fillL dWin {c} X).label (ix (off dWin (P201.fillL dWin {c} X)) z) := by rw [eO]; exact q4.symm
    have q6 : z ∈ off dWin (P201.fillL dWin {c} X) := eO ▸ q1
    have q7 : z ∈ P201.SW dWin {c} (fun _ => True) X := P201.off_fill hG ▸ q6
    have q8 := P201.fill_label q7
    rw [← P201.off_fill hG] at q8
    have e3 : ix (off dWin X.1) z = n := (P201.mem_cel.1 hz).2.1
    rw [q5, q8, e3, eX, ite_eq_left (show X.1.label n ∈ ({c} : Set ℝ) from hl)]
    rfl

end CriticalFK.P466
