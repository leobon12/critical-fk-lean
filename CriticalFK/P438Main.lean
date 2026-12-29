import CriticalFK.P438Weld
import CriticalFK.S41StatementsFirst
import CriticalFK.S41StatementsSecond
import CriticalFK.P438Law
import CriticalFK.P438Finite

/-! P438: `S41.U4_weldable`. The length of the whole curve is finite by the identities of the cuts (`S41.Q6_law`, `S41.SecondCut`); the rest from the matching. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.S13V
open scoped ENNReal NNReal Classical

namespace CriticalFK.P438
open CriticalFK.S41

variable {p : Cut} {d : Side → CutData}

/-- The ordered chain of a good cut is read from any list. -/
theorem side_list (H : CutOK p) (hd : S41.IsCut 2 p.raw d) (s : Side) : Cut.side 2 s p = plainBeads 2 (d s).out :=
  (S13C0.sector_chain (γ := 2) (r := p.raw) (S13C0.labelled_single _) (sideOf s) fun i l h c e => by
    obtain ⟨-, e'⟩ := S13C0.single_eq e
    obtain ⟨-, rfl⟩ := Prod.mk.inj e'
    exact S13C0.goodWalls_chord (c := fun _ => p.2) H.chord.1 (S13C1.outwards H.chord) _).2 _ (hd s)

/-- The bank on the curve of a listed piece has the same length in all dilated charts. -/
theorem piece_same (H : CutOK p) (hd : S41.IsCut 2 p.raw d) (s : Side) {m : ℕ} (hm : ((d s).out m).isSome) {a : ℝ} (ha : 0 < a) :
    len 2 s.opp (chg 2 hWin (mulChart (a : ℂ)) (fieldAt (d s).out m)) = len 2 s.opp (fieldAt (d s).out m) := by
  have hs : s.opp ≠ s := by cases s <;> simp [Side.opp]
  set d' := Function.update d s (redo 2 (d s) fun _ => a) with hd'
  have h' : S41.IsCut 2 p.raw d' := fun t => by
    by_cases ht : t = s
    · subst ht; rw [hd', Function.update_self]; exact redo_of (hd t) fun _ => ha
    · rw [hd', Function.update_of_ne ht]; exact hd t
  have es : d' s = redo 2 (d s) fun _ => a := by rw [hd', Function.update_self]
  have hm' : ((d' s).out m).isSome := by rw [es, redo_isSome]; exact hm
  have hS := H.seamed hd
  have hS' := H.seamed h'
  have ef : fieldAt (d' s).out m = chg 2 hWin (mulChart (a : ℂ)) (fieldAt (d s).out m) := by rw [es]; exact redo_field _ _ hm
  have ei : (d' s).idx m = (d s).idx m := by rw [es]; rfl
  have ep : (d' s).piece m = S12E1.dil a ((d s).piece m) := by rw [es]; rfl
  have tl : ∀ h : HField, len 2 s.opp h = bank 2 h s.opp (Ioi 0) := fun h => by
    rw [len_eq, tot, bankLen_restrict, Measure.restrict_apply_univ, Measure.restrict_apply_self]
  have r1 := (runs_in ((hS.list s).piece m hm).2).2.2.2.2.2.1
  have r2 := (runs_in ((hS'.list s).piece m hm').2).2.2.2.2.2.1
  rw [← ef, tl, tl, bank_inner hS s hm Subset.rfl measurableSet_Ioi, bank_inner hS' s hm' Subset.rfl measurableSet_Ioi, r1, r2, ei, ep,
    lenOf_congr hS hS' ((hS.list s).piece m hm).1 s.opp (by rw [hd', Function.update_of_ne hs])]
  rfl

/-- **The total of the inner bank of the ordered chain is the length of the curve.** -/
theorem total_side (H : CutOK p) (hd : S41.IsCut 2 p.raw d) (s : Side) {F : Bead 2 → ℝ≥0∞} (hF : ∀ h, F (Bead.of 2 h) = ess (len 2 s.opp) h) :
    total F (Cut.side 2 s p) = lenOf 2 p.raw d 0 univ := by
  have hS := H.seamed hd
  rw [side_list H hd s, total_plain, lenOf_univ hS raw_some s, beadTime_univ (hS.list s)]
  refine tsum_congr fun m => ?_
  by_cases hm : ((d s).out m).isSome
  · obtain ⟨l, e⟩ := some_eq hm
    rw [ite_eq_left ⟨hm, raw_idx ((hS.list s).piece m hm).1⟩, ← len_eq, e]
    show F (Bead.of 2 (fieldAt (d s).out m)) = _
    rw [hF]; exact ess_eq fun a ha => piece_same H hd s hm ha
  · rw [ite_eq_right fun h => hm h.1, Option.not_isSome_iff_eq_none.1 hm]; rfl

/-- What the identity of the cut gives for one side. -/
def FiniteSide (k : CutKind) : Prop := ∃ (s : Side) (F : Bead 2 → ℝ≥0∞), (∀ h, F (Bead.of 2 h) = ess (len 2 s.opp) h) ∧
  ∀ᵐ p ∂k.law, total F (Cut.side 2 s p) < ⊤

theorem finite_trunk (h : CutIdentity D2 (trunkLaw 2) (chainBy 2 1 .right) (chainBy 2 1 .left)) : FiniteSide .trunk := by
  obtain ⟨F, hm, hF⟩ := exists_lift .right (measurable_len .right)
  exact ⟨.left, F, hF, left_of_cut h hm fun T _ => chainBy_finite hF T⟩

theorem finite_line {back : Bool} {t : Side} (h : SecondCut back t) : FiniteSide (.line back t) := by
  cases t
  · obtain ⟨F, hm, hF⟩ := exists_lift .right (measurable_len .right)
    exact ⟨.left, F, hF, left_of_cut h hm fun T _ => chainBy_finite hF T⟩
  · obtain ⟨F, hm, hF⟩ := exists_lift .left (measurable_len .left)
    exact ⟨.right, F, hF, right_of_cut h hm fun T _ => chainBy_finite hF T⟩

theorem weldable_of {k : CutKind} (h1 : ∀ᵐ p ∂k.law, GoodCut 2 p) (h2 : FiniteSide k) :
    ∀ᵐ p ∂k.law, (∃ d, S41.IsCut 2 p.raw d) ∧ ∀ d, S41.IsCut 2 p.raw d → Weldable2 (p.weld d) := by
  obtain ⟨s, F, hF, h3⟩ := h2
  filter_upwards [h1, h3, kind_ae k] with p hG hT hA
  have H : CutOK p := ⟨hG, hA.2.2⟩
  exact ⟨hG.2.2.1, fun d hd => H.weldable hA.1 hA.2.1 hd (by rw [← total_side H hd s hF]; exact hT)⟩

/-- From the matching statements alone: every clause except the finite length of the whole curve, which appears in the conclusion. -/
theorem weldable_if_finite (h1 : CriticalFK.S41.Q6_match) (h2 : CriticalFK.S41.Q9_match) : ∀ k : CutKind, ∀ᵐ p ∂k.law,
    (∃ d, S41.IsCut 2 p.raw d) ∧ ∀ d, S41.IsCut 2 p.raw d → seamOf p d univ < ⊤ → Weldable2 (p.weld d) := by
  intro k
  have h : ∀ᵐ p ∂k.law, GoodCut 2 p := by
    cases k with
    | trunk => exact h1
    | line back t => have h := h2 t; rw [← lineLaw_eq back t] at h; exact h
  filter_upwards [h, kind_ae k] with p hG hA
  have H : CutOK p := ⟨hG, hA.2.2⟩
  refine ⟨hG.2.2.1, fun d hd ht => H.weldable hA.1 hA.2.1 hd ?_⟩
  rwa [← seam_apply (H.seamed hd), preimage_univ]

/-- **`S41.U4_weldable`** from the two cuts at κ = 4, `S41.C1` (Q6_law, Q6_match) and `S41.C2` (the second cut in its four versions). -/
theorem U4_weldable_of (h1 : CriticalFK.S41.C1) (h2 : CriticalFK.S41.C2) : CriticalFK.S41.U4_weldable := by
  intro k
  cases k with
  | trunk => exact weldable_of (k := .trunk) h1.2 (finite_trunk h1.1)
  | line back t => exact weldable_of (k := .line back t) (h2 back t).2 (finite_line (h2 back t).1)

end CriticalFK.P438
