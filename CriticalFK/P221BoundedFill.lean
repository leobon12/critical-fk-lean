import CriticalFK.P221RawRim

/-! Finite filling identities in bounded Dirichlet windows. The proof of
P201 uses boundedness here, not boundary regularity. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P221.Bounded
open S10 P201

theorem rev_unique (h1 : TV) {U : Window} (hD : IsDirichletDomain U) (hU : Bornology.IsBounded (points U)) {c a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hab : 2 * heightGap ≤ a + b) {A : Fld U → Layer}
    (hA : IsRev U (gffLaw U fun _ => c) {c - a, c + b} A) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), (A h).trace = (twoValued U c a b h).trace := by
  have h2 := (h1.2 U hD c a b ha hb hab).2 _ (rev_tv (gff_prob hU c) hU hA)
  have h3 := ae_of_ae_map (measurable_id.prodMk hA.meas).aemeasurable h2
  exact h3.mono fun h h4 => h4.1

theorem fill_fin (h1 : TV) {U : Window} (hU : Bornology.IsBounded (points U)) {c α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (h : 2 * heightGap ≤ α + β) {S Sel : Set ℝ} (hS : S.Finite) (hSel : MeasurableSet Sel)
    {A : Fld U → Layer} (hA : IsRev U (gffLaw U fun _ => c) S A) :
    IsRev U (gffLaw U fun _ => c) (newS S Sel α β) (fillA U Sel (HH α β) A) := by
  have := gff_prob hU c
  obtain ⟨B0, hB0⟩ := hS.isBounded.exists_norm_le
  have hb : ∀ s ∈ S, |s| ≤ |B0| := fun s hs => (hB0 s hs).trans (le_abs_self _)
  refine fill (B := |B0| + α + β) hU (by positivity) (fun s hs => ?_) hS.measurableSet hSel
    (filler h1 U hα hβ h) hA (fun s hs _ => ?_)
  · linarith [hb s hs]
  · have h2 := abs_le.1 (hb s hs)
    constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- **First clause of U6.2a.** -/
theorem selective (h1 : TV) {U : Window} (hD : IsDirichletDomain U) (hU : Bornology.IsBounded (points U)) (c : ℝ) {t : ℝ}
    (ht : t = -1 ∨ t = 1) : ∀ᵐ h ∂gffLaw U (fun _ => c * heightGap),
      selectiveFullTrace U c t h = (asymmetricLayer U c t h).trace := by
  have hg := gap_pos
  have hA := tv_rev hU (h1.1.1 U hD (c * heightGap) _ _ hg hg (by linarith))
  have hF := fill_fin h1 hU (α := 2 * heightGap) (β := 2 * heightGap) (by linarith) (by linarith)
    (by linarith) (Set.toFinite _) (measurableSet_singleton ((c + t) * heightGap)) hA
  have hS : newS {c * heightGap - heightGap, c * heightGap + heightGap} {(c + t) * heightGap}
      (2 * heightGap) (2 * heightGap) ⊆
      {c * heightGap - (2 - t) * heightGap, c * heightGap + (2 + t) * heightGap} := by
    rintro s (⟨h2 | h2, h3⟩ | ⟨u, -, h3, h4⟩)
    · rcases ht with rfl | rfl
      · exact absurd (show s ∈ ({(c + -1) * heightGap} : Set ℝ) by
          rw [mem_singleton_iff, h2]; ring) h3
      · left; rw [h2]; ring
    · have h2' : s = c * heightGap + heightGap := h2
      rcases ht with rfl | rfl
      · right; rw [mem_singleton_iff, h2']; ring
      · exact absurd (show s ∈ ({(c + 1) * heightGap} : Set ℝ) by
          rw [mem_singleton_iff, h2']; ring) h3
    · have h3' : u = (c + t) * heightGap := h3
      rcases h4 with h4 | h4
      · left; rw [h4, h3']; ring
      · right; rw [mem_singleton_iff, h4, h3']; ring
  have ht' : 0 < 2 - t ∧ 0 < 2 + t := by rcases ht with rfl | rfl <;> norm_num
  have h5 := rev_unique h1 hD hU (mul_pos ht'.1 hg) (mul_pos ht'.2 hg) (by linarith) (hF.mono hS)
  filter_upwards [h5] with h h6
  show _ = (twoValued U (c * heightGap) ((2 - t) * heightGap) ((2 + t) * heightGap) h).trace
  rw [← h6, fillA_trace]
  show closure (_ ∪ _) = _
  congr 2
  refine iUnion_congr fun n => iUnion_congr_Prop Iff.rfl fun hn => ?_
  have hn' : (halfLayer U c h).label n = (c + t) * heightGap := hn.2
  show (fullLayer (cell U (halfLayer U c h) n) (c + t) (restrictField _ h)).trace = _
  rw [cell_eq]
  change (fullLayer _ (c + t) _).trace =
    (twoValued _ ((halfLayer U c h).label n) _ _ _).trace
  rw [hn']; rfl


variable {U : Window} {c : ℝ}

theorem sweep_rev (h1 : TV) (hD : IsDirichletDomain U) (hU : Bornology.IsBounded (points U)) (c : ℝ) : ∀ j : ℕ,
    IsRev U (gffLaw U fun _ => c * heightGap) (Sev c) (MM U c (2 * j)) ∧
      IsRev U (gffLaw U fun _ => c * heightGap) (Sodd c) (MM U c (2 * j + 1)) := by
  have hg := gap_pos
  have step : ∀ {S : Set ℝ} {k : ℕ}, S.Finite →
      IsRev U (gffLaw U fun _ => c * heightGap) S (MM U c k) →
      IsRev U (gffLaw U fun _ => c * heightGap) (newS S (Act0 c) heightGap heightGap) (MM U c (k + 1)) :=
    fun hS hA => fill_fin h1 hU hg hg (by linarith) hS act_meas hA
  have fev : (Sev c).Finite := fin_ev c
  have fodd : (Sodd c).Finite := fin_odd c
  intro j
  induction j with
  | zero =>
    have h0 : IsRev U (gffLaw U fun _ => c * heightGap) (Sev c) (MM U c 0) :=
      (tv_rev hU (h1.1.1 U hD (c * heightGap) _ _ hg hg (by linarith))).mono (by
        rintro s (h | h)
        · right; left; rw [h]; ring
        · right; right; left; rw [show s = _ from h]; ring)
    exact ⟨h0, (step fev h0).mono new_ev⟩
  | succ j ih =>
    have h2 : IsRev U (gffLaw U fun _ => c * heightGap) (Sev c) (MM U c (2 * (j + 1))) :=
      (step fodd ih.2).mono new_odd
    exact ⟨h2, (step fev h2).mono new_ev⟩

/-- The records of a filling are good. -/
theorem ae_good (h1 : TV) (hU : Bornology.IsBounded (points U)) {α : ℝ} (hα : heightGap ≤ α) {c0 : ℝ}
    {S : Set ℝ} (hS : S.Finite) {A : Fld U → Layer} (hA : IsRev U (gffLaw U fun _ => c0) S A) :
    ∀ᵐ h ∂gffLaw U (fun _ => c0), GR U (Act0 c) (recA U (Act0 c) (HH α α) A h) ∧
      ∀ n, CellGood U (Act0 c) α α n (A h) (FF U (Act0 c) (HH α α) n (A h) h) := by
  have hg := gap_pos
  have := gff_prob hU c0
  obtain ⟨B0, hB0⟩ := hS.isBounded.exists_norm_le
  have hb : ∀ s ∈ S, |s| ≤ |B0| := fun s hs => (hB0 s hs).trans (le_abs_self _)
  filter_upwards [hA.reg, ae_cellGood hU (abs_nonneg B0) hb hS.measurableSet act_meas
    (filler h1 U (hg.trans_le hα) (hg.trans_le hα) (by linarith)) hA] with h h2 h3
  exact ⟨⟨h2, fun n hn hs => (h3 n ⟨hn, hs⟩).1⟩, h3⟩


end CriticalFK.P221.Bounded
