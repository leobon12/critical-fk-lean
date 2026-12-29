import CriticalFK.P201FillMain
import CriticalFK.S10StatementsField
import CriticalFK.S10DefsSweep

/-! P201: D6.2a, the selective filling of U6.2a, and what is used of U6.1a: existence, joint
measurability and uniqueness of the two-valued sets. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace IGBlueprint CriticalFK.S10
open scoped Classical

namespace CriticalFK.P201

/-- The first two clauses of U6.1a; they are the same in `S10.U6_1a` and in `S43.U6_1a`. -/
def TV : Prop := TwoValuedFamilySpec twoValuedFamily ∧
  ∀ (U : Window), IsDirichletDomain U → ∀ c a b : ℝ, 0 < a → 0 < b → 2 * heightGap ≤ a + b →
    TwoValuedMap U c a b (twoValued U c a b) ∧
    ∀ P : Measure (Fld U × Layer), TwoValuedCoupling U c a b P →
      ∀ᵐ x ∂P, x.2.trace = (twoValued U c a b x.1).trace ∧
        ∀ n, CellIndex U x.2 n → x.2.label n = (twoValued U c a b x.1).label n

theorem gap_pos : 0 < heightGap := by unfold heightGap; positivity

theorem jordan_dir {U : Window} (h : IsJordanWindow U) : IsDirichletDomain U := by
  obtain ⟨⟨f, hf, -⟩, hb⟩ := h
  exact Or.inl ⟨⟨f, hf.1⟩, hb⟩

/-- The half-layer is a two-valued map. -/
theorem half_map (h1 : TV) {U : Window} (hU : IsJordanWindow U) (c : ℝ) :
    TwoValuedMap U (c * heightGap) heightGap heightGap (halfLayer U c) :=
  (h1.2 U (jordan_dir hU) _ _ _ gap_pos gap_pos (by linarith)).1

/-- The version used in the cells. -/
def HH (α β : ℝ) (V : Window) (ℓ : ℝ) : Fld V → Layer := twoValued V ℓ α β

theorem filler (h1 : TV) (U : Window) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h : 2 * heightGap ≤ α + β) : Filler U (HH α β) α β where
  joint := by
    have h2 := h1.1.2 U
    have h3 : Measurable fun q : Window × ℝ × Fld U =>
        ((q.1, q.2.1, α, β, q.2.2) : Window × ℝ × ℝ × ℝ × Fld U) :=
      measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_const.prodMk (measurable_const.prodMk (measurable_snd.comp measurable_snd))))
    exact h2.comp h3
  map V hV hb ℓ := (h1.2 V (Or.inl ⟨hV, hb⟩) ℓ α β hα hβ h).1

theorem gff_prob {U : Window} (hU : Bornology.IsBounded (points U)) (c : ℝ) :
    IsProbabilityMeasure (gffLaw U fun _ => c) :=
  Lib.N25_2.isProbabilityMeasure_gffLaw (adm hU) ((locallyIntegrable_const c).locallyIntegrableOn _)

/-- A revealed layer with two labels is the two-valued set. -/
theorem rev_unique (h1 : TV) {U : Window} (hU : IsJordanWindow U) {c a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hab : 2 * heightGap ≤ a + b) {A : Fld U → Layer}
    (hA : IsRev U (gffLaw U fun _ => c) {c - a, c + b} A) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), (A h).trace = (twoValued U c a b h).trace := by
  have h2 := (h1.2 U (jordan_dir hU) c a b ha hb hab).2 _ (rev_tv (gff_prob hU.2 c) hU.2 hA)
  have h3 := ae_of_ae_map (measurable_id.prodMk hA.meas).aemeasurable h2
  exact h3.mono fun h h4 => h4.1

theorem IsRev.mono {U : Window} {P : Measure (Fld U)} {S S' : Set ℝ} {A : Fld U → Layer}
    (h : IsRev U P S A) (hS : S ⊆ S') : IsRev U P S' A :=
  ⟨h.meas, h.reg, h.lab.mono fun _ h1 n hn => hS (h1 n hn), h.ident⟩

/-- The trace of a filled layer in the words of S10. -/
theorem fillA_trace (U : Window) (Sel : Set ℝ) (α β : ℝ) (A : Fld U → Layer) (h : Fld U) :
    (fillA U Sel (HH α β) A h).trace = closure ((A h).trace ∪ ⋃ n ∈ {n | SelAt U Sel (A h) n},
      (twoValued (cel (off U (A h)) n) ((A h).label n) α β
        (restrictField (cel (off U (A h)) n) h)).trace) := by
  show closure (_ ∪ _) = _
  congr 2
  refine iUnion_congr fun n => iUnion_congr fun hn => ?_
  show (FF U Sel (HH α β) n (A h) h).trace = _
  rw [FF, ite_eq_left (show SelAt U Sel (A h) n from hn)]; rfl

/-- The filling theorem for finitely many labels. -/
theorem fill_fin (h1 : TV) {U : Window} (hU : IsJordanWindow U) {c α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (h : 2 * heightGap ≤ α + β) {S Sel : Set ℝ} (hS : S.Finite) (hSel : MeasurableSet Sel)
    {A : Fld U → Layer} (hA : IsRev U (gffLaw U fun _ => c) S A) :
    IsRev U (gffLaw U fun _ => c) (newS S Sel α β) (fillA U Sel (HH α β) A) := by
  have := gff_prob hU.2 c
  obtain ⟨B0, hB0⟩ := hS.isBounded.exists_norm_le
  have hb : ∀ s ∈ S, |s| ≤ |B0| := fun s hs => (hB0 s hs).trans (le_abs_self _)
  refine fill (B := |B0| + α + β) hU.2 (by positivity) (fun s hs => ?_) hS.measurableSet hSel
    (filler h1 U hα hβ h) hA (fun s hs _ => ?_)
  · linarith [hb s hs]
  · have h2 := abs_le.1 (hb s hs)
    constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- **First clause of U6.2a.** -/
theorem selective (h1 : TV) {U : Window} (hU : IsJordanWindow U) (c : ℝ) {t : ℝ}
    (ht : t = -1 ∨ t = 1) : ∀ᵐ h ∂gffLaw U (fun _ => c * heightGap),
      selectiveFullTrace U c t h = (asymmetricLayer U c t h).trace := by
  have hg := gap_pos
  have hA := tv_rev hU.2 (half_map h1 hU c)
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
  have h5 := rev_unique h1 hU (mul_pos ht'.1 hg) (mul_pos ht'.2 hg) (by linarith) (hF.mono hS)
  filter_upwards [h5] with h h6
  show _ = (twoValued U (c * heightGap) ((2 - t) * heightGap) ((2 + t) * heightGap) h).trace
  rw [← h6, fillA_trace]
  show closure (_ ∪ _) = _
  congr 2
  refine iUnion_congr fun n => iUnion_congr_Prop Iff.rfl fun hn => ?_
  have hn' : (halfLayer U c h).label n = (c + t) * heightGap := hn.2
  show (fullLayer (cell U (halfLayer U c h) n) (c + t) (restrictField _ h)).trace = _
  rw [cell_eq, hn']; rfl

end CriticalFK.P201
