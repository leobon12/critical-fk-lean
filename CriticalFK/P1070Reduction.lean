import CriticalFK.P1014Plan
import CriticalFK.P1017Marginals
import CriticalFK.P801Plan

/-! Reduction of the opposite-parity comparison to the ACTUAL product of the
two preliminary wall kernels over one field. Determination is used only to
pass from the physical systems of that product to the selected ones. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
namespace CriticalFK.P1070
open S10 P801

abbrev PairSample := AuxiliaryField × (WallSystem × WallSystem)

/-- One field, and the two parity systems sampled from their own kernels. -/
def pairLaw (p q : Bool) : Measure PairSample :=
  auxiliaryLaw.compProd ((wallKernel p).prod (wallKernel q))

/-- STAR with the quantitative height bound of `CellComparison`. -/
def QuantStar (h : PlaneField) (S T : WallSystem) : Prop :=
  ∀ W V s t, Occurs S W → Occurs T V → W.side s ⊆ V.side t →
    2 * heightGap ≤ |realSideMean h W s - realSideMean h V t| →
    ∃ X u, DirectChild T V t X ∧ W.side s ⊆ X.side u ∧ X.side u ⊆ V.side t

theorem sameWall_realSideMean {h : PlaneField} {W V : S10.Wall}
    (he : SameWall W V) (s : Side) : realSideMean h W s = realSideMean h V s := by
  simp only [realSideMean, P208.sameWall_actualLevel he]

theorem directChild_sameSystem {S T : WallSystem} {W V X : S10.Wall} {s : Side}
    (hs : SameSystem S T) (hw : SameWall W V) (hd : DirectChild S W s X) :
    ∃ Y, SameWall X Y ∧ DirectChild T V s Y := by
  obtain ⟨Y, hY, he⟩ := hs.1 X hd.1
  refine ⟨Y, he, hY, ?_, ?_⟩
  · rw [← he.1, ← P208.sameWall_side hw s]; exact hd.2.1
  · rintro ⟨Z, hZ, hne, hsub, t, hYZ, hZV⟩
    obtain ⟨Z', hZ', hz⟩ := hs.2 Z hZ
    refine hd.2.2 ⟨Z', hZ', ?_, ?_, t, ?_, ?_⟩
    · rw [hz.1, he.1]; exact hne
    · rw [hz.1, P208.sameWall_side hw s]; exact hsub
    · rw [he.1, P208.sameWall_side hz t]; exact hYZ
    · rw [P208.sameWall_side hz t, P208.sameWall_side hw s]; exact hZV

theorem quantStar_sameSystem {h : PlaneField} {S S' T T' : WallSystem}
    (hS : SameSystem S S') (hT : SameSystem T T') (hq : QuantStar h S T) :
    QuantStar h S' T' := by
  intro W V s t hW hV hsub hgap
  obtain ⟨W', hW', hw⟩ := hS.2 W hW
  obtain ⟨V', hV', hv⟩ := hT.2 V hV
  rw [← P208.sameWall_side hw s, ← P208.sameWall_side hv t] at hsub
  rw [← sameWall_realSideMean hw s, ← sameWall_realSideMean hv t] at hgap
  obtain ⟨X, u, hX, h1, h2⟩ := hq W' V' s t hW' hV' hsub hgap
  obtain ⟨Y, he, hY⟩ := directChild_sameSystem hT hv hX
  refine ⟨Y, u, hY, ?_, ?_⟩
  · rw [← P208.sameWall_side hw s, ← P208.sameWall_side he u]; exact h1
  · rw [← P208.sameWall_side hv t, ← P208.sameWall_side he u]; exact h2

theorem crosscut_sameSystem {h : PlaneField} {S S' T T' : WallSystem}
    (hS : SameSystem S S') (hT : SameSystem T T') (hq : P1014.PairCrosscut h S T) :
    P1014.PairCrosscut h S' T' := by
  intro W V s t hW hV hgap
  obtain ⟨W', hW', hw⟩ := hS.2 W hW
  obtain ⟨V', hV', hv⟩ := hT.2 V hV
  rw [← sameWall_realSideMean hw s, ← sameWall_realSideMean hv t] at hgap
  rw [← P208.sameWall_side hw s, ← P208.sameWall_side hv t]
  exact hq W' V' s t hW' hV' hgap

theorem cellComparison_of {h : PlaneField} {S T : WallSystem}
    (hS : SphericalHierarchy h S) (hT : SphericalHierarchy h T)
    (hs : QuantStar h S T) (hx : P1014.PairCrosscut h S T) :
    CellComparison univ h h S T 0 := by
  constructor
  · intro W V s t hW hV _ _ hsub hgap
    exact hs W V s t hW hV hsub (by simpa only [sub_zero] using hgap)
  · intro W V s t hW hV _ _ hgap
    exact hx W V s t hW hV (by simpa only [sub_zero] using hgap)
  · intro W V s t hW hV _ _ he
    simpa only [sub_zero] using P1014.equal_side_mean hS hT hW hV he

theorem wallKernel_markov (hb : S10.U6_1b) (p : Bool) : IsMarkovKernel (wallKernel p) :=
  (hb p).2.2.1

theorem pairLaw_left (hb : S10.U6_1b) (p q : Bool) {A : WallSample → Prop}
    (hA : ∀ᵐ x ∂preliminaryLaw p, A x) : ∀ᵐ x ∂pairLaw p q, A (x.1, x.2.1) := by
  have := wallKernel_markov hb p
  have := wallKernel_markov hb q
  rw [← (hb p).2.1.2] at hA
  exact P206.ae_conditional_product_left (η := wallKernel q) hA

theorem pairLaw_right (hb : S10.U6_1b) (p q : Bool) {A : WallSample → Prop}
    (hA : ∀ᵐ x ∂preliminaryLaw q, A x) : ∀ᵐ x ∂pairLaw p q, A (x.1, x.2.2) := by
  have := wallKernel_markov hb p
  have := wallKernel_markov hb q
  rw [← (hb q).2.1.2] at hA
  exact P206.ae_conditional_product_right (κ := wallKernel p) hA

theorem pairLaw_field (hb : S10.U6_1b) (p q : Bool) {A : AuxiliaryField → Prop}
    (hA : ∀ᵐ x ∂pairLaw p q, A x.1) : ∀ᵐ J ∂auxiliaryLaw, A J := by
  have := wallKernel_markov hb p
  have := wallKernel_markov hb q
  filter_upwards [Measure.ae_ae_of_ae_compProd hA] with J hJ
  exact hJ.exists.choose_spec

/-- Exact requested clauses for the selected systems, from the two
quantitative comparisons on the actual product. -/
theorem selected_of_product (hb : S10.U6_1b) (hh : S10.U6_1h) (hg : UniversalGibbs)
    (p q : Bool)
    (hs : ∀ᵐ x ∂pairLaw p q, QuantStar x.1.rep x.2.1 x.2.2)
    (hx : ∀ᵐ x ∂pairLaw p q, P1014.PairCrosscut x.1.rep x.2.1 x.2.2) :
    ∀ᵐ J ∂auxiliaryLaw, CellComparison univ J.rep J.rep (walls p J) (walls q J) 0 := by
  have hsel : ∀ᵐ x ∂pairLaw p q, QuantStar x.1.rep (walls p x.1) (walls q x.1) ∧
      P1014.PairCrosscut x.1.rep (walls p x.1) (walls q x.1) := by
    filter_upwards [hs, hx, pairLaw_left hb p q (hh p).1.2.1,
      pairLaw_right hb p q (hh q).1.2.1] with x hs hx hp hq
    exact ⟨quantStar_sameSystem hp hq hs, crosscut_sameSystem hp hq hx⟩
  filter_upwards [pairLaw_field hb p q (A := fun J => QuantStar J.rep (walls p J) (walls q J) ∧ P1014.PairCrosscut J.rep (walls p J) (walls q J)) hsel, P1017.selected_hierarchy_rep hb hh hg p,
    P1017.selected_hierarchy_rep hb hh hg q] with J hJ hp hq
  exact cellComparison_of hp hq hJ.1 hJ.2

end CriticalFK.P1070
