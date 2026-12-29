import CriticalFK.P612TranslateCritical

/-! P612: local comparison of two nonzero critical boundary measures. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical
namespace CriticalFK.P612
open MoT.S03A2 S04

theorem edgeLen_limit_of_ne_zero {U : Window} (γ : ℝ) (I : Set ℝ) (h : Fld U)
    (hn : edgeLen γ I h ≠ 0) : Vg I (edgeSeq γ h) (edgeLen γ I h) := by
  have H : ∃ μ, QuantumZipper.IsVagueLimitOnR I (edgeSeq γ h) μ := by
    by_contra H
    exact hn (dite_eq_right H)
  exact edgeLen_spec H.choose_spec

theorem critical_local_nonzero {U V W : Window} {I J K : Set ℝ}
    (hWU : W ≤ U) (hWV : W ≤ V) (hI : FlatEdge W I)
    (hJ : IsOpen J) (hK : IsOpen K) (hIJ : I ⊆ J) (hIK : I ⊆ K)
    {h : Fld U} {k : Fld V} (he : restrictField W h = restrictField W k)
    (hn : boundaryCritical U J h ≠ 0) (hn' : boundaryCritical V K k ≠ 0) :
    (boundaryCritical U J h).restrict I = (boundaryCritical V K k).restrict I := by
  have H := P471.critical_spec_of_ne_zero hn
  have H' := P471.critical_spec_of_ne_zero hn'
  have ev := P471.vague_eventually_ne_zero hJ H hn
  have ev' := P471.vague_eventually_ne_zero hK H' hn'
  have eqv : ∀ᶠ n in atTop, (boundaryBelow (P291.sq n) J h).restrict I =
      (boundaryBelow (P291.sq n) K k).restrict I := by
    filter_upwards [ev, ev'] with n hn hn'
    have hne : edgeLen (P291.sq n) J h ≠ 0 := by
      intro hz
      exact hn (by simp only [boundaryBelow, hz, smul_zero])
    have hne' : edgeLen (P291.sq n) K k ≠ 0 := by
      intro hz
      exact hn' (by simp only [boundaryBelow, hz, smul_zero])
    have hl := S03A4.edge_local hWU hWV hI hIJ hIK
      (edgeLen_limit_of_ne_zero _ _ _ hne) (edgeLen_limit_of_ne_zero _ _ _ hne') he
    simp only [boundaryBelow, Measure.restrict_smul, hl]
  have H1 := Vg.restrict H hI.1 hIJ
  have H2 := Vg.restrict H' hI.1 hIK
  apply Vg.unique hI.1 (m := fun n => boundaryBelow (P291.sq n) K k) _ H2
  refine ⟨H1.1, H1.2.1, fun f hf hs hi => ?_⟩
  apply (H1.2.2 f hf hs hi).congr'
  filter_upwards [eqv] with n heq
  rw [← integral_restrict_tsupport hi (boundaryBelow (P291.sq n) J h), heq,
    integral_restrict_tsupport hi]

end CriticalFK.P612
