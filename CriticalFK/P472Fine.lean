import CriticalFK.P291Inv
import CriticalFK.P114Rel
import CriticalFK.P88Main

/-! P472, part 1: the boundary measure of a critical disk read in a later chart (the port of `P114Rel.transport` to `γ = 2`).
`Good4 k`: the length of `k` is good, and in almost every chart of the disk all subcritical lengths of `k` along the fixed sequence and
their limit exist. This is a property of the surface. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal

namespace CriticalFK.P472
open S04 P291
open P88 (moved act autM autI GoodLen)
open P104 (LM)
open P114 (lift edge edge_open edge_chart uncayley_circle)

/-- The edge without the origin. -/
theorem lim_of_ne {k : HField} (h : cr k ≠ 0) : P62.Boundary.Limit {0}ᶜ sq k (cr k) := by
  by_cases H : ∃ μ, P62.Boundary.Limit (U := hWin) {0}ᶜ sq k μ
  · have := P62.Boundary.selected_spec (U := hWin) isOpen_compl_singleton H
    exact this
  · refine absurd ?_ h
    show boundaryCritical hWin {0}ᶜ k = 0
    unfold boundaryCritical
    exact dite_eq_right H

theorem below_restrict {γ : ℝ} {k : HField} (hn : edgeLen γ {0}ᶜ k ≠ 0) {I : Set ℝ} (hI : IsOpen I) (h0 : I ⊆ {0}ᶜ) :
    boundaryBelow γ I k = (boundaryBelow γ {0}ᶜ k).restrict I := by
  have hl : QuantumZipper.IsVagueLimitOnR {0}ᶜ (edgeSeq γ k) (edgeLen γ {0}ᶜ k) :=
    S24N15C.len_lim fun h => hn ((edgeLen_half γ _ k).trans h)
  have h3 := (S03A4.edge_restrict (W := hWin) le_rfl (S34J1.flat hI) h0 hl).2
  rw [Lib.N21_2.restrictField_self] at h3
  unfold boundaryBelow
  rw [h3, Measure.restrict_smul]

theorem crit_restrict {k : HField} (h : cr k ≠ 0) {I : Set ℝ} (hI : IsOpen I) (h0 : I ⊆ {0}ᶜ) :
    boundaryCritical hWin I k = (cr k).restrict I := by
  have H := lim_of_ne h
  have h1 : ∀ᶠ n in atTop, edgeLen (sq n) {0}ᶜ k ≠ 0 := by
    by_contra hc
    refine h ?_
    have hf : ∃ᶠ n in atTop, edgeLen (sq n) {0}ᶜ k = 0 := by
      rw [Filter.not_eventually] at hc; exact hc.mono fun n hn => not_not.1 hn
    obtain ⟨φ, hφ, hφ0⟩ := Filter.extraction_of_frequently_atTop hf
    have a1 : MoT.S03A2.Vg {0}ᶜ (fun _ : ℕ => (0 : Measure ℝ)) (cr k) := by
      refine ⟨H.1, H.2.1, fun f f1 f2 f3 => ?_⟩
      have h2 := (H.2.2 f f1 f2 f3).comp hφ.tendsto_atTop
      refine h2.congr fun n => ?_
      show ∫ t, f t ∂(boundaryBelow (sq (φ n)) {0}ᶜ k) = _
      unfold boundaryBelow; rw [hφ0 n, smul_zero]
    have a2 : MoT.S03A2.Vg {0}ᶜ (fun _ : ℕ => (0 : Measure ℝ)) 0 := ⟨by simp, by simp, fun f _ _ _ => tendsto_const_nhds⟩
    exact a1.unique isOpen_compl_singleton a2
  refine P62.Boundary.selected_eq (U := hWin) hI ⟨?_, fun K hK hKI => ?_, fun f f1 f2 f3 => ?_⟩
  · rw [Measure.restrict_apply hI.measurableSet.compl]; simp
  · exact (Measure.restrict_apply_le _ _).trans_lt (H.2.1 K hK (hKI.trans h0))
  · have h2 := H.2.2 f f1 f2 (f3.trans h0)
    have e1 : ∀ μ : Measure ℝ, ∫ t, f t ∂(μ.restrict I) = ∫ t, f t ∂μ := fun μ =>
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        by_contra hne
        exact hx (f3 (subset_tsupport f hne))
    rw [e1]
    refine h2.congr' ?_
    filter_upwards [h1] with n hn
    rw [show boundaryBelow (S01.nearParameter (boundarySubsequence n)) I k = _ from below_restrict hn hI h0, e1]

theorem half_eq (k : HField) : halfLength 2 k = ENNReal.ofReal (boundaryScale 2) • cr k := by
  unfold halfLength boundaryInitial; rw [ite_eq_left rfl]

theorem half_zero (k : HField) : halfLength 2 k {0} = 0 := by rw [half_eq, Measure.smul_apply, cr_off, smul_zero]

theorem LM_apply (k : HField) (T : Set ℂ) :
    LM 2 k T = ENNReal.ofReal (boundaryScale 2) * cr k {x : ℝ | S04.cayley x ∈ T} := by
  have h1 : ∀ᵐ x ∂halfLength 2 k, P91.bd x = S04.cayley x := by
    have : ∀ᵐ x ∂halfLength 2 k, x ≠ 0 := by rw [ae_iff]; simpa using half_zero k
    exact this.mono fun x hx => P91.bd_ne hx
  unfold LM
  rw [Measure.map_congr h1, P114.embed_cayley.map_apply, half_eq, Measure.smul_apply, smul_eq_mul]; rfl

theorem cayley_real_one (x : ℝ) : S04.cayley x ≠ 1 := P88.cayley_ne_one x

theorem uncayley_ne {w : ℂ} (hw : ‖w‖ = 1) (h1 : w ≠ 1) (h2 : w ≠ -1) : (uncayley w).re ≠ 0 := fun h0 => by
  have h3 := uncayley_circle hw h1
  rw [h0] at h3
  apply h2
  rw [← P88.cayley_uncayley h1, ← h3]; norm_num [S04.cayley]

/-- **One good chart.** The exceptional points `1`, `-1` are left out on both sides. -/
theorem transport_cg {kA kB : HField} (HA : CG {0}ᶜ kA) {φ : ℂ → ℂ} (h : Conf φ dWin dWin)
    (hc : ContinuousOn φ (Metric.closedBall 0 1)) (hk : kB = chg 2 hWin (lift φ) kA) (hB : cr kB ≠ 0) {O : Set ℂ} (hO : IsOpen O)
    (hOφ : ∀ x, ‖x‖ = 1 → φ x ∈ O → ‖φ x‖ = 1) {S : Set ℂ} (hS : MeasurableSet S)
    (h1 : ∀ x ∈ S, ‖x‖ = 1 ∧ φ x ∈ O ∧ φ x ≠ 1 ∧ φ x ≠ -1 ∧ x ≠ -1 ∧ x ≠ 1) : LM 2 kB S = LM 2 kA (φ '' S) := by
  let I : Set ℝ := edge φ (O \ {-1}) ∩ {0}ᶜ
  have hO' : IsOpen (O \ {-1}) := hO.sdiff isClosed_singleton
  have hI : IsOpen I := (edge_open hc hO').inter isOpen_compl_singleton
  have hE0 := edge_chart h hc (O := O \ {-1}) (fun x hx hxO => hOφ x hx hxO.1) hI inter_subset_left
  have hE : EdgeChart (lift φ) hWin hWin I {0}ᶜ fun x => (lift φ x).re := by
    refine ⟨hE0.1, hE0.2.1, fun x hx => ⟨?_, (hE0.2.2 x hx).2⟩⟩
    obtain ⟨⟨a1, a2⟩, -⟩ := hx
    show (uncayley (φ (S04.cayley x))).re ≠ 0
    exact uncayley_ne (hOφ _ (P91.cayley_mem x) a1.1) a2 a1.2
  obtain ⟨-, h4⟩ := cg_chart flat HA hE
  rw [← hk] at h4
  let B : Set ℝ := {x : ℝ | S04.cayley x ∈ S}
  have hBm : MeasurableSet B := P91.continuous_cayley.measurable hS
  have hBI : B ⊆ I := fun x hx => by
    obtain ⟨-, a2, a3, a6, a4, -⟩ := h1 _ hx
    refine ⟨⟨⟨a2, a6⟩, a3⟩, fun h0 => a4 ?_⟩
    rw [show x = 0 from h0]; norm_num [S04.cayley]
  rw [LM_apply, LM_apply]
  congr 1
  have h6 := h4 B hBI hBm
  rw [crit_restrict hB hI inter_subset_right, Measure.restrict_apply hBm, inter_eq_left.2 hBI] at h6
  refine h6.trans (congrArg _ ?_)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a1, a2, a3, -, -⟩ := h1 _ hx
    refine ⟨S04.cayley x, hx, ?_⟩
    show _ = S04.cayley (((uncayley (φ (S04.cayley x))).re : ℝ) : ℂ)
    rw [uncayley_circle (hOφ _ a1 a2) a3, P88.cayley_uncayley a3]
  · rintro ⟨w, hw, he⟩
    obtain ⟨a1, a2, a3, -, -, a5⟩ := h1 _ hw
    have e1 : S04.cayley (((uncayley w).re : ℝ) : ℂ) = w := by
      rw [uncayley_circle a1 a5, P88.cayley_uncayley a5]
    refine ⟨(uncayley w).re, by show S04.cayley _ ∈ S; rw [e1]; exact hw, ?_⟩
    show (uncayley (φ (S04.cayley (((uncayley w).re : ℝ) : ℂ)))).re = y
    rw [e1, he, P88.uncayley_cayley (by rw [Complex.ofReal_im]), Complex.ofReal_re]

end CriticalFK.P472
