import CriticalFK.P471CriticalLocal
import CriticalFK.P114Rel

/-! Critical boundary transport on an untouched collar away from the two
distinguished points of the original half-plane chart. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical
namespace CriticalFK.P471
open S04
open P104 (LM)
open P114 (lift edge)

theorem critical_LM (h : HField) : LM 2 h =
    ENNReal.ofReal (boundaryScale 2) •
      (boundaryCritical hWin {0}ᶜ h).map (fun x : ℝ => S04.cayley x) := by
  unfold LM halfLength boundaryInitial
  rw [ite_eq_left rfl, Measure.map_smul _ P91.measurable_bd.aemeasurable]
  congr 1
  apply Measure.map_congr
  have hn : ∀ᵐ x ∂boundaryCritical hWin {0}ᶜ h, x ≠ 0 := by
    rw [ae_iff]
    simpa using (P88.critical_fin (U := hWin) {0}ᶜ h).1
  exact hn.mono fun x hx => P91.bd_ne hx

theorem critical_LM_apply (h : HField) (T : Set ℂ) :
    LM 2 h T = ENNReal.ofReal (boundaryScale 2) *
      boundaryCritical hWin {0}ᶜ h {x : ℝ | S04.cayley x ∈ T} := by
  rw [critical_LM, Measure.smul_apply, P114.embed_cayley.map_apply]
  rfl

theorem critical_half_ne {h : HField} (H : halfLength 2 h ≠ 0) :
    boundaryCritical hWin {0}ᶜ h ≠ 0 := by
  intro he
  apply H
  simp only [halfLength, boundaryInitial, ite_true, he, smul_zero]

theorem critical_transport_one {kA kB : HField} (HA : P291.CG {0}ᶜ kA)
    {φ : ℂ → ℂ} (h : Conf φ dWin dWin)
    (hc : ContinuousOn φ (Metric.closedBall 0 1))
    (hk : kB = chg 2 hWin (lift φ) kA) (hB : halfLength 2 kB ≠ 0)
    {O : Set ℂ} (hO : IsOpen O)
    (hOφ : ∀ x, ‖x‖ = 1 → φ x ∈ O → ‖φ x‖ = 1)
    (hO1 : ∀ z ∈ O, z ≠ 1 ∧ z ≠ -1)
    {S : Set ℂ} (hS : MeasurableSet S)
    (h1 : ∀ x ∈ S, ‖x‖ = 1 ∧ φ x ∈ O ∧ x ≠ -1 ∧ x ≠ 1) :
    LM 2 kB S = LM 2 kA (φ '' S) := by
  let I : Set ℝ := edge φ O ∩ {0}ᶜ
  have hI : IsOpen I := (P114.edge_open hc hO).inter isOpen_compl_singleton
  have hE0 := P114.edge_chart h hc hOφ hI inter_subset_left
  have hE : EdgeChart (lift φ) hWin hWin I {0}ᶜ
      (fun x => (lift φ x).re) := by
    refine ⟨hE0.1, hE0.2.1, fun x hx => ⟨?_, (hE0.2.2 x hx).2⟩⟩
    intro hzero
    have hz : ((lift φ x).re : ℝ) = 0 := hzero
    have he : (lift φ x) = 0 := by
      have he := P114.uncayley_circle (hOφ _ (P91.cayley_mem x) hx.1.1) hx.1.2
      change ((lift φ x).re : ℂ) = lift φ x at he
      rw [← he, hz, Complex.ofReal_zero]
    have hback := P88.cayley_uncayley hx.1.2
    change S04.cayley (lift φ x) = φ (S04.cayley x) at hback
    rw [he] at hback
    apply (hO1 _ hx.1.1).2
    rw [← hback]
    norm_num [S04.cayley]
  have hflat : FlatEdge hWin {0}ᶜ := S34J1.flat isOpen_compl_singleton
  have h4 := (P291.cg_chart hflat HA hE).2
  rw [← hk] at h4
  have h5 := critical_restrict_of_ne_zero (S34J1.flat hI)
    isOpen_compl_singleton inter_subset_right (critical_half_ne hB)
  let B : Set ℝ := {x : ℝ | S04.cayley x ∈ S}
  have hBm : MeasurableSet B := P91.continuous_cayley.measurable hS
  have hBI : B ⊆ I := fun x hx => by
    obtain ⟨-, a2, a3, -⟩ := h1 _ hx
    refine ⟨⟨a2, (hO1 _ a2).1⟩, fun h0 => a3 ?_⟩
    rw [show x = 0 from h0]
    norm_num [S04.cayley]
  rw [critical_LM_apply, critical_LM_apply]
  congr 1
  have h6 := h4 B hBI hBm
  rw [h5, Measure.restrict_apply hBm, inter_eq_left.2 hBI] at h6
  refine h6.trans (congrArg _ ?_)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a1, a2, -, -⟩ := h1 _ hx
    refine ⟨S04.cayley x, hx, ?_⟩
    show _ = S04.cayley (((uncayley (φ (S04.cayley x))).re : ℝ) : ℂ)
    rw [P114.uncayley_circle (hOφ _ a1 a2) (hO1 _ a2).1,
      P88.cayley_uncayley (hO1 _ a2).1]
  · rintro ⟨w, hw, he⟩
    obtain ⟨a1, -, -, a5⟩ := h1 _ hw
    have e1 : S04.cayley (((uncayley w).re : ℝ) : ℂ) = w := by
      rw [P114.uncayley_circle a1 a5, P88.cayley_uncayley a5]
    refine ⟨(uncayley w).re, by show S04.cayley _ ∈ S; rw [e1]; exact hw, ?_⟩
    show (uncayley (φ (S04.cayley (((uncayley w).re : ℝ) : ℂ)))).re = y
    rw [e1, he, P88.uncayley_cayley (by rw [Complex.ofReal_im]), Complex.ofReal_re]

theorem critical_LM_exceptional (k : HField) : LM 2 k {1, -1} = 0 := by
  rw [critical_LM_apply]
  have hs : {x : ℝ | S04.cayley x ∈ ({1, -1} : Set ℂ)} ⊆ {0} := by
    rintro x (hx | hx)
    · rw [P91.cayley_eq] at hx
      have he : 2 * Complex.I / ((x : ℂ) + Complex.I) = 0 := by
        linear_combination -hx
      rw [div_eq_zero_iff] at he
      rcases he with he | he
      · simp at he
      · exact absurd he (P91.den_ne x)
    · refine P91.cayley_inj ?_
      rw [show S04.cayley x = -1 from hx]
      norm_num [S04.cayley]
  have h0 : boundaryCritical hWin {0}ᶜ k {0} = 0 := by
    simpa using (P88.critical_fin (U := hWin) {0}ᶜ k).1
  rw [measure_mono_null hs h0, mul_zero]

/-- No restriction on the two exceptional points in the later chart. -/
theorem critical_transport {kA kB : HField} (HA : P291.CG {0}ᶜ kA)
    (hA : ∀ z, LM 2 kA {z} = 0)
    {φ : ℂ → ℂ} (h : Conf φ dWin dWin)
    (hc : ContinuousOn φ (Metric.closedBall 0 1))
    (hk : kB = chg 2 hWin (lift φ) kA) (hB : halfLength 2 kB ≠ 0)
    {O : Set ℂ} (hO : IsOpen O)
    (hOφ : ∀ x, ‖x‖ = 1 → φ x ∈ O → ‖φ x‖ = 1)
    (hO1 : ∀ z ∈ O, z ≠ 1 ∧ z ≠ -1)
    {S : Set ℂ} (hS : MeasurableSet S)
    (h1 : ∀ x ∈ S, ‖x‖ = 1 ∧ φ x ∈ O) :
    LM 2 kB S = LM 2 kA (φ '' S) := by
  let S' := S \ {1, -1}
  have hS' : MeasurableSet S' := hS.diff (by measurability)
  have he : LM 2 kB S' = LM 2 kA (φ '' S') :=
    critical_transport_one HA h hc hk hB hO hOφ hO1 hS' fun x hx =>
      ⟨(h1 x hx.1).1, (h1 x hx.1).2,
        fun e => hx.2 (Or.inr e), fun e => hx.2 (Or.inl e)⟩
  have hleft : LM 2 kB S = LM 2 kB S' := by
    apply le_antisymm _ (measure_mono sdiff_subset)
    calc
      LM 2 kB S ≤ LM 2 kB (S' ∪ {1, -1}) :=
        measure_mono (subset_sdiff_union S {1, -1})
      _ ≤ LM 2 kB S' + LM 2 kB {1, -1} := measure_union_le _ _
      _ = LM 2 kB S' := by rw [critical_LM_exceptional, add_zero]
  rw [hleft, he]
  apply le_antisymm (measure_mono (image_mono sdiff_subset))
  have hn : LM 2 kA ({φ 1} ∪ {φ (-1)}) = 0 := measure_union_null (hA _) (hA _)
  calc
    LM 2 kA (φ '' S) ≤ LM 2 kA (φ '' S' ∪ ({φ 1} ∪ {φ (-1)})) := by
      apply measure_mono
      rintro _ ⟨x, hx, rfl⟩
      by_cases hn : x ∈ ({1, -1} : Set ℂ)
      · rcases hn with rfl | hn
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (congrArg φ hn))
      · exact Or.inl ⟨x, ⟨hx, hn⟩, rfl⟩
    _ ≤ LM 2 kA (φ '' S') + LM 2 kA ({φ 1} ∪ {φ (-1)}) := measure_union_le _ _
    _ = LM 2 kA (φ '' S') := by rw [hn, add_zero]

#print axioms critical_transport
end CriticalFK.P471
