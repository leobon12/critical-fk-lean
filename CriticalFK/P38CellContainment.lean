import CriticalFK.P201AvoidMain
import CriticalFK.P25NbC
import CriticalFK.P38BoundarySeparation

/-! Compact containment of every cell of the layer at offsets ±2λ.
P201's pointwise boundary-avoidance theorem is made simultaneous using
a countable dense sequence, then transported through an interior chart. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped Classical

namespace CriticalFK.P38
open P25 S10

theorem ae_tree22_cells_inside :
    ∀ᵐ ω ∂(T0 P201.q22).P, ∀ ν,
      (T0 P201.q22).bd (Typed.Nf P201.q22 (ty0 P201.q22)) ω ν →
      (T0 P201.q22).ch ν ω '' closure half ⊆ half := by
  let T := T0 P201.q22
  let N := Typed.Nf P201.q22 (ty0 P201.q22)
  have hT := T0_ok P201.q22
  have hP := hT.prob
  have hR : Rgn T.P (2 * lm4) (2 * lm4) (T.rg N) (T.vf N) := T0_rgn P201.q22
  obtain ⟨s, hs, -⟩ := P201.exists_dq P201.I_mem_H
  have hn : ∀ᵐ ω ∂T.P, ∀ j (side : Side),
      ¬ P201.Ev (T.rg N ω) (T.vf N ω) (s j) (2 * lm4) (Lib.N5_3Fin.shore side) ∧
      ¬ P201.Ev (T.rg N ω) (T.vf N ω) (s j) (-(2 * lm4)) (Lib.N5_3Fin.shore side) := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun side => ?_
    exact (measure_eq_zero_iff_ae_notMem.1
      (P201.avoid22 hR (hs.mem j) side (Or.inl rfl))).and
      (measure_eq_zero_iff_ae_notMem.1
        (P201.avoid22 hR (hs.mem j) side (Or.inr rfl)))
  filter_upwards [hn] with ω hω ν hν z hz
  have hg := hT.gd ν ω
  have hv : (V (T.ch ν ω)).Nonempty :=
    ⟨localCoord (T.ch ν ω) Complex.I, Complex.I, P201.I_mem_H, rfl⟩
  obtain ⟨j, hj⟩ := hs.dense _ hg.V_open hg.V_sub hv
  have hmem : s j ∈ T.rg N ω := mem_iUnion₂.2 ⟨ν, hν, hj⟩
  have hval := hR.two ω (s j) hmem
  have he : T.vf N ω (s j) = (T.vl ν).1 :=
    hT.vf_eq (ν := ν) (by rw [Tr.cl_eq hν]; exact hj)
  have hmiss : ∀ side : Side, z ∉ Lib.N5_3Fin.shore side := by
    intro side hzside
    have hev (v : ℝ) (hv : (T.vl ν).1 = v) :
        P201.Ev (T.rg N ω) (T.vf N ω) (s j) v (Lib.N5_3Fin.shore side) :=
      (P201.Ev_iff hT).2 ⟨ν, hν, hj, hv, z, hz, hzside⟩
    rcases hval with hv | hv
    · exact (hω j side).2 (hev _ (he.symm.trans hv))
    · exact (hω j side).1 (hev _ (he.symm.trans hv))
  by_contra hnot
  have hcl : z ∈ closure half := by
    obtain ⟨w, hw, rfl⟩ := hz
    exact P201.maps_cl hg hw
  rcases P201.half_cases hcl hnot .left with h | h
  · exact hmiss .left h
  · exact hmiss .right h

theorem compact_image_inside_chart {φ : ℂ → ℂ} {U : Window}
    (hφ : IsConformalBijection φ (points hWin) (points U))
    {f : SphereMap} (hf : Gd f) (hin : f '' closure half ⊆ half) :
    closure (IGBlueprint.pt '' (φ '' V f)) ⊆ onSphere U := by
  let F : Sph → Sph := fun z => IGBlueprint.pt (φ (value z))
  have hc : ContinuousOn F half := by
    rintro p ⟨z, hz, rfl⟩
    exact (OnePoint.continuous_coe.continuousAt.comp
      ((hφ.1.continuousOn.continuousAt (QuantumZipper.isOpen_H.mem_nhds hz)).comp
        (Lib.N4_5.continuousAt_value (OnePoint.coe_ne_infty z)))).continuousWithinAt
  have hK : IsCompact (f '' closure half) :=
    isClosed_closure.isCompact.image_of_continuousOn hf.cont
  have hC : IsClosed (F '' (f '' closure half)) :=
    (hK.image_of_continuousOn (hc.mono hin)).isClosed
  have hsub : IGBlueprint.pt '' (φ '' V f) ⊆ F '' (f '' closure half) := by
    rintro _ ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
    refine ⟨f (IGBlueprint.pt w), ⟨_, subset_closure ⟨w, hw, rfl⟩, rfl⟩, ?_⟩
    rw [(hf.coe hw).2]
    rfl
  refine (closure_minimal hsub hC).trans ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨w, hw, rfl⟩ := hin hz
  exact ⟨φ w, hφ.2.mapsTo hw, rfl⟩

def CellsInside (U : Window) (A : Layer) : Prop :=
  ∀ n, CellIndex U A n → closure (onSphere (cell U A n)) ⊆ onSphere U

theorem CellsInside.congr {U : Window} {A A' : Layer}
    (he : A.trace = A'.trace) (h : CellsInside U A) : CellsInside U A' := by
  intro n hn
  rw [← (P25.cell_congr he n).2]
  exact h n ((P25.cell_congr he n).1.2 hn)

theorem ae_cellsInside {U : Window} (hU : P25.BoundedDisk U) (c : ℝ)
    {F : Fld U → Layer}
    (hF : TwoValuedMap U c (2 * heightGap) (2 * heightGap) F) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), CellsInside U (F k) := by
  obtain ⟨φ, hφ⟩ := exists_chart hU
  have hP := (T0_ok P201.q22).prob
  have hp : 0 < 2 * heightGap := mul_pos (by norm_num) (gap_eq ▸ lm4_pos)
  refine Rgn.transfer hφ hU (T0_rgn P201.q22) hp hp (by
    change 2 * heightGap ≤ 2 * lm4 + 2 * lm4
    rw [gap_eq]; linarith [lm4_pos]) c hF
    (p := CellsInside U) (fun _ _ he _ h => h.congr he) ?_
  filter_upwards [ae_tree22_cells_inside] with ω hω n hn
  obtain ⟨ν, hν, he, -⟩ := layer_cell hφ (T0_ok P201.q22) _ ω c hn
  change closure (IGBlueprint.pt '' points (cell U _ n)) ⊆ _
  rw [he]
  exact compact_image_inside_chart hφ ((T0_ok P201.q22).gd ν ω) (hω ν hν)

#print axioms P201.avoid22
#print axioms ae_tree22_cells_inside
#print axioms ae_cellsInside

end CriticalFK.P38
