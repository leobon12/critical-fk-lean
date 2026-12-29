import CriticalFK.P38BoundaryAlignment
import IGBlueprint.Lib.N21_2FinModA

/-! Agreement of the unsigned readouts below a common domain, using only
the field modulo its period in a surrounding window. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P38

structure CellReading (U : Window) (c : ℝ) (k : Fld U)
    (Γ : ST3.LoopCollection) : Prop where
  read : ∀ t, ActiveNode U c k t →
    S43.IsNestedReadout (nodeState U c k t).1 (nodeState U c k t).2
      (restrictField (nodeState U c k t).1 k)
      (localCollection (onSphere (nodeState U c k t).1) Γ)
  period : ∀ (n : ℤ) s, ActiveNode U c k s →
    HeightCompatible ((n : ℝ) * unsignedPeriod)
      (nodeState U c k s).1 (nodeState U c k s).2
      (restrictField (nodeState U c k s).1 k)
  height : ∀ s, ActiveNode U c k s →
    BoundaryHeight (nodeState U c k s).1 (nodeState U c k s).2
      (restrictField (nodeState U c k s).1 k)

theorem s43_ae_cellReading (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ k ∂gffLaw U (fun _ => c),
      CellReading U c k (nestingCollectionReader U c k) := by
  filter_upwards [s43_ae_cell_readout_periods h hU c,
    s43_ae_node_boundaryHeight h hU c] with k hk hh
  exact ⟨hk.1, hk.2, hh⟩

theorem restrict_shift_of_reduce_eq
    {U V N W : Window} (hNU : N ≤ U) (hNV : N ≤ V) (hWN : W ≤ N)
    {k : Fld U} {l : Fld V}
    (he : reduceField unsignedPeriod (restrictField N k) =
      reduceField unsignedPeriod (restrictField N l)) :
    ∃ n : ℤ, restrictField W l =
      fieldHeightEquiv W ((n : ℝ) * unsignedPeriod) (restrictField W k) := by
  obtain ⟨n, hn⟩ := Lib.N21_2Fin.reduce_eq_iff.mp he
  refine ⟨n, ?_⟩
  change restrictField N l = fieldHeightEquiv N ((n : ℝ) * unsignedPeriod)
    (restrictField N k) at hn
  have hres := congrArg (restrictField W) hn
  rw [P202.restrict_restrict hNV hWN, restrict_fieldHeightEquiv hWN,
    P202.restrict_restrict hNU hWN] at hres
  exact hres

theorem CellReading.agree_of_common_domain
    {U V N W : Window} {c b : ℝ} {k : Fld U} {l : Fld V}
    {Γ Δ : ST3.LoopCollection}
    (hΓ : CellReading U c k Γ) (hΔ : CellReading V b l Δ)
    (hNU : N ≤ U) (hNV : N ≤ V) (hWN : W ≤ N)
    (hW : S43.BoundedDisk W)
    {s t : List ℕ} (hs : ActiveNode U c k s) (ht : ActiveNode V b l t)
    (hWs : (nodeState U c k s).1 = W)
    (hWt : (nodeState V b l t).1 = W)
    (he : reduceField unsignedPeriod (restrictField N k) =
      reduceField unsignedPeriod (restrictField N l)) :
    localCollection (onSphere W) Γ = localCollection (onSphere W) Δ := by
  obtain ⟨n, hn⟩ := restrict_shift_of_reduce_eq hNU hNV hWN he
  apply localCollection_eq_of_common_domain hΓ.read hΔ.read (hΓ.period n)
    hΓ.height hΔ.height hW hs ht
      (Prod.ext hWs rfl) (Prod.ext hWt rfl) hn

theorem CellReading.agree_inside_common_domain
    {U V N W : Window} {c b : ℝ} {k : Fld U} {l : Fld V}
    {Γ Δ : ST3.LoopCollection}
    (hΓ : CellReading U c k Γ) (hΔ : CellReading V b l Δ)
    (hNU : N ≤ U) (hNV : N ≤ V) (hWN : W ≤ N)
    (hW : S43.BoundedDisk W)
    {s t : List ℕ} (hs : ActiveNode U c k s) (ht : ActiveNode V b l t)
    (hWs : (nodeState U c k s).1 = W)
    (hWt : (nodeState V b l t).1 = W)
    (he : reduceField unsignedPeriod (restrictField N k) =
      reduceField unsignedPeriod (restrictField N l))
    {A : Set ST3.Sphere} (hA : A ⊆ onSphere W) :
    localCollection A Γ = localCollection A Δ :=
  localCollection_eq_on_smaller hA
    (hΓ.agree_of_common_domain hΔ hNU hNV hWN hW hs ht hWs hWt he)

#print axioms s43_ae_cellReading
#print axioms restrict_shift_of_reduce_eq
#print axioms CellReading.agree_inside_common_domain

end CriticalFK.P38
