import CriticalFK.P38BoundaryHeight
import CriticalFK.P38CellAgreement

/-! A common cell has the same physical boundary height, after the same
constant shift as the field. Consequently the exact inner loop agreement
does not need a separate hypothesis aligning the labels. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P38
open MoT.S05M2

theorem boundary_average_mass (n : ℕ) :
    (∫ z, asTest hWin (thinTest (Lib.N62_5Fin.tst (0, 1)) n) z) = 1 := by
  have hi : (((0 : ℚ), (1 : ℚ)).1 : ℝ) < ((0 : ℚ), (1 : ℚ)).2 := by norm_num
  obtain ⟨K, hK, hKH, _, hs, hm⟩ := (Lib.N62_5Fin.exists_test hi).choose_spec
  have he : Lib.N62_5Fin.tst (0, 1) = (Lib.N62_5Fin.exists_test hi).choose :=
    dif_pos hi
  rw [← he] at hs hm
  have hs' := Lib.N62_1Fin.thin_sub hK hKH hs n
  have hI := Lib.N59_2Fin.integral_thin_mul (Lib.N62_5Fin.tst (0, 1)) n (fun _ => 1)
  simp only [one_mul] at hI
  calc _ = ∫ z, thinTest (Lib.N62_5Fin.tst (0, 1)) n z :=
      integral_congr_ae (Filter.Eventually.of_forall (Lib.N59_2Fin.asTest_thin hs'))
    _ = 1 := hI.trans hm

theorem boundary_average_shift {k : HField} {c d : ℝ}
    (hk : k ∈ Lib.N62_5Fin.Avg (0, 1) c) :
    fieldHeightEquiv hWin d k ∈ Lib.N62_5Fin.Avg (0, 1) (c + d) := by
  change Tendsto _ atTop (𝓝 c) at hk
  change Tendsto _ atTop (𝓝 (c + d))
  convert hk.add_const d using 1
  funext n
  rw [fieldHeightEquiv_apply, boundary_average_mass, mul_one]

theorem BoundaryHeight.shift {U : Window} {c d : ℝ} {k : Fld U}
    (hk : BoundaryHeight U c k) : BoundaryHeight U (c + d) (fieldHeightEquiv U d k) := by
  intro n hn
  have hf := boundaryChart_conformal hn
  have hm : MapsTo (boundaryChart U (S10.rationalPoint n)) (points hWin) (points U) :=
    fun z hz => cpt_sub _ _ (hf.2.mapsTo hz)
  have he : pullAdd hWin (boundaryChart U (S10.rationalPoint n)) (fun _ => 0)
      (fieldHeightEquiv U d k) = fieldHeightEquiv hWin d
        (pullAdd hWin (boundaryChart U (S10.rationalPoint n)) (fun _ => 0) k) :=
    Lib.N21_2.pullAdd_shift_window hf.1 hf.2.injOn hm continuousOn_const k d
  rw [he]
  exact boundary_average_shift (hk n hn)

theorem BoundaryHeight.unique {U : Window} (hU : S43.BoundedDisk U)
    {a b : ℝ} {k : Fld U} (ha : BoundaryHeight U a k) (hb : BoundaryHeight U b k) :
    a = b := by
  obtain ⟨f, hf⟩ := P25.exists_chart hU
  have hne : (points U).Nonempty :=
    ⟨f Complex.I, hf.2.mapsTo (by change 0 < Complex.I.im; norm_num)⟩
  obtain ⟨n, hn⟩ := P202.denseRange_rationalPoint.exists_mem_open U.isOpen hne
  have hd := boundedDisk_disky hU hn
  exact Lib.N62_5Fin.avg_unique (ha n hd) (hb n hd)

theorem boundaryHeight_eq_of_field_shift {U : Window} (hU : S43.BoundedDisk U)
    {a b d : ℝ} {k l : Fld U} (ha : BoundaryHeight U a k) (hb : BoundaryHeight U b l)
    (he : l = fieldHeightEquiv U d k) : b = a + d := by
  rw [he] at hb
  exact hb.unique hU ha.shift

theorem localCollection_eq_of_common_domain
    {U V W : Window} {c b a a' d : ℝ} {k : Fld U} {l : Fld V}
    {Γ Δ : ST3.LoopCollection}
    (hΓ : ∀ t, ActiveNode U c k t →
      S43.IsNestedReadout (nodeState U c k t).1 (nodeState U c k t).2
        (restrictField (nodeState U c k t).1 k)
        (localCollection (onSphere (nodeState U c k t).1) Γ))
    (hΔ : ∀ t, ActiveNode V b l t →
      S43.IsNestedReadout (nodeState V b l t).1 (nodeState V b l t).2
        (restrictField (nodeState V b l t).1 l)
        (localCollection (onSphere (nodeState V b l t).1) Δ))
    (hh : ∀ s, ActiveNode U c k s →
      HeightCompatible d (nodeState U c k s).1 (nodeState U c k s).2
        (restrictField (nodeState U c k s).1 k))
    (ha : ∀ s, ActiveNode U c k s →
      BoundaryHeight (nodeState U c k s).1 (nodeState U c k s).2
        (restrictField (nodeState U c k s).1 k))
    (hb : ∀ t, ActiveNode V b l t →
      BoundaryHeight (nodeState V b l t).1 (nodeState V b l t).2
        (restrictField (nodeState V b l t).1 l))
    (hw : S43.BoundedDisk W)
    {s t : List ℕ} (hs : ActiveNode U c k s) (ht : ActiveNode V b l t)
    (hW : nodeState U c k s = (W, a))
    (hW' : nodeState V b l t = (W, a'))
    (hfield : restrictField W l = fieldHeightEquiv W d (restrictField W k)) :
    localCollection (onSphere W) Γ = localCollection (onSphere W) Δ := by
  have h₁ := ha s hs
  have h₂ := hb t ht
  rw [hW] at h₁
  rw [hW'] at h₂
  have he : a' = a + d := boundaryHeight_eq_of_field_shift hw h₁ h₂ hfield
  exact localCollection_eq_of_common_cell hΓ hΔ hh hs ht hW (he ▸ hW') hfield

#print axioms boundary_average_mass
#print axioms BoundaryHeight.shift
#print axioms BoundaryHeight.unique
#print axioms localCollection_eq_of_common_domain

end CriticalFK.P38
