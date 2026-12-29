import CriticalFK.P1109Shift

/-! The carpet of every counted wall in every lift normalized at another wall. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1109
open S10 P801 P1013 P1077

theorem layer_of_good {J : AuxiliaryField} {V : S10.Wall} (hV : V.Valid)
    {h k : PlaneField} (hh : IsRealLift J h) (hk : LiftAtWall J V k)
    (hg : (V, k) ∈ Good) (s : Side) :
    (physicalLayer h V s).trace =
      (twoValued (sideWindow V s) (V.datum s) (2 * heightGap) (2 * heightGap)
        (restrictField (sideWindow V s) k)).trace := by
  obtain ⟨j, hj⟩ := P209.real_lifts hh hk.1
  obtain ⟨φ, hφ, -⟩ := P205.exists_mass_one (0 : ℂ) (show (0 : ℝ) < 1 by norm_num)
  have hm : realSideMean h V s = V.datum s + (j : ℝ) * commonPeriod := by
    rw [realSideMean_change hV hh hk.1 hk hφ s, normalized_mean hV hk s, hj φ, hφ]
    ring
  have he : h = P38.fieldHeightEquiv ⊤ ((j : ℝ) * commonPeriod) k := by
    apply Lib.N25_2.fld_ext
    intro ψ
    rw [P38.fieldHeightEquiv_apply]
    exact hj ψ
  have h1 := hg s j
  rw [shifted_zero] at h1
  unfold physicalLayer
  rw [hm, he]
  exact h1

/-- The statement of the plan. -/
theorem Gap1_of : CriticalFK.P1077.Gap1 := by
  intro hF _ _ p Q hQ L hL he hj
  have hP := hQ.2.2.2.2.2
  have hg := ae_wallCampbell_iff.1 (good_campbell hF hP.2.2.2.2 hL hj)
  have hl := ae_wallCampbell_iff.1 hP.2.1
  have hc := ae_wallCampbell_iff.1 hP.2.2.2.1
  have he' := ae_wallCampbell_iff.1 he
  apply ae_wallCampbell_iff.2
  filter_upwards [hQ.2.2.1, hg, hl, hc, he'] with x hx hg hl hc he W hW V hV s
  have hk := hl V hV
  have hgood := hg V hV
  rw [he V hV] at hgood
  have hh : IsRealLift x.1 (L (x, W)) := by rw [he W hW]; exact (hl W hW).1
  rw [layer_of_good (hx.1.1 V hV).1 hh hk hgood s]
  exact hc V hV s

#print axioms Gap1_of
end CriticalFK.P1109
