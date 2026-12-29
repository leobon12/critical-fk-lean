import CriticalFK.P189Cut

/-! P639, part 2: the field of a sphere read in two charts of one region. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P639

/-- The field of a sphere in the coordinate `N`. -/
def LF (H : ST2.HMinusOne) (N : ST2.Sphere ≃ₜ ST2.Sphere) : Fld ⊤ :=
  ST2.localField (ST2.QGamma 2) (ST2.recoordinate (ST2.QGamma 2) H N)

/-- If `N ∘ ρ` maps `V` into the region of the chart `M ∘ φ` of the disk, then the first field is a chart of the second one. -/
theorem chart_trans (H : ST2.HMinusOne) {M N : ST2.Sphere ≃ₜ ST2.Sphere} (hM : ST2.IsMobius M) (hN : ST2.IsMobius N)
    {φ ρ : ℂ → ℂ} {V : Window} (cφ : Conf φ dWin ⊤) (cρ : Conf ρ V ⊤)
    (h : ∀ z ∈ points V, ∃ w ∈ Metric.ball (0 : ℂ) 1, N (pt (ρ z)) = M (pt (φ w))) :
    ∃ κ : ℂ → ℂ, Conf κ V dWin ∧ (∀ z ∈ points V, M (pt (φ (κ z))) = N (pt (ρ z))) ∧
      chg 2 V ρ (LF H N) = chg 2 V κ (chg 2 dWin φ (LF H M)) := by
  have hφi : InjOn φ (Metric.ball 0 1) := by rw [← P189.points_disk]; exact cφ.inj
  have hφd : DifferentiableOn ℂ φ (Metric.ball 0 1) := by rw [← P189.points_disk]; exact cφ.diff
  let T : ST2.Sphere ≃ₜ ST2.Sphere := N.trans M.symm
  have hT : ST2.IsMobius T := P46.isMobius_trans _ _ (P46.isMobius_symm _ hM) hN
  have hTM : T.trans M = N := by ext z; simp [T]
  let ψ := P46.planeMap T
  have key : ∀ z ∈ points V, ∃ w ∈ Metric.ball (0 : ℂ) 1, T (pt (ρ z)) = pt (φ w) := fun z hz => by
    obtain ⟨w, hw, e⟩ := h z hz
    refine ⟨w, hw, ?_⟩
    change M.symm (N (pt (ρ z))) = _
    rw [e]; exact M.symm_apply_apply _
  have hψ : ∀ {z w : ℂ}, T (pt (ρ z)) = pt (φ w) → ψ (ρ z) = φ w := fun {z w} h0 => by
    change P48.finiteCoordinate (T (pt (ρ z))) = _
    rw [h0]; rfl
  let W : Window := ⟨ρ '' points V, QuantumZipper.CA.isOpen_image_of_injOn V.isOpen cρ.diff cρ.inj V.isOpen Subset.rfl⟩
  have cρW : Conf ρ V W := ⟨cρ.diff, cρ.inj, fun z hz => ⟨z, hz, rfl⟩⟩
  have cψ : Conf ψ W ⊤ := P46.planeMap_conf T hT fun z hz => by
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨w', -, e1⟩ := key w hw
    exact ⟨φ w', trivial, e1.symm⟩
  have step : restrictField W (LF H N) = chg 2 W ψ (LF H M) := by
    have h1 := P65.recoordinate_chg 2 (ST2.recoordinate (ST2.QGamma 2) H M) T hT (U := ⊤) (V := W) cψ
      fun z hz => by
        obtain ⟨w, hw, rfl⟩ := hz
        obtain ⟨w', -, e1⟩ := key w hw
        rw [e1]; exact congrArg pt (hψ e1).symm
    rwa [P65.recoordinate_comp 2 _ M T hM hT, hTM, Lib.N21_2.restrictField_self] at h1
  let κ : ℂ → ℂ := fun z => Function.invFunOn φ (Metric.ball 0 1) (ψ (ρ z))
  have hκ : ∀ z ∈ points V, κ z ∈ Metric.ball (0 : ℂ) 1 ∧ φ (κ z) = ψ (ρ z) := fun z hz => by
    obtain ⟨w', hw', e1⟩ := key z hz
    have h1 : ψ (ρ z) ∈ φ '' Metric.ball 0 1 := ⟨w', hw', (hψ e1).symm⟩
    exact ⟨Function.invFunOn_mem h1, Function.invFunOn_eq h1⟩
  have cκ : Conf κ V dWin := by
    refine ⟨?_, fun w hw z hz h0 => ?_, fun z hz => by rw [P189.points_disk]; exact (hκ z hz).1⟩
    · refine (Lib.N79_1Ring.differentiableOn_invFunOn Metric.isOpen_ball hφd hφi).comp
        (cψ.diff.comp cρ.diff fun w hw => ⟨w, hw, rfl⟩) fun w hw => ?_
      obtain ⟨w', hw', e1⟩ := key w hw
      exact ⟨w', hw', (hψ e1).symm⟩
    · have h1 : ψ (ρ w) = ψ (ρ z) := by rw [← (hκ w hw).2, ← (hκ z hz).2, h0]
      exact cρ.inj hw hz (cψ.inj ⟨w, hw, rfl⟩ ⟨z, hz, rfl⟩ h1)
  refine ⟨κ, cκ, fun z hz => ?_, ?_⟩
  · obtain ⟨w, hw, e1⟩ := key z hz
    rw [(hκ z hz).2, hψ e1, ← e1]
    exact M.apply_symm_apply _
  · rw [← P189.chg_rest (le_top : W ≤ ⊤) cρW, step, chg_comp 2 cψ cρW, chg_comp 2 cφ cκ]
    exact S03S2.chg_congr' 2 (fun z hz => (hκ z hz).2.symm) _

/-- The restriction of a chart to a smaller window. -/
theorem chg_sub {U V W : Window} (hVW : V ≤ W) {ρ : ℂ → ℂ} (hρ : Conf ρ W U) (h : Fld U) :
    restrictField V (chg 2 W ρ h) = chg 2 V ρ h := by
  have hi : Conf id V W := ⟨differentiableOn_id, injOn_id _, fun _ hz => hVW hz⟩
  rw [← S06P1B.chg_id_restrict 2 hVW, chg_comp 2 hρ hi]; rfl

end CriticalFK.P639
