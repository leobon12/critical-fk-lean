import CriticalFK.P189Cut
import CriticalFK.S50Defs

/-! P637: changes between charts of a sphere, including nested slit domains. -/

set_option autoImplicit false
noncomputable section
open Set IGBlueprint MoT
open scoped Classical

namespace CriticalFK.P637

/-- The coordinate cocycle on two arbitrary windows of the same sphere. -/
theorem sphere_chart_transition (h : ST2.HMinusOne)
    {M N : Sph ≃ₜ Sph} (hM : ST2.IsMobius M) (hN : ST2.IsMobius N)
    {U V : Window} {φ ρ : ℂ → ℂ} (cφ : Conf φ U ⊤) (cρ : Conf ρ V ⊤)
    (hs : ∀ z ∈ points V, ∃ w ∈ points U, N (pt (ρ z)) = M (pt (φ w))) :
    ∃ κ : ℂ → ℂ, Conf κ V U ∧
      (∀ z ∈ points V, M (pt (φ (κ z))) = N (pt (ρ z))) ∧
      chg 2 V ρ (ST2.localField 2 (ST2.recoordinate 2 h N)) =
        chg 2 V κ (chg 2 U φ (ST2.localField 2 (ST2.recoordinate 2 h M))) := by
  let T : Sph ≃ₜ Sph := N.trans M.symm
  have hT : ST2.IsMobius T := P46.isMobius_trans _ _ (P46.isMobius_symm _ hM) hN
  have hTM : T.trans M = N := by ext z; simp [T]
  let ψ := P46.planeMap T
  have key : ∀ z ∈ points V, ∃ w ∈ points U, T (pt (ρ z)) = pt (φ w) := by
    intro z hz
    obtain ⟨w, hw, he⟩ := hs z hz
    refine ⟨w, hw, ?_⟩
    change M.symm (N (pt (ρ z))) = _
    rw [he]; exact M.symm_apply_apply _
  have hψ : ∀ {z w : ℂ}, T (pt (ρ z)) = pt (φ w) → ψ (ρ z) = φ w := by
    intro z w he
    change P48.finiteCoordinate (T (pt (ρ z))) = _
    rw [he]; rfl
  let W : Window := ⟨ρ '' points V,
    QuantumZipper.CA.isOpen_image_of_injOn V.isOpen cρ.diff cρ.inj V.isOpen Subset.rfl⟩
  have cρW : Conf ρ V W := ⟨cρ.diff, cρ.inj, fun z hz => ⟨z, hz, rfl⟩⟩
  have cψ : Conf ψ W ⊤ := P46.planeMap_conf T hT fun z hz => by
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨w', -, he⟩ := key w hw
    exact ⟨φ w', trivial, he.symm⟩
  have hQ : ST2.QGamma 2 = 2 := by norm_num [ST2.QGamma]
  have step : restrictField W (ST2.localField 2 (ST2.recoordinate 2 h N)) =
      chg 2 W ψ (ST2.localField 2 (ST2.recoordinate 2 h M)) := by
    have he := P65.recoordinate_chg 2 (ST2.recoordinate (ST2.QGamma 2) h M) T hT
      (U := ⊤) (V := W) cψ fun z hz => by
        obtain ⟨w, hw, rfl⟩ := hz
        obtain ⟨w', -, he⟩ := key w hw
        rw [he]; exact congrArg pt (hψ he).symm
    rwa [P65.recoordinate_comp 2 _ M T hM hT, hTM,
      Lib.N21_2.restrictField_self, hQ] at he
  let κ : ℂ → ℂ := fun z => Function.invFunOn φ (points U) (ψ (ρ z))
  have hκ : ∀ z ∈ points V, κ z ∈ points U ∧ φ (κ z) = ψ (ρ z) := by
    intro z hz
    obtain ⟨w, hw, he⟩ := key z hz
    have hi : ψ (ρ z) ∈ φ '' points U := ⟨w, hw, (hψ he).symm⟩
    exact ⟨Function.invFunOn_mem hi, Function.invFunOn_eq hi⟩
  have cκ : Conf κ V U := by
    refine ⟨?_, fun w hw z hz he => ?_, fun z hz => (hκ z hz).1⟩
    · refine (Lib.N79_1Ring.differentiableOn_invFunOn U.isOpen cφ.diff cφ.inj).comp
        (cψ.diff.comp cρ.diff fun w hw => ⟨w, hw, rfl⟩) fun w hw => ?_
      obtain ⟨w', hw', he⟩ := key w hw
      exact ⟨w', hw', (hψ he).symm⟩
    · have he' : ψ (ρ w) = ψ (ρ z) := by rw [← (hκ w hw).2, ← (hκ z hz).2, he]
      exact cρ.inj hw hz (cψ.inj ⟨w, hw, rfl⟩ ⟨z, hz, rfl⟩ he')
  refine ⟨κ, cκ, fun z hz => ?_, ?_⟩
  · obtain ⟨w, hw, he⟩ := key z hz
    rw [(hκ z hz).2, hψ he, ← he]
    exact M.apply_symm_apply _
  · rw [← P189.chg_rest (le_top : W ≤ ⊤) cρW, step,
      chg_comp 2 cψ cρW, chg_comp 2 cφ cκ]
    exact S03S2.chg_congr' 2 (fun z hz => (hκ z hz).2.symm) _

/-- A chart of a smaller region reads the restriction of the field in a
chart of a larger region. Both fields use the official `SurfaceIn` convention. -/
theorem surface_transition {x : ST2.State} {f g : SphereMap} {u v : HField}
    (hf : S50.SurfaceIn x f u) (hg : S50.SurfaceIn x g v)
    (hs : ∀ z ∈ H, ∃ w ∈ H, g (pt z) = f (pt w)) :
    ∃ κ : ℂ → ℂ, Conf κ hWin hWin ∧
      (∀ z ∈ H, f (pt (κ z)) = g (pt z)) ∧ v = chg 2 hWin κ u := by
  obtain ⟨M, φ, hM, hφ, hiφ, ef, rfl⟩ := hf
  obtain ⟨N, ρ, hN, hρ, hiρ, eg, rfl⟩ := hg
  obtain ⟨κ, cκ, heκ, he⟩ := sphere_chart_transition x.1 hM hN
    (show Conf φ hWin ⊤ from ⟨hφ, hiφ, fun _ _ => trivial⟩)
    (show Conf ρ hWin ⊤ from ⟨hρ, hiρ, fun _ _ => trivial⟩) (by
      intro z hz
      obtain ⟨w, hw, h⟩ := hs z hz
      exact ⟨w, hw, (eg z hz).symm.trans (h.trans (ef w hw))⟩)
  exact ⟨κ, cκ, fun z hz => (ef _ (cκ.maps hz)).trans ((heκ z hz).trans (eg z hz).symm), he⟩

end CriticalFK.P637
