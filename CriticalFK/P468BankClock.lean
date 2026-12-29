import CriticalFK.P468PocketShore

/-! An increasing clock on a bank, including its two endpoints. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint MoT IGBlueprint.Lib
open scoped Classical
namespace CriticalFK.P468
open P25

theorem gd_strip {F : SphereMap} (hf : Gd F) :
    StripChart F (F '' half) (F (pt 0)) (F pole) := by
  have ho : IsOpen (F '' half) := by
    rw [hf.pt_V]
    exact OnePoint.isOpenMap_coe _ hf.V_open
  refine ⟨⟨⟨⟨N1_2.isRegion_half,
    ⟨ho, N1_2.isRegion_half.2.image F (hf.cont.mono subset_closure)⟩,
    (hf.inj.mono subset_closure).bijOn_image, hf.cont.mono subset_closure, ?_⟩,
    hf.cont⟩, rfl, rfl⟩, hf.inj⟩
  intro z hz _
  have hzH : z ∈ H := by
    obtain ⟨w, hw, he⟩ := hz
    exact OnePoint.coe_injective he ▸ hw
  exact (hf.diff z hzH).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hzH)

theorem along_marks {F : SphereMap} (hf : Gd F) {s : Side} {W : Curve}
    {a b : ℝ} {u : ℝ → ℝ} (hu : RunsAlong F s W a b u) :
    F (pt 0) = W.run a ∧ F pole = W.run b :=
  S16C5.marks hf.cont (N17_2Window.continuous_run W).continuousOn
    hu.2.2.2.2.1 hu.2.2.2.2.2.1 hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.2.2.2

theorem along_bank {F : SphereMap} {s : Side} {W : Curve}
    {a b : ℝ} {u : ℝ → ℝ} (hu : RunsAlong F s W a b u) :
    bank F s = W.run '' Ioo a b := by
  obtain ⟨-, -, -, -, -, hi, he⟩ := hu
  rw [← hi, image_image]
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨r, hr, rfl⟩ := N47_2Fin.ray_sign hx
    exact ⟨r, hr, (he r hr).symm⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨_, ⟨s.sign * r, N47_2Fin.sign_ray hr, rfl⟩, he r hr⟩

theorem along_closed_bank {F : SphereMap} (hf : Gd F) {s : Side} {W : Curve}
    {a b : ℝ} {u : ℝ → ℝ} (hu : RunsAlong F s W a b u) :
    F '' closure s.physicalRay = W.run '' Icc a b := by
  have hc := N17_2Window.continuous_run W
  have hcl : closure (W.run '' Ioo a b) = W.run '' Icc a b := by
    apply Subset.antisymm
    · exact closure_minimal (image_mono Ioo_subset_Icc_self)
        (isCompact_Icc.image hc).isClosed
    · rw [← closure_Ioo hu.2.1.ne]
      exact image_closure_subset_closure_image hc
  rw [← hf.closure_image ray_closure]
  change closure (bank F s) = _
  rw [along_bank hu, hcl]

theorem along_subinterval {F : SphereMap} {s : Side} {W : Curve}
    {a b : ℝ} {u : ℝ → ℝ} (hu : RunsAlong F s W a b u)
    {X Y : ℝ} (hX : 0 < X) (hXY : X < Y) :
    F '' ((fun x => realPt (s.sign * x)) '' Ioo X Y) = W.run '' Ioo (u X) (u Y) ∧
    F '' ((fun x => realPt (s.sign * x)) '' Icc X Y) = W.run '' Icc (u X) (u Y) := by
  obtain ⟨-, -, -, hc, hm, -, he⟩ := hu
  have hsub : Icc X Y ⊆ Ioi (0 : ℝ) := fun r hr => hX.trans_le hr.1
  have hi := (hc.mono hsub).image_Ioo_of_strictMonoOn hXY.le (hm.mono hsub)
  have hj := (hc.mono hsub).image_Icc_of_monotoneOn hXY.le (hm.monotoneOn.mono hsub)
  constructor
  · rw [← hi, image_image, image_image]
    exact image_congr fun r hr => he r (hX.trans hr.1)
  · rw [← hj, image_image, image_image]
    exact image_congr fun r hr => he r (hsub hr)

end CriticalFK.P468

#print axioms CriticalFK.P468.along_subinterval
