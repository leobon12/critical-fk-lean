import CriticalFK.P46CoordinateGroup
import CriticalFK.P03RegularChart

/-! Relatively compact compatible coordinate patches around a point shared by
two spherical Möbius charts. -/
noncomputable section
open Set Filter Topology IGBlueprint
namespace CriticalFK.P03

theorem mobius_common_patch (f g : ST2.Sphere ≃ₜ ST2.Sphere)
    (hf : ST2.IsMobius f) (hg : ST2.IsMobius g)
    (A : Set ST2.Sphere) (hA : IsOpen A) (x y : ℂ)
    (hxy : f (pt x) = g (pt y)) (hx : f (pt x) ∈ A) :
    ∃ (U V : Window) (ψ : ℂ → ℂ),
      MoT.ConfOnto ψ V U ∧
      IsCompact (closure (U : Set ℂ)) ∧ IsCompact (closure (V : Set ℂ)) ∧
      (f ∘ pt) '' closure (U : Set ℂ) ⊆ A ∧
      (g ∘ pt) '' closure (V : Set ℂ) ⊆ A ∧
      x ∈ (U : Set ℂ) ∧ y ∈ (V : Set ℂ) ∧
      ∀ z ∈ (V : Set ℂ), f (pt (ψ z)) = g (pt z) := by
  obtain ⟨a, b, c, d, hdet, ht⟩ :=
    P46.isMobius_trans f.symm g (P48.isMobius_symm f hf) hg
  let ψ := P10.mobiusLocal a b c d
  let W := P10.mobiusWindow c d
  have hc : MoT.Conf ψ W ⊤ := P10.mobiusLocal_conf a b c d hdet
  have hyf : P10.frac a b c d (pt y) = pt x := by
    change ST2.fractional a b c d (pt y) = pt x
    rw [← ht]
    change f.symm (g (pt y)) = pt x
    rw [← hxy, Homeomorph.symm_apply_apply]
  have hyW : y ∈ (W : Set ℂ) := (P10.frac_finite hyf).1
  have hψy : ψ y = x := (P10.frac_finite hyf).2
  have he (z : ℂ) (hz : z ∈ (W : Set ℂ)) : f (pt (ψ z)) = g (pt z) := by
    have hz' := ht (pt z)
    change f.symm (g (pt z)) = P10.frac a b c d (pt z) at hz'
    rw [P10.frac_pt, if_neg hz] at hz'
    have hh := congrArg f hz'
    simpa only [ψ, P10.mobiusLocal, Homeomorph.apply_symm_apply] using hh.symm
  have hopen : IsOpen ((W : Set ℂ) ∩ (g ∘ pt) ⁻¹' A) :=
    W.isOpen.inter (hA.preimage (g.continuous.comp OnePoint.continuous_coe))
  have hyN : y ∈ (W : Set ℂ) ∩ (g ∘ pt) ⁻¹' A :=
    ⟨hyW, by change g (pt y) ∈ A; rwa [← hxy]⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hyN)
  let V := P02.disk y (r / 2)
  have hVcl : closure (V : Set ℂ) = Metric.closedBall y (r / 2) :=
    closure_ball y (half_pos hr).ne'
  have hsub : closure (V : Set ℂ) ⊆ (W : Set ℂ) ∩ (g ∘ pt) ⁻¹' A := by
    rw [hVcl]
    exact (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  have hVW : V ≤ W := fun _ hz => (hsub (subset_closure hz)).1
  have hcV : MoT.Conf ψ V ⊤ :=
    ⟨hc.diff.mono hVW, hc.inj.mono hVW, fun _ _ => trivial⟩
  let U : Window := ⟨ψ '' (V : Set ℂ),
    SmallGammaGeodesics.CC.isOpen_image_conf V.isOpen hcV.diff hcV.inj⟩
  have hVc : IsCompact (closure (V : Set ℂ)) := by
    rw [hVcl]
    exact isCompact_closedBall _ _
  have hψc : ContinuousOn ψ (closure (V : Set ℂ)) :=
    hc.diff.continuousOn.mono (fun _ hz => (hsub hz).1)
  have hIc := hVc.image_of_continuousOn hψc
  have hUcl : closure (U : Set ℂ) ⊆ ψ '' closure (V : Set ℂ) :=
    closure_minimal (image_mono subset_closure) hIc.isClosed
  refine ⟨U, V, ψ, ⟨hcV.diff, hcV.inj.bijOn_image⟩,
    hIc.of_isClosed_subset isClosed_closure hUcl, hVc, ?_, ?_, ?_,
    Metric.mem_ball_self (half_pos hr), fun z hz => he z (hVW hz)⟩
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hUcl hw
    change f (pt (ψ z)) ∈ A
    rw [he z (hsub hz).1]
    exact (hsub hz).2
  · rintro _ ⟨z, hz, rfl⟩
    exact (hsub hz).2
  · exact ⟨y, Metric.mem_ball_self (half_pos hr), hψy⟩

end CriticalFK.P03
