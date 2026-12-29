import CriticalFK.P37Defs
import MoT.Pf.S01_M2
import QuantumZipper.Proofs.Complex.TopoDegree

noncomputable section
open Set Topology
namespace CriticalFK.P37
namespace LogObstruction

/-- The logarithm on a punctured sphere, expressed without a choice of chart. -/
theorem punctured_log (x : Sphere) (g : Sphere → ℂ) (hg : Continuous g)
    (hzero : ∀ z, g z = 0 → z = x) :
    ∃ L : ({x}ᶜ : Set Sphere) → ℂ, Continuous L ∧
      ∀ z, Complex.exp (L z) = g z.val := by
  obtain ⟨ψ, hψ, hr⟩ := MoT.Pf.S01_M2.exists_chart x
  let e : ℂ ≃ₜ ({x}ᶜ : Set Sphere) :=
    hψ.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)
  have he (z : ℂ) : (e z).val = ψ z := rfl
  obtain ⟨F, hF⟩ := MoT.Pf.S01_M2.exists_log_lift
    (⟨g ∘ ψ, hg.comp hψ.continuous⟩ : C(ℂ, ℂ)) (by
      intro z hz
      have hx : ψ z ∈ ({x}ᶜ : Set Sphere) := hr ▸ mem_range_self z
      exact hx (hzero _ hz))
  refine ⟨F ∘ e.symm, F.continuous.comp e.symm.continuous, ?_⟩
  intro z
  rw [Function.comp_apply, hF]
  change g (ψ (e.symm z)) = g z.val
  rw [← he, e.apply_symm_apply]

/-- A continuous complex function on the sphere cannot have a unique zero
and a continuous right inverse on a neighborhood of that zero. This is the
local degree obstruction needed below; it requires no orientation choice. -/
theorem no_unique_zero_section (g : Sphere → ℂ) (hg : Continuous g)
    (x : Sphere) (hzero : ∀ z, g z = 0 → z = x) (hx : g x = 0)
    (r : ℝ) (hr : 0 < r) (s : Metric.ball (0 : ℂ) r → Sphere)
    (hs : Continuous s) (hsec : ∀ z, g (s z) = z.val) : False := by
  obtain ⟨L, hL, hexp⟩ := punctured_log x g hg hzero
  let γ := QuantumZipper.CA.Topo.circleLoop (r / 2)
  have hγ (t : unitInterval) : γ t ∈ Metric.ball (0 : ℂ) r := by
    simp only [Metric.mem_ball, dist_zero_right, γ,
      QuantumZipper.CA.Topo.circleLoop, ContinuousMap.coe_mk,
      norm_circleMap_zero, abs_of_pos (half_pos hr)]
    linarith
  let c : unitInterval → Metric.ball (0 : ℂ) r := fun t => ⟨γ t, hγ t⟩
  have hc : Continuous c := γ.continuous.subtype_mk _
  have hn (t : unitInterval) : s (c t) ≠ x := by
    intro h
    have := hsec (c t)
    rw [h, hx] at this
    exact QuantumZipper.CA.Topo.circleLoop_ne_zero (ne_of_gt (half_pos hr)) t this.symm
  let d : unitInterval → ({x}ᶜ : Set Sphere) := fun t => ⟨s (c t), hn t⟩
  have hd : Continuous d := (hs.comp hc).subtype_mk _
  have hclose : γ 0 = γ 1 := by
    simp only [γ, QuantumZipper.CA.Topo.circleLoop, ContinuousMap.coe_mk,
      Set.Icc.coe_zero, Set.Icc.coe_one]
    simpa using (periodic_circleMap 0 (r / 2) 0).symm
  have hdclose : d 0 = d 1 := by
    apply Subtype.ext
    exact congrArg s (Subtype.ext hclose)
  have hdeg := QuantumZipper.CA.Topo.loopDeg_eq_of_lift γ
    (QuantumZipper.CA.Topo.circleLoop_ne_zero (ne_of_gt (half_pos hr))) hclose
    (hL.comp hd) (fun t => (hexp (d t)).trans (hsec (c t)))
  simp only [Function.comp_apply] at hdeg
  rw [QuantumZipper.CA.Topo.loopDeg_circle (ne_of_gt (half_pos hr)),
    hdclose, sub_self] at hdeg
  simp only [Int.cast_one, one_mul] at hdeg
  exact QuantumZipper.CA.Topo.two_pi_I_ne_zero' hdeg.symm

theorem no_unique_zero_open_section (g : Sphere → ℂ) (hg : Continuous g)
    (x : Sphere) (hzero : ∀ z, g z = 0 → z = x) (hx : g x = 0)
    (V : Set ℂ) (hV : IsOpen V) (hV0 : 0 ∈ V) (s : V → Sphere)
    (hs : Continuous s) (hsec : ∀ z, g (s z) = z.val) : False := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV 0 hV0
  exact no_unique_zero_section g hg x hzero hx r hr
    (s ∘ Set.inclusion hball) (hs.comp (continuous_inclusion hball))
    (fun z => hsec (Set.inclusion hball z))

theorem no_unique_zero_local_homeomorph (g : Sphere → ℂ) (hg : Continuous g)
    (x : Sphere) (hzero : ∀ z, g z = 0 → z = x) (hx : g x = 0)
    (U : Set Sphere) (V : Set ℂ) (hV : IsOpen V) (hxU : x ∈ U)
    (e : U ≃ₜ V) (he : ∀ u, (e u).val = g u.val) : False := by
  apply no_unique_zero_open_section g hg x hzero hx V hV
    (by rw [← hx, ← he ⟨x, hxU⟩]; exact (e ⟨x, hxU⟩).property)
    (Subtype.val ∘ e.symm) (continuous_subtype_val.comp e.symm.continuous)
  intro z
  simpa using (he (e.symm z)).symm

end LogObstruction
end CriticalFK.P37
