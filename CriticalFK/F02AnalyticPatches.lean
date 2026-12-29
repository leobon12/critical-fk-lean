import CriticalFK.F02RadialProjection

/-! A gluing theorem for convex analytic continuation patches. The radial
condition guarantees that every overlap meets the original unit disc. -/

noncomputable section
open Complex Set Metric Filter
open scoped Topology Classical
namespace CriticalFK.F02

structure AnalyticPatch (f : ℂ → ℂ) where
  domain : Set ℂ
  isOpen : IsOpen domain
  convex : Convex ℝ domain
  radial : ∀ z ∈ domain, 1 ≤ ‖z‖ → unitProjection z ∈ domain
  value : ℂ → ℂ
  analytic : DifferentiableOn ℂ value domain
  agrees : ∀ z ∈ domain, ‖z‖ < 1 → value z = f z

namespace AnalyticPatch
variable {f : ℂ → ℂ}

theorem compatible (p q : AnalyticPatch f) : EqOn p.value q.value (p.domain ∩ q.domain) := by
  intro z hz
  obtain ⟨w, hw, hwball⟩ := open_inter_meets_unitBall p.isOpen q.isOpen p.radial q.radial ⟨z, hz⟩
  have he : p.value =ᶠ[𝓝 w] q.value := by
    filter_upwards [(p.isOpen.inter q.isOpen).mem_nhds hw, isOpen_ball.mem_nhds hwball]
      with v hv hvball
    have hn : ‖v‖ < 1 := by simpa using hvball
    exact (p.agrees v hv.1 hn).trans (q.agrees v hv.2 hn).symm
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    ((p.analytic.analyticOnNhd p.isOpen).mono inter_subset_left)
    ((q.analytic.analyticOnNhd q.isOpen).mono inter_subset_right)
    (p.convex.inter q.convex).isPreconnected hw he hz

def unionDomain (f : ℂ → ℂ) : Set ℂ := {z | ∃ p : AnalyticPatch f, z ∈ p.domain}

def glued (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if h : ∃ p : AnalyticPatch f, z ∈ p.domain then h.choose.value z else f z

theorem glued_eq (p : AnalyticPatch f) {z : ℂ} (hz : z ∈ p.domain) : glued f z = p.value z := by
  classical
  unfold glued
  have h : ∃ q : AnalyticPatch f, z ∈ q.domain := ⟨p, hz⟩
  rw [dif_pos h]
  exact compatible h.choose p ⟨h.choose_spec, hz⟩

theorem isOpen_unionDomain : IsOpen (unionDomain f) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨p, hz⟩
  exact Filter.mem_of_superset (p.isOpen.mem_nhds hz) (fun w hw => ⟨p, hw⟩)

theorem differentiableOn_glued : DifferentiableOn ℂ (glued f) (unionDomain f) := by
  rintro z ⟨p, hz⟩
  have he : glued f =ᶠ[𝓝 z] p.value :=
    Filter.mem_of_superset (p.isOpen.mem_nhds hz) (fun w hw => p.glued_eq hw)
  exact ((p.analytic z hz).differentiableAt (p.isOpen.mem_nhds hz)).congr_of_eventuallyEq
    he |>.differentiableWithinAt

theorem glued_agrees {z : ℂ} (hz : z ∈ unionDomain f) (hn : ‖z‖ < 1) : glued f z = f z := by
  obtain ⟨p, hp⟩ := hz
  exact (p.glued_eq hp).trans (p.agrees z hp hn)

def interior (hf : DifferentiableOn ℂ f (ball 0 1)) : AnalyticPatch f where
  domain := ball 0 1
  isOpen := isOpen_ball
  convex := convex_ball _ _
  radial := by
    intro z hz hn
    have hh : ‖z‖ < 1 := by simpa using hz
    exact False.elim (not_lt_of_ge hn hh)
  value := f
  analytic := hf
  agrees := by intros; rfl

def boundary {x : ℂ} {r : ℝ} (hx : ‖x‖ ≤ 1) (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (ball x r))
    (he : ∀ z ∈ ball x r, ‖z‖ < 1 → g z = f z) : AnalyticPatch f where
  domain := ball x r
  isOpen := isOpen_ball
  convex := convex_ball _ _
  radial := fun z hz hn => unitProjection_mem_ball hn hx hz
  value := g
  analytic := hg
  agrees := he

end AnalyticPatch
end CriticalFK.F02
