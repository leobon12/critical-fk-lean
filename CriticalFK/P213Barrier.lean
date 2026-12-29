import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N6_6Region

/-! P213: a simple chord of the half-plane from `0` to `∞` which stays away from two opposite real
points separates the two of them. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
namespace CriticalFK.P213
open IGBlueprint IGBlueprint.Lib

/-- The two half-disks around `a` and `-a`. -/
def ears (a r : ℝ) : Set ℂ := H ∩ (ball (a : ℂ) r ∪ ball (-(a : ℂ)) r)

theorem isOpen_H' : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

theorem isOpen_ears (a r : ℝ) : IsOpen (ears a r) := isOpen_H'.inter (isOpen_ball.union isOpen_ball)

theorem half_ball_preconnected (b : ℂ) (r : ℝ) : IsPreconnected (H ∩ ball b r) :=
  ((convex_halfSpace_im_gt 0).inter (convex_ball b r)).isPreconnected

theorem mem_closure_half_ball {b r : ℝ} (hr : 0 < r) : (b : ℂ) ∈ closure (H ∩ ball (b : ℂ) r) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have h : 0 < min ε r / 2 := by positivity
  refine ⟨b + (min ε r / 2 : ℝ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
  · show 0 < (_ : ℂ).im
    simpa using ⟨hε, hr⟩
  · rw [mem_ball, dist_eq_norm]
    simp only [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h]
    linarith [min_le_right ε r, lt_min hε hr]
  · rw [dist_comm, dist_eq_norm]
    simp only [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h]
    linarith [min_le_left ε r, lt_min hε hr]

/-- **The chord separates the two half-disks which it avoids.** -/
theorem barrier {c : Curve} (hc : N4_5I.Good c) {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (h1 : a ∉ c.realTrace) (h2 : -a ∉ c.realTrace) (hd : Disjoint c.finiteTrace (ears a r))
    {S : Set ℂ} (hS : IsPreconnected S) (hSH : S ⊆ H \ c.finiteTrace)
    (hp : (S ∩ ball (a : ℂ) r).Nonempty) (hm : (S ∩ ball (-(a : ℂ)) r).Nonempty) : False := by
  obtain ⟨hs, h0, h1', hin, hrec⟩ := hc
  obtain ⟨z, hzS, hzb⟩ := hp
  obtain ⟨w, hwS, hwb⟩ := hm
  set A := connectedComponentIn (H \ c.finiteTrace) z with hA
  obtain ⟨p, hp, hpA⟩ := N4_5H.all_pocket hs h0 h1' hin hrec (A := A) ⟨z, hSH hzS, rfl⟩
  have hSA : S ⊆ A := hS.subset_connectedComponentIn hzS hSH
  have hzA := hSA hzS
  have hwA := hSA hwS
  have key : ∀ b : ℝ, H ∩ ball (b : ℂ) r ⊆ ears a r → ∀ v ∈ A, v ∈ ball (b : ℂ) r →
      realPt b ∈ closure (onSphere p.dom) := by
    intro b hb v hv hvb
    have hvH : v ∈ H \ c.finiteTrace := connectedComponentIn_subset _ _ hv
    have hsub : H ∩ ball (b : ℂ) r ⊆ A := by
      have := (half_ball_preconnected (b : ℂ) r).subset_connectedComponentIn (F := H \ c.finiteTrace) (x := v) ⟨hvH.1, hvb⟩
        (fun u hu => ⟨hu.1, fun ht => Set.disjoint_left.1 hd ht (hb hu)⟩)
      rwa [← connectedComponentIn_eq hv] at this
    have hcl : (b : ℂ) ∈ closure A := closure_mono hsub (mem_closure_half_ball hr)
    have : pt (b : ℂ) ∈ closure (pt '' A) :=
      image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, hcl, rfl⟩
    rw [hpA] at this
    exact this
  have side : ∀ b : ℝ, b ∉ c.realTrace → realPt b ∈ closure (onSphere p.dom) → 0 < p.side.sign * b := by
    intro b hb hcl
    rcases N6_6Region.closed_cases hp hcl with h | h | ⟨t, -, ht⟩
    · obtain ⟨u, hu, he⟩ := (N6_6Region.dom_in hp h).1
      have : u = (b : ℂ) := OnePoint.coe_injective he
      subst this
      exact absurd (show (0 : ℝ) < ((b : ℂ)).im from hu) (by simp)
    · obtain ⟨u, hu, he⟩ := hp.2.2.2.2.2.1 h
      have : (u : ℂ) = (b : ℂ) := OnePoint.coe_injective he
      rw [← Complex.ofReal_injective this]
      exact hu
    · exact (hb (by change realPt b ∈ c.trace; rw [← ht]; exact N9_8.run_mem_trace c t)).elim
  have k1 := side a h1 (key a (fun u hu => ⟨hu.1, Or.inl hu.2⟩) z hzA hzb)
  have k2 := side (-a) h2 (key (-a) (fun u hu => ⟨hu.1, Or.inr (by simpa using hu.2)⟩) w hwA (by simpa using hwb))
  nlinarith

end CriticalFK.P213
