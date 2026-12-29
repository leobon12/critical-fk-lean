import CriticalFK.P615Same
import CriticalFK.P612Loops
import MoT.S03S2A

/-! P612: uniqueness of the inside chart and decorated inside of a cut. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P612
open S49 ST3
open InteractingSLE.WangWu

theorem exists_closed_inner {L : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace)
    (h0 : S08.surroundsZero L) {p : ℂ} (hpL : p ∈ flat L.trace) :
    ∃ a, RingChart 0 (inside L) (flat L.trace) p a ∧
      ContinuousOn a (P615.cring 0) ∧ InjOn a (P615.cring 0) := by
  have hJ := P39.planeTrace_jordan hs hp
  have h0' : (0 : ℂ) ∈ jordanIn (P39.planeTrace L) := by
    rw [← P615.flat_interior hs hp]; exact h0
  obtain ⟨φ, hc, hi, hd, hz, hb, hS, -⟩ := P482.normalized_map hJ h0'
  have hsub : ring 0 ∪ S04.boundaryCircle ⊆ closedBall (0 : ℂ) 1 := by
    rw [P615.ring_union_circle one_pos]; intro z hz; simpa using hz.2
  have hr : ring 0 ⊆ ball (0 : ℂ) 1 := by
    rw [P615.ring_zero]; exact diff_subset
  obtain ⟨c, hcn, h⟩ := P615.turn_chart (r := 0) (U := inside L)
    (L := flat L.trace) (by norm_num) (hd.mono hr) (hc.mono hsub)
    (hi.mono hsub) (by
      rw [P615.ring_zero, (hi.mono ball_subset_closedBall).image_diff_subset
        (by simp), hb, image_singleton, hz, inside, P615.flat_interior hs hp])
    (by rw [P615.circle_eq, hS, P615.flat_trace]) hpL
  have hm : MapsTo (fun z : ℂ => c * z) (P615.cring 0) (closedBall 0 1) := by
    intro z hz
    rw [mem_closedBall_zero_iff, norm_mul, hcn, one_mul]
    exact hz.2
  refine ⟨_, h, hc.comp (by fun_prop) hm, ?_⟩
  intro z hz w hw he
  exact mul_left_cancel₀ (norm_ne_zero_iff.1 (by rw [hcn]; norm_num))
    (hi (hm hz) (hm hw) he)

theorem inner_chart_unique {L : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace)
    (h0 : S08.surroundsZero L) {p : ℂ} {a b : ℂ → ℂ}
    (ha : RingChart 0 (inside L) (flat L.trace) p a)
    (hb : RingChart 0 (inside L) (flat L.trace) p b) :
    EqOn a b (ring 0 ∪ S04.boundaryCircle) := by
  have hpL : p ∈ flat L.trace := by
    rw [← ha.edge, ← ha.root]
    exact mem_image_of_mem a (by show ‖(1 : ℂ)‖ = 1; simp)
  obtain ⟨c, hc, hcc, hci⟩ := exists_closed_inner hs hp h0 hpL
  exact (P615.chart_unique hc hcc hci ha).2.trans
    (P615.chart_unique hc hcc hci hb).2.symm

theorem atInfinity_injOn {a : ℂ → ℂ} {A : Set ℂ} (ha : InjOn a A) :
    InjOn (atInfinity a) (pt '' A) := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ he
  exact congrArg pt (ha hz hw (OnePoint.coe_injective he))

theorem atInfinity_eqOn {a b : ℂ → ℂ} {A : Set ℂ} (h : EqOn a b A) :
    EqOn (atInfinity a) (atInfinity b) (pt '' A) := by
  rintro _ ⟨z, hz, rfl⟩
  exact congrArg pt (h hz)

/-- At a fixed loop root the inside field and every loop multiplicity are fixed. -/
theorem core_unique {W : Window} {ρ : Sph} {h : Fld W} {Γ : LoopCollection}
    {L : Loop} {p : ℂ} {O O' : Rim} {I I' : Core}
    (H : LoopHole W ρ h Γ L p O I) (H' : LoopHole W ρ h Γ L p O' I') :
    I = I' := by
  have hp : pole ∉ L.trace := by
    intro hp
    obtain ⟨z, -, he⟩ := H.sub hp
    exact OnePoint.coe_ne_infty z he
  obtain ⟨a, ha, hIa, hLa, -⟩ := H.inner
  obtain ⟨b, hb, hIb, hLb, -⟩ := H'.inner
  have he := inner_chart_unique H.simple hp H.around ha hb
  apply Prod.ext
  · rw [hIa, hIb]
    apply S03S2.chg_congr'
    rw [P615.points_ringWin]
    exact he.mono subset_union_left
  · exact loopsBy_unique (atInfinity_injOn (hb.inj.mono subset_union_left))
      (loopsBy_congr (atInfinity_eqOn (he.mono subset_union_left)) hLa) hLb

end CriticalFK.P612
