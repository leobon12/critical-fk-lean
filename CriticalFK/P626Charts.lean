import CriticalFK.P615Inner

/-! P626: normalized charts and the outer marked point for a disk cut.
These are deterministic facts and do not assert existence of loop lengths. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT

namespace CriticalFK.P626
open S49 ST3

/-- A ring chart is a conformal map into every window containing its image. -/
theorem ringChart_conf {r : ℝ} {U K : Set ℂ} {p : ℂ} {a : ℂ → ℂ}
    (ha : RingChart r U K p a) {W : Window} (hU : U ⊆ points W) :
    Conf a (ringWin r) W := by
  constructor <;> rw [P615.points_ringWin]
  · exact ha.hol
  · exact ha.inj.mono subset_union_left
  · exact fun z hz => hU (ha.image ▸ mem_image_of_mem a hz)

/-- The same physical chart restricts to any smaller collar. -/
theorem ringChart_conf_collar {r s : ℝ} {U K : Set ℂ} {p : ℂ} {a : ℂ → ℂ}
    (ha : RingChart r U K p a) {W : Window} (hU : U ⊆ points W)
    (hrs : r ≤ s) : Conf a (ringWin s) W := by
  have hsub : ring s ⊆ ring r := fun z hz => ⟨hrs.trans_lt hz.1, hz.2⟩
  constructor <;> rw [P615.points_ringWin]
  · exact ha.hol.mono hsub
  · exact ha.inj.mono (hsub.trans subset_union_left)
  · exact fun z hz => hU (ha.image ▸ mem_image_of_mem a (hsub hz))

/-- The outer boundary mark is attained at a point on the inner circle of the
annular chart. In particular the source filter in `LoopHole.outer` is the
correct one, even though the total chart has arbitrary values off its ring. -/
theorem fullChart_mark {r : ℝ} {U K : Set ℂ} {p : ℂ} {a : ℂ → ℂ}
    (ha : P615.FullChart r U K p a) :
    ∃ q : ℂ, ‖q‖ = r ∧ a q = 1 ∧
      Tendsto (fun u => pt (a u)) (𝓝[ring ‖q‖] q) (𝓝 (pt 1)) := by
  obtain ⟨q, hq, he⟩ := ha.low.surjOn (by simp : (1 : ℂ) ∈ Metric.sphere 0 1)
  have hqn : ‖q‖ = r := by simpa using hq
  have hqc : q ∈ P615.cring r := ⟨hqn.ge, hqn.le.trans ha.radius.2.le⟩
  have ht : Tendsto a (𝓝[ring r] q) (𝓝 (a q)) :=
    (ha.full q hqc).mono (fun z hz => ⟨hz.1.le, hz.2.le⟩)
  refine ⟨q, hqn, he, ?_⟩
  rw [hqn, ← he]
  exact OnePoint.continuous_coe.continuousAt.tendsto.comp ht

/-- Both normalized charts and the source of the outer mark exist at every
point of a simple loop in the punctured disk that surrounds the origin. -/
theorem disk_charts {L : Loop} (hs : L.IsSimple)
    (hsub : L.trace ⊆ pt '' points pWin) (h0 : S08.surroundsZero L)
    {p : ℂ} (hp : p ∈ flat L.trace) :
    ∃ (q : ℂ) (a b : ℂ → ℂ),
      RingChart ‖q‖ (outside pWin L) (flat L.trace) p a ∧
      Tendsto (fun u => pt (a u)) (𝓝[ring ‖q‖] q) (𝓝 (pt 1)) ∧
      RingChart 0 (inside L) (flat L.trace) p b := by
  have hinf : pole ∉ L.trace := by
    intro h
    obtain ⟨z, _, hz⟩ := hsub h
    exact OnePoint.coe_ne_infty z hz
  obtain ⟨b, hb⟩ := P615.exists_inner hs hinf h0 hp
  obtain ⟨r, a, ha⟩ := P615.exists_outer hs hsub h0 hp
  obtain ⟨q, hq, _, hlim⟩ := fullChart_mark ha
  exact ⟨q, a, b, hq.symm ▸ ha.toRingChart, hlim, hb⟩

end CriticalFK.P626

#print axioms CriticalFK.P626.disk_charts
