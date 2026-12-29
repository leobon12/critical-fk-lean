import CriticalFK.P2085Pair
import CriticalFK.P2087
import CriticalFK.P1899Rel
import CriticalFK.P1964Loops

/-! P2027, part 2: **rims which miss the balls.** For a caller of the shell and its image at the prototype the rims are the same curve (`rim_match`), so if the rim at the prototype misses the balls,
then both lengths live in the complement of the balls (`caller_off`, `root_off`). -/
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open IGBlueprint hiding Ends Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2027
open I01 P701 P1622 K13 P1990 P1998 P2085 S11 P223
open P1897 (bk af mvC mvC_fits mvC_embed)

/-- The complement of the balls, as a window. -/
def offBall (S : Finset ℂ) (ρ : ℝ) : Window :=
  ⟨(⋃ s ∈ S, Metric.closedBall s ρ)ᶜ,(S.finite_toSet.isClosed_biUnion fun s _ => Metric.isClosed_closedBall).isOpen_compl⟩

theorem offBall_disjoint (S : Finset ℂ) (ρ : ℝ) : ∀ s ∈ S, Disjoint (Metric.closedBall s ρ) (offBall S ρ : Set ℂ) := fun s hs =>
  disjoint_left.2 fun v hv hw => hw (mem_biUnion hs hv)

theorem off_or {S : Finset ℂ} {ρ : ℝ} {p : Sph} (h : p ∉ onSphere (offBall S ρ)) : p = pole ∨ p ∈ P1899.balls S ρ := by
  by_cases hp : p = pole
  · exact .inl hp
  obtain ⟨v,rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp
  exact .inr (mem_image_of_mem _ (by_contra fun hv => h ⟨v,hv,rfl⟩))

variable {z a : ℂ} {q q' : QuantumChart} {D : Window}

/-- The rims are the same curve. -/
theorem rim_match (ha : a ≠ 0) (h : Fits q D) (h' : Fits q' (bk z a D)) {w : ℂ} (hw : ‖w‖ = 1) : ∃ v, ‖v‖ = 1 ∧ affineSphere z a (q'.embed v) = q.embed w := by
  obtain ⟨v,hv,e⟩ := circle_same (mvC_fits z ha q.disk h) h' hw
  refine ⟨v,hv,?_⟩
  rw [e, mvC_embed, aff_same ha, Homeomorph.apply_symm_apply]

/-- A set which the rim meets in the pole at most has no length. -/
theorem lng_null (h : Fits q D) (g : GoodDisk q.disk) {A : Set Sph} (hA : MeasurableSet A) (h0 : ∀ w, ‖w‖ = 1 → q.embed w ∈ A → q.embed w = pole) : lng q A = 0 := by
  refine measure_mono_null (t := {pole} ∪ (A \ {pole})) (fun p hp => ?_) (measure_union_null (lng_atom h g _) ?_)
  · by_cases e : p = pole
    · exact .inl e
    · exact .inr ⟨hp,e⟩
  · by_contra hn
    obtain ⟨w,hw,h1⟩ := lng_circle g (hA.diff (measurableSet_singleton _)) hn
    exact h1.2 (h0 w hw h1.1)

/-- If the rim of the image misses the balls, both lengths live off the balls. -/
theorem both_off (ha : a ≠ 0) (h : Fits q D) (h' : Fits q' (bk z a D)) (g : GoodDisk q.disk) (g' : GoodDisk q'.disk) {S : Finset ℂ} {ρ : ℝ}
    (hr : ∀ v, ‖v‖ = 1 → q'.embed v ≠ pole → q'.embed v ∉ P1899.balls S ρ) :
    lng q (onSphere (seen z a (offBall S ρ)))ᶜ = 0 ∧ lng q' (onSphere (offBall S ρ))ᶜ = 0 := by
  have key : ∀ v, ‖v‖ = 1 → q'.embed v ∉ onSphere (offBall S ρ) → q'.embed v = pole := fun v hv hn =>
    (off_or hn).resolve_right fun hb => by
      by_cases hp : q'.embed v = pole
      · rw [hp] at hb; obtain ⟨u,-,hu⟩ := hb; exact OnePoint.coe_ne_infty u hu
      · exact hr v hv hp hb
  refine ⟨lng_null h g (meas_onSphere _).compl fun w hw hn => ?_,lng_null h' g' (meas_onSphere _).compl key⟩
  obtain ⟨v,hv,e⟩ := rim_match ha h h' hw
  rw [← e] at hn ⊢
  rw [key v hv fun h1 => hn ((aff_mem ha _ _).2 h1)]; rfl

/-- The rim lies in the frontier of the region. -/
theorem rim_frontier (h : Fits q D) {v : ℂ} (hv : ‖v‖ = 1) : q.embed v ∈ frontier (q.embed '' IGBlueprint.D) := by
  have h1 : v ∈ closure (Metric.ball (0 : ℂ) 1) := by rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]; exact hv.le
  refine ⟨image_closure_subset_closure_image q.continuous_embed (mem_image_of_mem _ h1),fun h2 => ?_⟩
  obtain ⟨w,hw,e⟩ := interior_subset h2
  have hw' : ‖w‖ < 1 := mem_D.1 hw
  have := h.2 (mem_cB.2 hw'.le) (mem_cB.2 hv.le) e
  rw [this, hv] at hw'; exact lt_irrefl _ hw'

/-- The rim of a side of a wall lies on the wall, up to the pole. -/
theorem rim_wall {R : S10.Wall} (hR : R.Valid) {s : _} (h : Fits q (S10.sideWindow R s)) {v : ℂ} (hv : ‖v‖ = 1) (hp : q.embed v ≠ pole) : q.embed v ∈ R.loop.trace := by
  have h1 : q.embed v ∈ closure (onSphere (S10.sideWindow R s)) := by
    rw [← P231.closed_image h]; exact mem_image_of_mem _ (mem_cB.2 hv.le)
  have e := P209.points_sideWindow hR s
  have h2 : onSphere (S10.sideWindow R s) ⊆ R.side s := by
    rintro _ ⟨u,hu,rfl⟩
    have : u ∈ pt ⁻¹' R.side s := e ▸ hu
    exact this
  have h3 := closure_mono h2 h1
  rw [(P1964.side_frontier hR s).2] at h3
  refine h3.resolve_left fun h4 => ?_
  obtain ⟨u,hu⟩ := OnePoint.ne_infty_iff_exists.1 hp
  have h5 : u ∈ points (S10.sideWindow R s) := by rw [e]; show pt u ∈ R.side s; rw [show pt u = q.embed v from hu]; exact h4
  have h6 : pt u ∈ q.embed '' IGBlueprint.D := h.mem_iff.2 h5
  rw [show pt u = q.embed v from hu] at h6
  obtain ⟨w,hw,e⟩ := h6
  have hw' : ‖w‖ < 1 := mem_D.1 hw
  have := h.2 (mem_cB.2 hw'.le) (mem_cB.2 hv.le) e
  rw [this, hv] at hw'; exact lt_irrefl _ hw'

end CriticalFK.P2027
