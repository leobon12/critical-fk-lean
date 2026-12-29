import CriticalFK.P615ChartMeas
import CriticalFK.P615MapSets
import CriticalFK.P612Charts
import CriticalFK.P612Laws

/-! P938, 1: the chart of the inside of a loop is a Borel function of the loop and the root. The chart is an element of `C(closed disk, ℂ)`; the set of
(loop, root, chart) is Borel and its sections have at most one point. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology Metric IGBlueprint
namespace CriticalFK.P938
open S49 ST3 P615 LQGMetric.JordanMap InteractingSLE.WangWu

abbrev Kc : Set ℂ := closedBall (0 : ℂ) 1
abbrev Cmap := C(Kc, ℂ)

local instance : PolishSpace Loop := loop_polish
local instance : PolishSpace LoopCollection := collection_polish

/-- The unit circle in the closed disk. -/
def rim1 : Set Kc := {s | ‖(s : ℂ)‖ = 1}

theorem rim1_compact : IsCompact rim1 := (isClosed_eq (by fun_prop) continuous_const).isCompact

theorem ext_rim (b : Cmap) : ext b '' S04.boundaryCircle = b '' rim1 := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu1 : ‖u‖ = 1 := hu
    have h : u ∈ Kc := by simp [hu1]
    exact ⟨⟨u, h⟩, hu1, (ext_of b h).symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, hu, ext_of b u.2⟩

/-- Loop, root and chart. -/
def graph : Set ((Loop × ℂ) × Cmap) :=
  {x | Function.Injective x.2 ∧ DifferentiableOn ℂ (ext x.2) (ball 0 1) ∧ ext x.2 0 = 0 ∧ ext x.2 1 = x.1.2 ∧
    (∀ s ∈ rim1, pt (x.2 s) ∈ x.1.1.trace) ∧ x.1.1.trace ⊆ (fun s => pt (x.2 s)) '' rim1}

theorem measurableSet_graph : MeasurableSet graph := by
  have m1 : Measurable fun x : (Loop × ℂ) × Cmap => (x.1.1, x.2) := measurable_fst.fst.prodMk measurable_snd
  exact (measurableSet_inj.preimage measurable_snd).inter <|
    ((isClosed_hol isOpen_ball ball_subset_closedBall).measurableSet.preimage measurable_snd).inter <|
    (measurableSet_eq_fun ((measurable_ext 0).comp measurable_snd) measurable_const).inter <|
    (measurableSet_eq_fun ((measurable_ext 1).comp measurable_snd) measurable_fst.snd).inter <|
    ((measurableSet_on rim1).preimage m1).inter ((measurableSet_in rim1_compact).preimage m1)

theorem ext_injOn {b : Cmap} (h : Function.Injective b) : InjOn (ext b) Kc := by
  intro u hu v hv e
  rw [ext_of b hu, ext_of b hv] at e
  exact congrArg Subtype.val (h e)

/-- The image of the open disk is the component of 0 off the curve. -/
theorem image_ball {f : ℂ → ℂ} {T : Set ℂ} (hc : ContinuousOn f Kc) (hi : InjOn f Kc) (hd : DifferentiableOn ℂ f (ball 0 1))
    (h0 : f 0 = 0) (hT : f '' sphere 0 1 = T) : f '' ball 0 1 = connectedComponentIn Tᶜ 0 := by
  have hb : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hoff : f '' ball 0 1 ⊆ Tᶜ := by
    rintro _ ⟨u, hu, rfl⟩ hh
    rw [← hT] at hh
    obtain ⟨v, hv, e⟩ := hh
    have := hi (sphere_subset_closedBall hv) (ball_subset_closedBall hu) e
    subst this
    rw [mem_ball_zero_iff] at hu; rw [mem_sphere_zero_iff_norm] at hv; linarith
  have h0' : (0 : ℂ) ∈ f '' ball 0 1 := ⟨0, hb, h0⟩
  apply Subset.antisymm
  · exact ((convex_ball (0 : ℂ) 1).isPreconnected.image f (hc.mono ball_subset_closedBall)).subset_connectedComponentIn h0' hoff
  · have ho : IsOpen (f '' ball 0 1) := Lib.N24_3Fin.isOpen_image isOpen_ball hd (hi.mono ball_subset_closedBall)
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset ho
      ⟨0, mem_connectedComponentIn (hoff h0'), h0'⟩ ?_
    rintro z ⟨hz, hzc⟩
    have hK : IsClosed (f '' Kc) := ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hc).isClosed
    obtain ⟨u, hu, rfl⟩ := closure_minimal (image_mono ball_subset_closedBall) hK hz
    refine ⟨u, ?_, rfl⟩
    by_contra hn
    have hs : u ∈ sphere (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff] at hu; rw [mem_ball_zero_iff, not_lt] at hn
      exact mem_sphere_zero_iff_norm.2 (le_antisymm hu hn)
    exact connectedComponentIn_subset _ _ hzc (hT ▸ mem_image_of_mem f hs)

theorem cring_zero : cring 0 = Kc := by ext z; simp [cring]

theorem graph_edge {L : Loop} {p : ℂ} {b : Cmap} (h : ((L, p), b) ∈ graph) : ext b '' S04.boundaryCircle = flat L.trace := by
  rw [ext_rim]
  ext z
  constructor
  · rintro ⟨s, hs, rfl⟩; exact h.2.2.2.2.1 s hs
  · intro hz
    obtain ⟨s, hs, e⟩ := h.2.2.2.2.2 (show pt z ∈ _ from hz)
    exact ⟨s, hs, OnePoint.coe_injective e⟩

theorem graph_ring {L : Loop} {p : ℂ} {b : Cmap} (h : ((L, p), b) ∈ graph) :
    RingChart 0 (connectedComponentIn (flat L.trace)ᶜ 0 \ {0}) (flat L.trace) p (ext b) := by
  have he := graph_edge h
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  change ext b 0 = 0 at h3
  have hi : InjOn (ext b) Kc := ext_injOn h1
  have hc := ext_continuousOn b
  have hsub : ring 0 ∪ S04.boundaryCircle ⊆ Kc := by
    rw [ring_union_circle one_pos]; intro z hz; simpa using hz.2
  have hr : ring 0 ⊆ ball (0 : ℂ) 1 := by rw [ring_zero]; exact sdiff_subset
  refine ⟨by norm_num, h2.mono hr, hc.mono hsub, hi.mono hsub, ?_, he, h4⟩
  rw [← image_ball hc hi h2 h3 (by rw [← circle_eq]; exact he), ring_zero,
    (hi.mono ball_subset_closedBall).image_sdiff_subset (by simp), image_singleton, h3]

theorem graph_unique (x : Loop × ℂ) (b b' : Cmap) (h : (x, b) ∈ graph) (h' : (x, b') ∈ graph) : b = b' := by
  obtain ⟨L, p⟩ := x
  have hi : InjOn (ext b) (cring 0) := by rw [cring_zero]; exact ext_injOn h.1
  have hc : ContinuousOn (ext b) (cring 0) := by rw [cring_zero]; exact ext_continuousOn b
  have he := (chart_unique (graph_ring h) hc hi (graph_ring h')).2
  have z1 : ext b 0 = 0 := h.2.2.1
  have z2 : ext b' 0 = 0 := h'.2.2.1
  ext u
  have hu : (u : ℂ) ∈ Kc := u.2
  rw [← ext_of b hu, ← ext_of b' hu]
  by_cases h0 : (u : ℂ) = 0
  · rw [h0, z1, z2]
  · refine (he ?_).symm
    rw [mem_edge one_pos]
    exact ⟨norm_pos_iff.2 h0, mem_closedBall_zero_iff.1 hu⟩

theorem exists_chart : MeasurableSet (Prod.fst '' graph) ∧ ∃ f : Loop × ℂ → Cmap, Measurable f ∧ ∀ x b, (x, b) ∈ graph → f x = b := by
  have : Nonempty Cmap := ⟨0⟩
  exact graph_measurable measurableSet_graph graph_unique Prod.snd measurable_snd

/-- Loops and roots with a chart. -/
def dom : Set (Loop × ℂ) := Prod.fst '' graph
theorem measurableSet_dom : MeasurableSet dom := exists_chart.1
/-- **The chart of the inside.** -/
def chartOf : Loop × ℂ → Cmap := exists_chart.2.choose
theorem measurable_chartOf : Measurable chartOf := exists_chart.2.choose_spec.1
theorem chartOf_mem {x : Loop × ℂ} (h : x ∈ dom) : (x, chartOf x) ∈ graph := by
  obtain ⟨⟨y, b⟩, hb, rfl⟩ := h
  have := exists_chart.2.choose_spec.2 y b hb
  show (y, chartOf y) ∈ graph
  rw [show chartOf y = b from this]; exact hb

/-- Simple loops around 0 have charts at all roots. -/
theorem mem_dom {L : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace) (h0 : S08.surroundsZero L) {p : ℂ} (hpL : p ∈ flat L.trace) :
    (L, p) ∈ dom := by
  have hJ := P39.planeTrace_jordan hs hp
  have h0' : (0 : ℂ) ∈ jordanIn (P39.planeTrace L) := by rw [← flat_interior hs hp]; exact h0
  obtain ⟨φ, hc, hi, hd, hz, hb, hS, -⟩ := P482.normalized_map hJ h0'
  have hpS : p ∈ φ '' sphere 0 1 := by rw [hS]; exact hpL
  obtain ⟨c, hc1, rfl⟩ := hpS
  rw [mem_sphere_zero_iff_norm] at hc1
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc1]; exact one_ne_zero)
  have hm : ∀ r : ℝ, MapsTo (fun u => c * u) (closedBall (0 : ℂ) r) (closedBall 0 r) := fun r u hu => by
    simpa [hc1] using hu
  have hmb : MapsTo (fun u => c * u) (ball (0 : ℂ) 1) (ball 0 1) := fun u hu => by simpa [hc1] using hu
  have hcc : ContinuousOn (fun u => φ (c * u)) Kc := hc.comp (by fun_prop) (hm 1)
  have hee : ∀ {u : ℂ}, u ∈ Kc → ext (ofOn _ hcc) u = φ (c * u) := fun hu => ext_ofOn hcc hu
  refine ⟨((L, φ c), ofOn _ hcc), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro u v e
    exact Subtype.ext (mul_left_cancel₀ hc0 (hi (hm 1 u.2) (hm 1 v.2) e))
  · exact (hd.comp (by fun_prop) hmb).congr fun u hu => hee (ball_subset_closedBall hu)
  · show ext (ofOn _ hcc) 0 = 0
    rw [hee (by simp), mul_zero, hz]
  · show ext (ofOn _ hcc) 1 = φ c
    rw [hee (by simp), mul_one]
  · intro s hs
    show φ (c * s) ∈ P39.planeTrace L
    rw [← hS]
    exact mem_image_of_mem φ (mem_sphere_zero_iff_norm.2 (by rw [norm_mul, hc1, one_mul]; exact hs))
  · intro z hzL
    induction z using OnePoint.rec with
    | infty => exact absurd hzL hp
    | coe z =>
      have : z ∈ φ '' sphere 0 1 := by rw [hS]; exact hzL
      obtain ⟨v, hv, rfl⟩ := this
      rw [mem_sphere_zero_iff_norm] at hv
      have h1 : ‖c⁻¹ * v‖ = 1 := by rw [norm_mul, norm_inv, hc1, hv]; norm_num
      refine ⟨⟨c⁻¹ * v, mem_closedBall_zero_iff.2 h1.le⟩, h1, ?_⟩
      show pt (φ (c * (c⁻¹ * v))) = _
      rw [mul_inv_cancel_left₀ hc0]; rfl

theorem chart_inner {L : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace) (h0 : S08.surroundsZero L) {p : ℂ} (hpL : p ∈ flat L.trace) :
    RingChart 0 (inside L) (flat L.trace) p (ext (chartOf (L, p))) := by
  have h := graph_ring (chartOf_mem (mem_dom hs hp h0 hpL))
  have hJ := P39.planeTrace_jordan hs hp
  have h0' : (0 : ℂ) ∈ jordanIn (P39.planeTrace L) := by rw [← flat_interior hs hp]; exact h0
  have e : connectedComponentIn (flat L.trace)ᶜ 0 = flat (loopInterior L) :=
    (InteractingSLE.Foundations.ThetaCurve.connectedComponentIn_eq_jordanIn hJ h0').trans (flat_interior hs hp).symm
  rw [e] at h
  exact h

end CriticalFK.P938
