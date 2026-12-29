import CriticalFK.P938Read
import CriticalFK.P612Rims
import CriticalFK.P626Hole

/-! P1051, 1: the ring chart `a` of the outside of a loop, as a Borel function of the loop and the root. The map `1/a` on the ring `|q| ≤ |u| ≤ 1`, extended
to `|u| ≤ |q|` as a cone, is an injective continuous map `c` of the closed disk. The set of (inverted loop, inverted root, `q`, `c`) is Borel and its
sections have at most one point. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology Metric IGBlueprint
namespace CriticalFK.P1051
open S49 ST3 P615 P938 LQGMetric.JordanMap InteractingSLE.WangWu

local instance : PolishSpace Loop := loop_polish

/-- A map on the closed disk, continued to the plane. -/
def ev (c : Cmap) (z : ℂ) : ℂ := c (clamp z)

theorem ev_ext (c : Cmap) {z : ℂ} (hz : z ∈ Kc) : ev c z = ext c z := by
  rw [ev, clamp_of hz, ext_of c hz]

theorem ev_mk (c : Cmap) {z : ℂ} (hz : z ∈ Kc) : ev c z = c ⟨z, hz⟩ := by rw [ev, clamp_of hz]

theorem continuous_ev : Continuous fun x : Cmap × ℂ => ev x.1 x.2 :=
  ContinuousEval.continuous_eval.comp (continuous_fst.prodMk (clamp.continuous.comp continuous_snd))

theorem ev_cont (c : Cmap) : Continuous (ev c) := continuous_ev.comp (continuous_const.prodMk continuous_id)

theorem ev_inj {c : Cmap} (h : Function.Injective c) : InjOn (ev c) Kc := by
  intro u hu v hv e
  rw [ev_mk c hu, ev_mk c hv] at e
  exact congrArg Subtype.val (h e)

/-- (Loop, root) and (point of the inner circle, chart). -/
def graphO : Set ((Loop × ℂ) × (ℂ × Cmap)) :=
  {x | (0 < ‖x.2.1‖ ∧ ‖x.2.1‖ < 1) ∧ Function.Injective x.2.2 ∧
    (∀ s : ℚ, ‖x.2.1‖ < (s : ℝ) → DifferentiableOn ℂ (ext x.2.2) (ring s)) ∧ ev x.2.2 x.2.1 = 1 ∧ ev x.2.2 1 = x.1.2 ∧
    (∀ v : ℂ, ∀ s : Icc (0 : ℝ) 1, ‖v‖ ≤ 1 → ev x.2.2 ((s : ℝ) * (‖x.2.1‖ * v)) = (s : ℝ) * ev x.2.2 (‖x.2.1‖ * v)) ∧
    (∀ v : ℂ, ‖v‖ = 1 → ‖ev x.2.2 (‖x.2.1‖ * v)‖ = 1) ∧
    (∀ s ∈ rim1, pt (x.2.2 s) ∈ x.1.1.trace) ∧ x.1.1.trace ⊆ (fun s => pt (x.2.2 s)) '' rim1}

theorem measurableSet_graphO : MeasurableSet graphO := by
  have m1 : Measurable fun x : (Loop × ℂ) × (ℂ × Cmap) => (x.1.1, x.2.2) := measurable_fst.fst.prodMk measurable_snd.snd
  have mn : Measurable fun x : (Loop × ℂ) × (ℂ × Cmap) => ‖x.2.1‖ := measurable_snd.fst.norm
  have me : ∀ g : ℂ → ℂ, Continuous g → Continuous fun x : ℂ × Cmap => ev x.2 (g x.1) := fun g hg =>
    continuous_ev.comp (continuous_snd.prodMk (hg.comp continuous_fst))
  have h3 : MeasurableSet {x : (Loop × ℂ) × (ℂ × Cmap) | ∀ s : ℚ, ‖x.2.1‖ < (s : ℝ) → DifferentiableOn ℂ (ext x.2.2) (ring s)} := by
    simp only [ofPred_forall]
    refine MeasurableSet.iInter fun s => ?_
    by_cases hs : 0 ≤ (s : ℝ)
    · have hsub : ring s ⊆ Kc := fun z hz => mem_closedBall_zero_iff.2 hz.2.le
      have h := ((isClosed_hol (isOpen_ring s) hsub).measurableSet).preimage (measurable_snd.snd : Measurable fun x : (Loop × ℂ) × (ℂ × Cmap) => x.2.2)
      have e : {x : (Loop × ℂ) × (ℂ × Cmap) | ‖x.2.1‖ < (s : ℝ) → DifferentiableOn ℂ (ext x.2.2) (ring s)} =
          {x | ‖x.2.1‖ < (s : ℝ)}ᶜ ∪ (fun x : (Loop × ℂ) × (ℂ × Cmap) => x.2.2) ⁻¹' {b : Cmap | DifferentiableOn ℂ (ext b) (ring s)} := by
        ext x; simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage]; tauto
      rw [e]
      exact (measurableSet_lt mn measurable_const).compl.union h
    · have e : {x : (Loop × ℂ) × (ℂ × Cmap) | ‖x.2.1‖ < (s : ℝ) → DifferentiableOn ℂ (ext x.2.2) (ring s)} = univ :=
        eq_univ_of_forall fun x hx => absurd ((norm_nonneg _).trans hx.le) hs
      rw [e]; exact MeasurableSet.univ
  have h6 : IsClosed {x : ℂ × Cmap | ∀ v : ℂ, ∀ s : Icc (0 : ℝ) 1, ‖v‖ ≤ 1 →
      ev x.2 ((s : ℝ) * (‖x.1‖ * v)) = (s : ℝ) * ev x.2 (‖x.1‖ * v)} := by
    simp only [ofPred_forall]
    refine isClosed_iInter fun v => isClosed_iInter fun s => isClosed_iInter fun _ => ?_
    exact isClosed_eq (me (fun q => (s : ℝ) * (‖q‖ * v)) (by fun_prop)) (continuous_const.mul (me (fun q => ‖q‖ * v) (by fun_prop)))
  have h7 : IsClosed {x : ℂ × Cmap | ∀ v : ℂ, ‖v‖ = 1 → ‖ev x.2 (‖x.1‖ * v)‖ = 1} := by
    simp only [ofPred_forall]
    refine isClosed_iInter fun v => isClosed_iInter fun _ => ?_
    exact isClosed_eq (me (fun q => ‖q‖ * v) (by fun_prop)).norm continuous_const
  exact ((measurableSet_lt measurable_const mn).inter (measurableSet_lt mn measurable_const)).inter <|
    (measurableSet_inj.preimage measurable_snd.snd).inter <| h3.inter <|
    (measurableSet_eq_fun ((me id continuous_id).measurable.comp measurable_snd) measurable_const).inter <|
    (measurableSet_eq_fun ((me (fun _ => 1) continuous_const).measurable.comp measurable_snd) measurable_fst.snd).inter <|
    (h6.measurableSet.preimage measurable_snd).inter <| (h7.measurableSet.preimage measurable_snd).inter <|
    ((measurableSet_on rim1).preimage m1).inter ((measurableSet_in rim1_compact).preimage m1)

section facts
variable {M : Loop} {p q : ℂ} {c : Cmap}

theorem one_mem : (1 : ℂ) ∈ Kc := by simp

theorem low_mem (h : ((M, p), (q, c)) ∈ graphO) {v : ℂ} (hv : ‖v‖ ≤ 1) : (‖q‖ : ℂ) * v ∈ Kc := by
  have h1 : ‖q‖ < 1 := h.1.2
  rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, norm_norm]
  nlinarith [norm_nonneg v, norm_nonneg q]

/-- On the small disk the modulus is multiplied by `1/|q|`. -/
theorem low_norm (h : ((M, p), (q, c)) ∈ graphO) {u : ℂ} (hu : ‖u‖ ≤ ‖q‖) : ‖ev c u‖ = ‖u‖ / ‖q‖ := by
  have r0 : 0 < ‖q‖ := h.1.1
  have h6 := h.2.2.2.2.2.1
  have h7 := h.2.2.2.2.2.2.1
  change ∀ v : ℂ, ∀ s : Icc (0 : ℝ) 1, ‖v‖ ≤ 1 → ev c ((s : ℝ) * (‖q‖ * v)) = (s : ℝ) * ev c (‖q‖ * v) at h6
  change ∀ v : ℂ, ‖v‖ = 1 → ‖ev c (‖q‖ * v)‖ = 1 at h7
  have key : ∀ (v : ℂ) (s : Icc (0 : ℝ) 1), ‖v‖ = 1 → ((s : ℝ) : ℂ) * (‖q‖ * v) = u → ‖ev c u‖ = ‖u‖ / ‖q‖ := by
    rintro v s hv rfl
    rw [h6 v s hv.le, norm_mul, h7 v hv, norm_mul, norm_mul, hv, Complex.norm_real, Complex.norm_real, norm_norm]
    field_simp
  rcases eq_or_ne u 0 with rfl | hu0
  · exact key 1 ⟨0, by simp⟩ (by simp) (by simp)
  · have n0 : 0 < ‖u‖ := norm_pos_iff.2 hu0
    refine key (u / ‖u‖) ⟨‖u‖ / ‖q‖, by positivity, (div_le_one r0).2 hu⟩ (by simp [n0.ne']) ?_
    have : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast n0.ne'
    have : (‖q‖ : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
    push_cast; field_simp

/-- The small disk covers the unit disk. -/
theorem low_surj (h : ((M, p), (q, c)) ∈ graphO) : closedBall (0 : ℂ) 1 ⊆ ev c '' closedBall 0 ‖q‖ := by
  have r0 : 0 < ‖q‖ := h.1.1
  have rne : (‖q‖ : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
  have hn : ∀ v : ℂ, ‖(‖q‖ : ℂ) * v‖ = ‖q‖ * ‖v‖ := fun v => by rw [norm_mul, Complex.norm_real, norm_norm]
  have hle : ∀ v ∈ Kc, ‖(‖q‖ : ℂ) * v‖ ≤ ‖q‖ := fun v hv => by
    rw [hn]; exact mul_le_of_le_one_right r0.le (mem_closedBall_zero_iff.1 hv)
  let f : ℂ → ℂ := fun v => ev c (‖q‖ * v)
  have fc : ContinuousOn f Kc := ((ev_cont c).comp (by fun_prop)).continuousOn
  have fi : InjOn f Kc := fun u hu v hv e => mul_left_cancel₀ rne
    (ev_inj h.2.1 (low_mem h (mem_closedBall_zero_iff.1 hu)) (low_mem h (mem_closedBall_zero_iff.1 hv)) e)
  have f0 : f 0 = 0 := by
    have := low_norm h (u := 0) (by simp)
    rw [norm_zero, zero_div, norm_eq_zero] at this
    show ev c (‖q‖ * 0) = 0
    rw [mul_zero, this]
  have hJ : IsJordanCurve (f '' sphere 0 1) := ⟨f, fc.mono sphere_subset_closedBall, fi.mono sphere_subset_closedBall, rfl⟩
  have hs : Disjoint (ball (0 : ℂ) 1) (f '' sphere 0 1) := by
    refine disjoint_left.2 ?_
    rintro _ hx ⟨v, hv, rfl⟩
    have h1 : ‖f v‖ = 1 := h.2.2.2.2.2.2.1 v (by simpa using hv)
    rw [mem_ball_zero_iff, h1] at hx; exact lt_irrefl _ hx
  have h0 : (0 : ℂ) ∈ jordanIn (f '' sphere 0 1) := by
    rw [← cell_eq fc fi]; exact ⟨0, by simp, f0⟩
  have h1 : ball (0 : ℂ) 1 ⊆ f '' ball 0 1 := by
    rw [cell_eq fc fi, ← InteractingSLE.Foundations.ThetaCurve.connectedComponentIn_eq_jordanIn hJ h0]
    exact (convex_ball (0 : ℂ) 1).isPreconnected.subset_connectedComponentIn (by simp) hs.subset_compl_right
  have h2 : f '' ball 0 1 ⊆ ev c '' closedBall 0 ‖q‖ := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, mem_closedBall_zero_iff.2 (hle v (ball_subset_closedBall hv)), rfl⟩
  have h3 : IsClosed (ev c '' closedBall 0 ‖q‖) := ((isCompact_closedBall _ _).image (ev_cont c)).isClosed
  rw [← closure_ball (0 : ℂ) one_ne_zero]
  exact closure_minimal (h1.trans h2) h3

theorem edge_flat (h : ((M, p), (q, c)) ∈ graphO) : ev c '' S04.boundaryCircle = flat M.trace := by
  obtain ⟨-, -, -, -, -, -, -, h8, h9⟩ := h
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hK : u ∈ Kc := mem_closedBall_zero_iff.2 (show ‖u‖ = 1 from hu).le
    rw [ev_mk c hK]; exact h8 ⟨u, hK⟩ hu
  · intro hz
    obtain ⟨s, hs, e⟩ := h9 (show pt z ∈ _ from hz)
    exact ⟨s, hs, by rw [ev_mk c s.2]; exact OnePoint.coe_injective e⟩

/-- The region of the chart. -/
def region (M : Loop) : Set ℂ := jordanIn (flat M.trace) \ closedBall 0 1

theorem graphO_ring (h : ((M, p), (q, c)) ∈ graphO) : RingChart ‖q‖ (region M) (flat M.trace) p (ev c) := by
  have he := edge_flat h
  have hi := ev_inj h.2.1
  have hc := ev_cont c
  have r1 : ‖q‖ < 1 := h.1.2
  have r0 : 0 < ‖q‖ := h.1.1
  have hsub : ring ‖q‖ ∪ S04.boundaryCircle ⊆ Kc := by
    rw [ring_union_circle r1]; intro z hz; simpa using hz.2
  refine ⟨h.1.imp_left le_of_lt, ?_, hc.continuousOn, hi.mono hsub, ?_, he, h.2.2.2.2.1⟩
  · intro z hz
    obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn hz.1
    have hd := h.2.2.1 s hs1
    have hz' : z ∈ ring s := ⟨hs2, hz.2⟩
    have h2 : DifferentiableAt ℂ (ext c) z := (hd z hz').differentiableAt ((isOpen_ring _).mem_nhds hz')
    refine (h2.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(isOpen_ring (s : ℝ)).mem_nhds hz'] with w hw
    exact ev_ext c (mem_closedBall_zero_iff.2 hw.2.le)
  · have hb : ev c '' ball 0 1 = jordanIn (flat M.trace) := by rw [cell_eq hc.continuousOn hi, ← circle_eq, he]
    rw [region, ← hb]
    ext w; constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨mem_image_of_mem _ (mem_ball_zero_iff.2 hu.2), fun hw => ?_⟩
      obtain ⟨v, hv, e⟩ := low_surj h hw
      rw [mem_closedBall_zero_iff] at hv
      have := hi (mem_closedBall_zero_iff.2 (hv.trans r1.le)) (mem_closedBall_zero_iff.2 hu.2.le) e
      rw [this] at hv
      exact absurd hu.1 (not_lt.2 hv)
    · rintro ⟨⟨u, hu, rfl⟩, hw⟩
      refine ⟨u, ⟨?_, mem_ball_zero_iff.1 hu⟩, rfl⟩
      by_contra hn
      refine hw (mem_closedBall_zero_iff.2 ?_)
      rw [low_norm h (not_lt.1 hn)]
      exact (div_le_one r0).2 (not_lt.1 hn)

theorem graphO_unique (x : Loop × ℂ) (e e' : ℂ × Cmap) (h : (x, e) ∈ graphO) (h' : (x, e') ∈ graphO) : e = e' := by
  obtain ⟨M, p⟩ := x
  obtain ⟨q, c⟩ := e
  obtain ⟨q', c'⟩ := e'
  have r0 : 0 < ‖q‖ := h.1.1
  have r1 : ‖q‖ < 1 := h.1.2
  have hK : cring ‖q‖ ⊆ Kc := fun z hz => mem_closedBall_zero_iff.2 hz.2
  obtain ⟨hr, hE⟩ := chart_unique (graphO_ring h) (ev_cont c).continuousOn ((ev_inj h.2.1).mono hK) (graphO_ring h')
  rw [hr] at hE
  -- equality on the closed ring
  have hE1 : EqOn (ev c') (ev c) (cring ‖q‖) := by
    have h1 : cring ‖q‖ ⊆ closure (ring ‖q‖) := fun z hz => IGBlueprint.Lib.GrownRing.subset_closure_ann r0 r1 hz
    exact fun z hz => (hE.mono subset_union_left).closure (ev_cont c') (ev_cont c) (h1 hz)
  have hE2 : ∀ z ∈ Kc, ev c' z = ev c z := by
    intro z hz
    rcases le_total ‖q‖ ‖z‖ with hl | hl
    · exact hE1 ⟨hl, mem_closedBall_zero_iff.1 hz⟩
    · rcases eq_or_ne z 0 with rfl | hz0
      · have a1 := low_norm h (u := 0) (by simp)
        have a2 := low_norm h' (u := 0) (by simp)
        rw [norm_zero, zero_div, norm_eq_zero] at a1 a2
        rw [a1, a2]
      · have n0 : 0 < ‖z‖ := norm_pos_iff.2 hz0
        have hz1 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast n0.ne'
        have hq1 : (‖q‖ : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
        have hv : ‖z / (‖z‖ : ℂ)‖ = 1 := by simp [n0.ne']
        let s : Icc (0 : ℝ) 1 := ⟨‖z‖ / ‖q‖, by positivity, (div_le_one r0).2 hl⟩
        have ez : ((s : ℝ) : ℂ) * (‖q‖ * (z / ‖z‖)) = z := by
          show ((‖z‖ / ‖q‖ : ℝ) : ℂ) * _ = z
          push_cast; field_simp
        have a1 := h.2.2.2.2.2.1 (z / ‖z‖) s hv.le
        have a2 := h'.2.2.2.2.2.1 (z / ‖z‖) s hv.le
        change ev c ((s : ℝ) * (‖q‖ * (z / ‖z‖))) = _ * ev c (‖q‖ * (z / ‖z‖)) at a1
        change ev c' ((s : ℝ) * (‖q'‖ * (z / ‖z‖))) = _ * ev c' (‖q'‖ * (z / ‖z‖)) at a2
        rw [hr] at a2
        rw [ez] at a1 a2
        have hn : ‖(‖q‖ : ℂ) * (z / ‖z‖)‖ = ‖q‖ := by rw [norm_mul, hv, mul_one, Complex.norm_real, norm_norm]
        rw [a1, a2, hE1 ⟨hn.ge, hn.trans_le r1.le⟩]
  have hc : c = c' := by
    ext u
    have := hE2 u u.2
    rw [ev_mk c' u.2, ev_mk c u.2] at this
    exact this.symm
  have b1 : ev c q = 1 := h.2.2.2.1
  have b2 : ev c' q' = 1 := h'.2.2.2.1
  subst hc
  refine Prod.ext (ev_inj h.2.1 (mem_closedBall_zero_iff.2 r1.le) (mem_closedBall_zero_iff.2 (hr.trans_le r1.le)) (b1.trans b2.symm)) rfl

end facts

theorem exists_chartO : MeasurableSet (Prod.fst '' graphO) ∧ ∃ f : Loop × ℂ → ℂ × Cmap, Measurable f ∧ ∀ x e, (x, e) ∈ graphO → f x = e := by
  have : Nonempty (ℂ × Cmap) := ⟨(0, 0)⟩
  exact graph_measurable measurableSet_graphO graphO_unique Prod.snd measurable_snd

def domO : Set (Loop × ℂ) := Prod.fst '' graphO
theorem measurableSet_domO : MeasurableSet domO := exists_chartO.1
/-- **The chart of the outside** (inverted, with the point `q`). -/
def chartO : Loop × ℂ → ℂ × Cmap := exists_chartO.2.choose
theorem measurable_chartO : Measurable chartO := exists_chartO.2.choose_spec.1
theorem chartO_eq {x : Loop × ℂ} {e : ℂ × Cmap} (h : (x, e) ∈ graphO) : chartO x = e := exists_chartO.2.choose_spec.2 x e h
theorem chartO_mem {x : Loop × ℂ} (h : x ∈ domO) : (x, chartO x) ∈ graphO := by
  obtain ⟨⟨y, b⟩, hb, rfl⟩ := h
  show (y, chartO y) ∈ graphO
  rw [chartO_eq hb]; exact hb

end CriticalFK.P1051
