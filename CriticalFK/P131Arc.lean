import CriticalFK.P131Chart
import CriticalFK.P91Field

/-! P131: in the chart with the ends `a`, `b` the points of a short arc which ends at `b` are limits of
boundary points with a small right tail, if the arcs between the two ends are longer than the arc. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal
namespace CriticalFK.P131
open CriticalFK.S04 CriticalFK.S06 CriticalFK.P91

variable {a b l s : ℝ}

/-- The angle, seen from the far end, of the boundary point with the coordinate `x`. -/
def ang (a b l x : ℝ) : ℝ := 1 / 2 + Real.arctan ((b ^ 2 + 1) * (l * x + (b - a)⁻¹) - b) / Real.pi

theorem ang_mono (a b : ℝ) (hl : 0 < l) : StrictMono (ang a b l) := fun x y h => by
  have h1 : (b ^ 2 + 1) * (l * x + (b - a)⁻¹) - b < (b ^ 2 + 1) * (l * y + (b - a)⁻¹) - b := by
    have : l * x < l * y := mul_lt_mul_of_pos_left h hl
    nlinarith [sq_nonneg b]
  have h2 := div_lt_div_of_pos_right (Real.arctan_strictMono h1) Real.pi_pos
  unfold ang; linarith

theorem ang_mem (a b l x : ℝ) : ang a b l x ∈ Ioo (0 : ℝ) 1 := by
  have hp := Real.pi_pos
  set X := (b ^ 2 + 1) * (l * x + (b - a)⁻¹) - b with hX
  have h1 := Real.neg_pi_div_two_lt_arctan X
  have h2 := Real.arctan_lt_pi_div_two X
  have h3 : -(1 / 2) < Real.arctan X / Real.pi := by rw [lt_div_iff₀ hp]; linarith
  have h4 : Real.arctan X / Real.pi < 1 / 2 := by rw [div_lt_iff₀ hp]; linarith
  unfold ang; rw [← hX]; constructor <;> linarith

theorem ang_surj (a b : ℝ) (hl : 0 < l) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : ∃ x, ang a b l x = r := by
  have hp := Real.pi_pos
  have hb : b ^ 2 + 1 ≠ 0 := by positivity
  refine ⟨((Real.tan (Real.pi * (r - 1 / 2)) + b) / (b ^ 2 + 1) - (b - a)⁻¹) / l, ?_⟩
  unfold ang
  rw [mul_div_cancel₀ _ hl.ne', sub_add_cancel, mul_div_cancel₀ _ hb, add_sub_cancel_right,
    Real.arctan_tan (by nlinarith [hr.1]) (by nlinarith [hr.2]), mul_div_cancel_left₀ _ hp.ne']
  ring

/-- The image of the boundary point `x` is the point with the angle `ang x`. -/
theorem aut_ang (hl : 0 < l) {x : ℝ} (hu : l * x + (b - a)⁻¹ ≠ 0) :
    autMap (aut a b hl) (S04.cayley x) = circleFrom (S04.cayley b) (ang a b l x) := by
  have e : autMap (aut a b hl) (S04.cayley x) = S04.cayley ((b - (l * x + (b - a)⁻¹)⁻¹ : ℝ) : ℂ) := by
    rw [aut_cayley a b hl (z := x) (by simp) (by exact_mod_cast hu), psi_eq]
    push_cast; rfl
  rw [e, ang, ← turn_cayley b hu, circleFrom_turn (cayley_real_mem b) (cayley_real_mem _)]

theorem ang_zero (hab : a ≠ b) : ang a b l 0 = turn (S04.cayley b) (S04.cayley a) := by
  have h : (b - a)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.2 hab.symm)
  have := turn_cayley b h
  rw [inv_inv, sub_sub_cancel] at this
  rw [this, ang, mul_zero, zero_add]

/-! ## The mass of a set of the line -/

variable {ν : Measure ℂ} {M : Measure ℝ}

theorem measurable_cay : Measurable fun x : ℝ => S04.cayley x := continuous_cayley.measurable

theorem mass_le (hl : 0 < l) (H : CircleLength ν s)
    (hM : M.map (fun x : ℝ => S04.cayley x) = ν.map (autInv (aut a b hl))) {T : Set ℝ} {Arc : Set ℂ}
    (hArc : MeasurableSet Arc) (h : ∀ x ∈ T, autMap (aut a b hl) (S04.cayley x) ∈ Arc) : M T ≤ ν Arc := by
  have hB : MeasurableSet (autMap (aut a b hl) ⁻¹' Arc) := measurable_autMap _ hArc
  calc M T ≤ M ((fun x : ℝ => S04.cayley x) ⁻¹' (autMap (aut a b hl) ⁻¹' Arc)) := measure_mono h
    _ = ν (autInv (aut a b hl) ⁻¹' (autMap (aut a b hl) ⁻¹' Arc)) := by
        rw [← Measure.map_apply measurable_cay hB, hM, Measure.map_apply (measurable_autInv _) hB]
    _ ≤ ν (Arc ∪ boundaryCircleᶜ) := measure_mono fun q hq => by
        by_cases hc : q ∈ boundaryCircle
        · refine Or.inl ?_
          have : autMap (aut a b hl) (autInv (aut a b hl) q) ∈ Arc := hq
          rwa [aut_inv _ (le_of_eq hc)] at this
        · exact Or.inr hc
    _ ≤ ν Arc := (measure_union_le _ _).trans (by rw [H.1, add_zero])

theorem mass_atom (hl : 0 < l) (H : CircleLength ν s)
    (hM : M.map (fun x : ℝ => S04.cayley x) = ν.map (autInv (aut a b hl))) (x : ℝ) : M {x} = 0 :=
  le_antisymm ((mass_le hl H hM (measurableSet_singleton _) fun _ hy => by rw [hy]; rfl).trans
    (H.2.2.1 (autMap (aut a b hl) (S04.cayley x))).le) bot_le

/-- Two points may be left out. -/
theorem mass_le' (hl : 0 < l) (H : CircleLength ν s)
    (hM : M.map (fun x : ℝ => S04.cayley x) = ν.map (autInv (aut a b hl))) {T : Set ℝ} {Arc : Set ℂ}
    (hArc : MeasurableSet Arc)
    (h : ∀ x ∈ T, x ≠ 0 → l * x + (b - a)⁻¹ ≠ 0 → circleFrom (S04.cayley b) (ang a b l x) ∈ Arc) : M T ≤ ν Arc := by
  have hs : T ⊆ (T \ {0, -(b - a)⁻¹ / l}) ∪ ({0} ∪ {-(b - a)⁻¹ / l}) := fun x hx => by
    by_cases h1 : x ∈ ({0, -(b - a)⁻¹ / l} : Set ℝ)
    · exact Or.inr h1
    · exact Or.inl ⟨hx, h1⟩
  refine (measure_mono hs).trans ((measure_union_le _ _).trans ?_)
  rw [measure_union_null (mass_atom hl H hM _) (mass_atom hl H hM _), add_zero]
  refine mass_le hl H hM hArc fun x hx => ?_
  have h0 : x ≠ 0 := fun e => hx.2 (Or.inl e)
  have h1 : l * x + (b - a)⁻¹ ≠ 0 := fun e => hx.2 (Or.inr (by
    show x = _
    rw [eq_div_iff hl.ne']; linarith))
  rw [aut_ang hl h1]; exact h x hx.1 h0 h1

/-! ## Flat points -/

theorem strip_im (x : ℝ) : (stripBoundary x).im = if x < 0 then Real.pi else 0 := by
  unfold stripBoundary; split_ifs <;> simp

theorem strip_re (x : ℝ) : (stripBoundary x).re = Real.log |x| := by
  unfold stripBoundary; split_ifs <;> simp

theorem strip_flat (x : ℝ) : (stripBoundary x).im = 0 ∨ (stripBoundary x).im = Real.pi := by
  rw [strip_im]; split_ifs <;> simp

/-- Points of the closed parameter interval are limits of points of the open one without one value. -/
theorem near_param (c : ℂ) {p q r w : ℝ} (hpq : p < q) (hr : r ∈ Icc p q) {ε : ℝ} (hε : 0 < ε) :
    ∃ r' ∈ Ioo p q, r' ≠ w ∧ dist (circleFrom c r') (circleFrom c r) < ε := by
  have h1 : r ∈ closure (Ioo p q \ {w}) := by
    have h2 : Dense ({w}ᶜ : Set ℝ) := dense_compl_singleton w
    have h3 := h2.open_subset_closure_inter (isOpen_Ioo (a := p) (b := q))
    have h4 := closure_minimal h3 isClosed_closure
    rw [closure_Ioo hpq.ne] at h4
    exact h4 hr
  have h5 := (continuous_circleFrom c).continuousAt (x := r)
  obtain ⟨d, hd, hd'⟩ := Metric.continuousAt_iff.1 h5 ε hε
  obtain ⟨r', hr', hr''⟩ := Metric.mem_closure_iff.1 h1 d hd
  exact ⟨r', hr'.1, hr'.2, hd' (by rwa [dist_comm])⟩

/-- **Small tails**, for both kinds of arcs which end at the far end. -/
theorem incident_tail (hl : 0 < l) (hs : 0 < s) (H : CircleLength ν s) (hab : a ≠ b)
    (hM : M.map (fun x : ℝ => S04.cayley x) = ν.map (autInv (aut a b hl))) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgood : lengthTurn ν (S04.cayley b) (S04.cayley a) ∈ Ioo δ (1 - δ)) {A₀ : Set ℂ}
    (hA : IncidentArc ν (S04.cayley b) δ A₀) {y : ℂ} (hy : y ∈ A₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : ℂ, (z.im = 0 ∨ z.im = Real.pi) ∧ dist (autMap (aut a b hl) (compactify z)) y < ε ∧
      (M.map stripBoundary) {w | w.im = z.im ∧ z.re ≤ w.re} / ENNReal.ofReal s ≤ ENNReal.ofReal δ := by
  have hfin := CircleLength.finite H
  have hb' := cayley_real_mem b
  set b' := S04.cayley b with hbd
  set θ := turn b' (S04.cayley a) with hθ
  have h0 : ang a b l 0 = θ := ang_zero hab
  have hmono := ang_mono a b hl
  rw [coord_eq hs H] at hgood
  have hsm : ν A₀ ≤ ENNReal.ofReal (δ * s) := by
    rw [ENNReal.ofReal_mul hδ]; exact hA.1.2.trans (by rw [H.2.1])
  have hS : ∀ z : ℂ, MeasurableSet {w : ℂ | w.im = z.im ∧ z.re ≤ w.re} := fun z =>
    (measurableSet_eq_fun Complex.measurable_im measurable_const).inter
      (measurableSet_le measurable_const Complex.measurable_re)
  -- the common end: a parameter `r'` whose point has its tail inside the arc
  have fin : ∀ (Arc : Set ℂ) (x : ℝ), MeasurableSet Arc → Arc ⊆ A₀ → x ≠ 0 → l * x + (b - a)⁻¹ ≠ 0 →
      dist (circleFrom b' (ang a b l x)) y < ε →
      (∀ x', x' ≠ 0 → (stripBoundary x').im = (stripBoundary x).im → |x| ≤ |x'| → circleFrom b' (ang a b l x') ∈ Arc) →
      ∃ z : ℂ, (z.im = 0 ∨ z.im = Real.pi) ∧ dist (autMap (aut a b hl) (compactify z)) y < ε ∧
        (M.map stripBoundary) {w | w.im = z.im ∧ z.re ≤ w.re} / ENNReal.ofReal s ≤ ENNReal.ofReal δ := by
    intro Arc x mA hAA hx hu hd hT
    refine ⟨stripBoundary x, strip_flat x, ?_, ?_⟩
    · have : compactify (stripBoundary x) = S04.cayley x := bd_ne hx
      rw [this, aut_ang hl hu]; exact hd
    · rw [Measure.map_apply P90.measurable_stripBoundary (hS _)]
      refine ENNReal.div_le_of_le_mul ?_
      rw [← ENNReal.ofReal_mul hδ]
      refine (mass_le' hl H hM mA fun x' hx' h0' _ => ?_).trans ((measure_mono hAA).trans hsm)
      refine hT x' h0' hx'.1 ?_
      have h2 : (stripBoundary x).re ≤ (stripBoundary x').re := hx'.2
      rw [strip_re, strip_re] at h2
      exact (Real.log_le_log_iff (abs_pos.2 hx) (abs_pos.2 h0')).1 h2
  rcases hA.2 with ⟨t, ht, rfl⟩ | ⟨a₀, ha₀, rfl⟩
  · -- the arc from `b'` on
    have ht0 : 0 < t := by
      rcases ht.1.lt_or_eq with h | h
      · exact h
      · rw [← h, arc_zero, closure_empty] at hy; exact hy.elim
    have hle : t ≤ θ := by
      by_contra h
      have h1 : cdf ν s b' θ * s ≤ δ * s := by
        rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← arc_eq hs H]
        exact (measure_mono ((arc_mono b' (not_le.1 h).le).trans subset_closure)).trans hsm
      exact absurd hgood.1 (not_lt.2 (le_of_mul_le_mul_right h1 hs))
    have hy' : y ∈ circleFrom b' '' Icc 0 (0 + t) := by
      have := P121.closure_arc hb' 0 ht.2
      rw [circleFrom_zero] at this; exact this hy
    obtain ⟨r, hr, rfl⟩ := hy'
    rw [zero_add] at hr
    obtain ⟨r', hr', hw, hd⟩ := near_param b' (w := 1 / 2 + Real.arctan (-b) / Real.pi) ht0 hr hε
    obtain ⟨x, rfl⟩ := ang_surj a b hl ⟨hr'.1, hr'.2.trans_le ht.2⟩
    have hu : l * x + (b - a)⁻¹ ≠ 0 := fun e => hw (by rw [ang, e, mul_zero, zero_sub])
    have hx : x < 0 := hmono.lt_iff_lt.1 (h0 ▸ hr'.2.trans_le hle)
    refine fin (initialArc b' t) x (measurableSet_arc _ _) subset_closure hx.ne hu hd fun x' h1 h2 h3 => ?_
    have hx' : x' < 0 := by
      by_contra h
      rw [strip_im, strip_im, ite_eq_left hx, ite_eq_right h] at h2
      exact Real.pi_pos.ne h2
    rw [abs_of_neg hx, abs_of_neg hx'] at h3
    have h4 := hmono.monotone (show x' ≤ x by linarith)
    have h5 := ang_mem a b l x'
    exact ⟨circleFrom_mem hb' _, by rw [turn_circleFrom hb' ⟨h5.1.le, h5.2⟩]; exact h4.trans_lt hr'.2⟩
  · -- the arc up to `b'`
    set ρ := turn b' a₀ with hρ
    have hρm := turn_mem b' a₀
    have ea : circleFrom b' ρ = a₀ := circleFrom_turn hb' ha₀
    have hρ0 : 0 < ρ := by
      rcases hρm.1.lt_or_eq with h | h
      · exact h
      · have e : a₀ = b' := by rw [← ea, show ρ = 0 from h.symm, circleFrom_zero]
        have e2 : turn b' b' = 0 := by
          have := turn_circleFrom hb' (u := 0) ⟨le_rfl, one_pos⟩
          rwa [circleFrom_zero] at this
        rw [e, e2, arc_zero, closure_empty] at hy; exact hy.elim
    have eT : turn a₀ b' = 1 - ρ := by
      have := P121.turn_param hb' (a := ρ) (b := 1) ⟨hρm.2.le, by linarith⟩
      rwa [circleFrom_one, ea] at this
    have hArc : initialArc a₀ (turn a₀ b') = circleFrom b' '' Ico ρ 1 := by
      have := P121.arc_param hb' ρ (t := 1 - ρ) (by linarith)
      rwa [ea, add_sub_cancel, ← eT] at this
    have hlt : θ < ρ := by
      by_contra h
      have h1 : boundaryCircle ⊆ initialArc b' ρ ∪ initialArc a₀ (turn a₀ b') := fun q hq => by
        by_cases hqρ : turn b' q < ρ
        · exact Or.inl ⟨hq, hqρ⟩
        · refine Or.inr ?_
          rw [hArc]
          exact ⟨turn b' q, ⟨not_lt.1 hqρ, (turn_mem b' q).2⟩, circleFrom_turn hb' hq⟩
      have h2 : ENNReal.ofReal s ≤ ENNReal.ofReal (cdf ν s b' θ * s + δ * s) := by
        have hc0 : 0 ≤ cdf ν s b' θ := div_nonneg ENNReal.toReal_nonneg hs.le
        rw [ENNReal.ofReal_add (mul_nonneg hc0 hs.le) (by positivity), ← arc_eq hs H, ← circle_mass H]
        refine (measure_mono h1).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
        · exact measure_mono (arc_mono b' (not_lt.1 h))
        · exact (measure_mono subset_closure).trans hsm
      have h3 := (ENNReal.ofReal_le_ofReal_iff'.1 h2).resolve_right (not_le.2 hs)
      nlinarith [hgood.2]
    have hy' : y ∈ circleFrom b' '' Icc ρ 1 := by
      have := P121.closure_arc hb' ρ (t := 1 - ρ) (by linarith)
      rw [ea, add_sub_cancel, ← eT] at this; exact this hy
    obtain ⟨r, hr, rfl⟩ := hy'
    obtain ⟨r', hr', hw, hd⟩ := near_param b' (w := 1 / 2 + Real.arctan (-b) / Real.pi) hρm.2 hr hε
    obtain ⟨x, rfl⟩ := ang_surj a b hl ⟨hρ0.trans hr'.1, hr'.2⟩
    have hu : l * x + (b - a)⁻¹ ≠ 0 := fun e => hw (by rw [ang, e, mul_zero, zero_sub])
    have hx : 0 < x := hmono.lt_iff_lt.1 (h0 ▸ hlt.trans hr'.1)
    refine fin (initialArc a₀ (turn a₀ b')) x (measurableSet_arc _ _) subset_closure hx.ne' hu hd fun x' h1 h2 h3 => ?_
    have hx' : 0 < x' := by
      by_contra h
      have h' : x' < 0 := lt_of_le_of_ne (not_lt.1 h) h1
      rw [strip_im, strip_im, ite_eq_right (not_lt.2 hx.le), ite_eq_left h'] at h2
      exact Real.pi_pos.ne' h2
    rw [abs_of_pos hx, abs_of_pos hx'] at h3
    have h5 := ang_mem a b l x'
    rw [hArc]
    exact ⟨_, ⟨hr'.1.le.trans (hmono.monotone h3), h5.2⟩, rfl⟩

end CriticalFK.P131
