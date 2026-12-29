import CriticalFK.P130Weighted
import CriticalFK.P130Geom
import CriticalFK.P120Network

/-! P130: one slab, seen in the coordinates of the strip: steps between neighbouring hub circuits, the
network from a hub circuit to a label, and the join of the two sides of the strip. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P130
open CriticalFK.S06 CriticalFK.P120

/-- The strip. -/
abbrev Str : Set ℂ := points quantumStrip

/-- A distance on the strip in the coordinates of a slab. -/
def slabD (Δ : ℂ → ℂ → ℝ≥0∞) (k : ℤ) (u r : Bool) : ℂ → ℂ → ℝ≥0∞ :=
  fun x y => Δ (orient k u r x) (orient k u r y)

/-- A boundary measure in the coordinates of a slab. -/
def slabM (M : Measure ℂ) (k : ℤ) (u r : Bool) : Measure ℝ :=
  (M.restrict {z | z.im = if u then Real.pi else 0}).map (fun z => if r then z.re - k else k - z.re)

theorem slabM_apply (M : Measure ℂ) (k : ℤ) (u r : Bool) {A : Set ℝ} (hA : MeasurableSet A) :
    slabM M k u r A = M {z | z.im = (if u then Real.pi else 0) ∧ (if r then z.re - k else k - z.re) ∈ A} := by
  have hm : Measurable (fun z : ℂ => if r then z.re - k else k - z.re) := by
    cases r <;> simp <;> fun_prop
  rw [slabM, Measure.map_apply hm hA, Measure.restrict_apply (hm hA)]
  congr 1
  ext z
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
  exact and_comm

/-- The one-sided tail. -/
def tail (M : Measure ℂ) (u r : Bool) (x : ℝ) : ℝ≥0∞ :=
  M {w | w.im = (if u then Real.pi else 0) ∧ (if r then x ≤ w.re else w.re ≤ x)}

section
variable {Δ : ℂ → ℂ → ℝ≥0∞} {M : Measure ℂ} {γ θ : ℝ}

theorem slabD_semi (hΔ : SemiMetric Str Δ) (k : ℤ) (u r : Bool) : SemiMetric coarseBox (slabD Δ k u r) := by
  have h : ∀ x ∈ coarseBox, orient k u r x ∈ Str := fun x hx => orient_strip.2 (coarseBox_strip hx)
  exact ⟨fun x hx => hΔ.1 _ (h x hx), fun x hx y hy => hΔ.2.1 _ (h x hx) _ (h y hy),
    fun x hx y hy z hz => hΔ.2.2 _ (h x hx) _ (h y hy) _ (h z hz)⟩

theorem conn_le {D : ℂ → ℂ → ℝ≥0∞} {U : Set ℂ} {x y : ℂ} {L : ℝ≥0∞} (h : Conn D U x y L) : D x y ≤ L := by
  obtain ⟨p, h0, h1, h2⟩ := h
  have := P126.le_length D p.1 zero_le_one
  rw [h0, h1] at this
  exact this.trans h2

theorem exists_back {z : ℂ} {L : ℝ≥0∞} (k : ℤ) (u r : Bool) (c : Circ Δ (orient k u r z) (1 / 4) L) :
    ∃ b : Circ (slabD Δ k u r) z (1 / 4) L, orient k u r (b.path.1 0) = c.path.1 0 := by
  have e : (fun x y => slabD Δ k u r ((orientE k u r).symm x) ((orientE k u r).symm y)) = Δ := by
    funext x y
    show Δ (orientE k u r ((orientE k u r).symm x)) (orientE k u r ((orientE k u r).symm y)) = _
    simp
  have e' : (orientE k u r).symm (orient k u r z) = z := (orientE k u r).symm_apply_apply z
  let c₁ : Circ (fun x y => slabD Δ k u r ((orientE k u r).symm x) ((orientE k u r).symm y))
      (orient k u r z) (1 / 4) L := ⟨c.path, c.sep, by rw [e]; exact c.len⟩
  have h : ∃ b : Circ (slabD Δ k u r) ((orientE k u r).symm (orient k u r z)) (1 / 4) L,
      orient k u r (b.path.1 0) = c.path.1 0 :=
    ⟨c₁.map (orientE k u r).symm, by
      rw [Circ.map_path, ← orientE_apply, IsometryEquiv.apply_symm_apply]⟩
  rwa [e'] at h

/-- Winding cost of the central circuit of a slab. -/
def wind (Δ : ℂ → ℂ → ℝ≥0∞) (k : ℤ) (u r : Bool) : ℝ≥0∞ := windingCost (slabD Δ k u r) (hub 0) (1 / 4)

theorem exists_circ {k : ℤ} {u r : Bool} (hw : wind Δ k u r ≠ ⊤) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    Nonempty (Circ Δ (mid k u) (1 / 4) (wind Δ k u r + δ)) := by
  obtain ⟨c, -, hc, hl⟩ := exists_circuit (ENNReal.lt_add_right hw hδ)
  let c₁ : Circ (fun x y => Δ (orientE k u r x) (orientE k u r y)) (hub 0) (1 / 4) (wind Δ k u r + δ) :=
    ⟨c, hc, hl.le⟩
  have := c₁.map (orientE k u r)
  rw [orientE_apply, orient_hub_zero] at this
  exact ⟨this⟩

/-- Distance of neighbouring hubs. -/
def hubStep (Δ : ℂ → ℂ → ℝ≥0∞) (k : ℤ) (u r : Bool) : ℝ≥0∞ :=
  setCost (slabD Δ k u r) coarseBox (hubTerminal 0) (hubTerminal 1)

theorem wind_step_le (k : ℤ) (u r : Bool) : wind Δ k u r + hubStep Δ k u r ≤ coarseCost (slabD Δ k u r) := by
  unfold coarseCost wind hubStep
  exact (add_le_add le_self_add le_rfl).trans le_self_add

theorem step (hΔ : SemiMetric Str Δ) {k : ℤ} {u r : Bool} {L L' : ℝ≥0∞} (c : Circ Δ (mid k u) (1 / 4) L)
    (c' : Circ Δ (mid (next r k) u) (1 / 4) L') (hS : hubStep Δ k u r ≠ ⊤) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    Δ (c.path.1 0) (c'.path.1 0) ≤ L + (hubStep Δ k u r + δ) + L' := by
  obtain ⟨b, hb⟩ : ∃ b : Circ (slabD Δ k u r) (hub 0) (1 / 4) L, orient k u r (b.path.1 0) = c.path.1 0 := by
    have : ∀ (z : ℂ) (c : Circ Δ z (1 / 4) L), z = orient k u r (hub 0) →
        ∃ b : Circ (slabD Δ k u r) (hub 0) (1 / 4) L, orient k u r (b.path.1 0) = c.path.1 0 := by
      rintro z c rfl; exact exists_back k u r c
    exact this _ c (orient_hub_zero k u r).symm
  obtain ⟨b', hb'⟩ : ∃ b : Circ (slabD Δ k u r) (hub 1) (1 / 4) L', orient k u r (b.path.1 0) = c'.path.1 0 := by
    have : ∀ (z : ℂ) (c : Circ Δ z (1 / 4) L'), z = orient k u r (hub 1) →
        ∃ b : Circ (slabD Δ k u r) (hub 1) (1 / 4) L', orient k u r (b.path.1 0) = c.path.1 0 := by
      rintro z c rfl; exact exists_back k u r c
    exact this _ c' (by rw [orient_hub_one, orient_hub_zero])
  have h := conn_le (hub_step (slabD_semi hΔ k u r) b.path b.sep b'.path b'.sep hS hδ (s := 0) (s' := 0)
    (by simp) (by simp))
  rw [← hb, ← hb']
  exact h.trans (add_le_add (add_le_add b.len le_rfl) b'.len)

theorem coarse_le (hα : 0 ≤ alpha γ θ) (D : ℂ → ℂ → ℝ≥0∞) {m : Measure ℝ} (h0 : m (Ioo 1 2) ≠ 0)
    (ht : m (Ioo 1 2) ≠ ⊤) : coarseCost D ≤ slabMajorant γ θ D m * m (Ioo 1 2) ^ alpha γ θ := by
  calc coarseCost D = coarseCost D / m (Ioo 1 2) ^ alpha γ θ * m (Ioo 1 2) ^ alpha γ θ :=
        (ENNReal.div_mul_cancel (ENNReal.rpow_pos (pos_iff_ne_zero.mpr h0) ht).ne'
          (ENNReal.rpow_ne_top_of_nonneg hα ht)).symm
    _ ≤ _ := mul_le_mul_left le_self_add _

/-- The network of one slab, from a point of the central circuit. -/
theorem net (hα : 0 ≤ alpha γ θ) (hΔ : SemiMetric Str Δ) {k : ℤ} {u r : Bool} (hfin : M univ < ⊤)
    (hpos : ∀ a b : ℝ, a < b → 0 < slabM M k u r (Ioo a b))
    (hA : slabMajorant γ θ (slabD Δ k u r) (slabM M k u r) < ⊤) {L : ℝ≥0∞}
    (c : Circ Δ (mid k u) (1 / 4) L) {x : ℝ} (hx : x ∈ Icc (-1 / 2 : ℝ) (1 / 2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ Str, dist y (orient k u r x) < ε ∧ Δ (c.path.1 0) y ≤
      L + slabMajorant γ θ (slabD Δ k u r) (slabM M k u r) * slabM M k u r (Ioo x 3) ^ alpha γ θ +
        ENNReal.ofReal ε := by
  obtain ⟨b, hb⟩ : ∃ b : Circ (slabD Δ k u r) (hub 0) (1 / 4) L, orient k u r (b.path.1 0) = c.path.1 0 := by
    have : ∀ (z : ℂ) (c : Circ Δ z (1 / 4) L), z = orient k u r (hub 0) →
        ∃ b : Circ (slabD Δ k u r) (hub 0) (1 / 4) L, orient k u r (b.path.1 0) = c.path.1 0 := by
      rintro z c rfl; exact exists_back k u r c
    exact this _ c (orient_hub_zero k u r).symm
  have hm : slabM M k u r (Ioo (-1) 3) < ⊤ := by
    rw [slabM_apply _ _ _ _ measurableSet_Ioo]; exact (measure_mono (subset_univ _)).trans_lt hfin
  obtain ⟨p, p0, p1, hp⟩ := network_from_loop hα (slabD_semi hΔ k u r) hm (fun a b _ h _ => hpos a b h) hA
    b.path b.sep (s₀ := 0) (by simp) hx hε
  refine ⟨orient k u r (p.1 1), orient_strip.2 (coarseBox_strip (p.2 1 (by simp))), ?_, ?_⟩
  · rw [(orient_isometry k u r).dist_eq]; exact p1
  · have h := P126.le_length (slabD Δ k u r) p.1 zero_le_one
    rw [p0] at h
    rw [← hb]
    exact h.trans ((le_add_self.trans hp).trans (by gcongr; exact b.len))

theorem circ_le (hΔ : SemiMetric Str Δ) {k : ℤ} {u : Bool} {L : ℝ≥0∞} (c : Circ Δ (mid k u) (1 / 4) L)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) : Δ (c.path.1 s) (c.path.1 t) ≤ L :=
  (conn_le (conn_sub hΔ ⟨c.path.1, fun v hv => ann_mid_strip k u (c.path.2 v hv)⟩ hs ht)).trans c.len

end

/-- The two sides of one slab: a path between the two centers crosses both central circuits. -/
theorem join {D : ℂ → ℂ → ℝ≥0∞} (hD : SemiMetric Str D) (w : ℂ → ℝ≥0∞) {k : ℤ} {L L' η : ℝ≥0∞}
    (c : Circ (weightedDistance Str D w) (mid k false) (1 / 4) L)
    (c' : Circ (weightedDistance Str D w) (mid k true) (1 / 4) L')
    (h : weightedDistance Str D w (mid k false) (mid k true) < η) :
    weightedDistance Str D w (c.path.1 0) (c'.path.1 0) ≤ L + η + L' := by
  have hΔ := semi_wdist hD w
  obtain ⟨q, q0, q1, hq⟩ := exists_path h
  have hfar : 2 * (1 / 4 : ℝ) ≤ dist (mid k true) (mid k false) := by
    have h1 := (abs_le.1 (im_close (mid k true) (mid k false))).2
    have h2 : (mid k true).im - (mid k false).im = Real.pi - 2 := by simp [mid]; ring
    have h3 := Real.pi_gt_three
    rw [h2] at h1
    linarith
  obtain ⟨t, ht, a, ha, hta⟩ := forced_crossing c.path c.sep q.1 (by rw [q0]; simp) (by rw [q1]; exact hfar)
  obtain ⟨t', ht', a', ha', hta'⟩ := forced_crossing c'.path c'.sep ⟨fun v => q.1 (1 - v), by fun_prop⟩
    (by simp [q1]) (by simp [q0, dist_comm]; simpa [dist_comm] using hfar)
  have hq' : weightedDistance Str D w (q.1 t) (q.1 (1 - t')) ≤ η := by
    have h1 : 1 - t' ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
    rcases le_total t (1 - t') with h | h
    · exact (wdist_sub w q ht.1 h h1.2).trans hq.le
    · rw [hΔ.2.1 _ (q.2 _ ht) _ (q.2 _ h1)]
      exact (wdist_sub w q h1.1 h ht.2).trans hq.le
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have m1 := ann_mid_strip k false (c.path.2 0 z0)
  have m2 := ann_mid_strip k false (c.path.2 a ha)
  have m3 := ann_mid_strip k true (c'.path.2 a' ha')
  have m4 := ann_mid_strip k true (c'.path.2 0 z0)
  have e1 := circ_le hΔ c z0 ha
  have e2 := circ_le hΔ c' ha' z0
  change c'.path.1 a' = q.1 (1 - t') at hta'
  rw [← hta, ← hta'] at hq'
  exact (hΔ.2.2 _ m1 _ m3 _ m4).trans (add_le_add ((hΔ.2.2 _ m1 _ m2 _ m3).trans (add_le_add e1 hq')) e2)

end CriticalFK.P130
