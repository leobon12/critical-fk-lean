import CriticalFK.P1877Kit
import CriticalFK.P567Choice
import CriticalFK.P1877Fields

/-! P1877: the compartments of a shell as rooms (`room`), a fit in the shifted metric as a fit in the old one (`fit_of`), and the
anchors of `H20.Works` with their two selected arrivals (`anchors_of`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1877
open I01 P567 H20

/-- The affine place of a compartment in shell coordinates. -/
def spot (z : ℂ) (s : ℝ) (w : ℂ) : ℂ := z + s * w

theorem spot_dist {z : ℂ} {s : ℝ} (hs : 0 < s) (v w : ℂ) : dist (spot z s v) (spot z s w) = s * dist v w := by
  rw [dist_eq_norm, dist_eq_norm, show spot z s v - spot z s w = (s:ℂ) * (v - w) by unfold spot; ring, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hs.le]

/-- The place as a homeomorphism. -/
def spotHomeo (z : ℂ) {s : ℝ} (hs : 0 < s) : ℂ ≃ₜ ℂ :=
  (Homeomorph.mulLeft₀ (s:ℂ) (by exact_mod_cast hs.ne')).trans (Homeomorph.addLeft z)

theorem spotHomeo_coe (z : ℂ) {s : ℝ} (hs : 0 < s) : (spotHomeo z hs : ℂ → ℂ) = spot z s := rfl

theorem spot_ball (z : ℂ) {s : ℝ} (hs : 0 < s) (v : ℂ) (R : ℝ) : spot z s '' Metric.ball v R = Metric.ball (spot z s v) (s * R) := by
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [Metric.mem_ball, spot_dist hs]; exact mul_lt_mul_of_pos_left hw hs
  · intro hy
    obtain ⟨w, rfl⟩ := (spotHomeo z hs).surjective y
    refine ⟨w, ?_, rfl⟩
    rw [Metric.mem_ball, spotHomeo_coe, spot_dist hs] at hy
    exact lt_of_mul_lt_mul_left hy hs.le

theorem spot_closedBall (z : ℂ) {s : ℝ} (hs : 0 < s) (v : ℂ) (R : ℝ) :
    spot z s '' Metric.closedBall v R = Metric.closedBall (spot z s v) (s * R) := by
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [Metric.mem_closedBall, spot_dist hs]; exact mul_le_mul_of_nonneg_left hw hs.le
  · intro hy
    obtain ⟨w, rfl⟩ := (spotHomeo z hs).surjective y
    refine ⟨w, ?_, rfl⟩
    rw [Metric.mem_closedBall, spotHomeo_coe, spot_dist hs] at hy
    exact le_of_mul_le_mul_left hy hs

/-- The room of the bin k in the compartment (z,s). -/
def room (r : H20.CapShape) (k : Fin r.bins) (z : ℂ) (s : ℝ) : Room :=
  ⟨spot z s '' r.V k, fun j => spot z s (r.tip k j), s * r.rad, s * r.wide, spot z s '' band r.scale⟩

theorem band_open (t : ℝ) : IsOpen (band t) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- The region of a compartment. -/
theorem region_ok {r : H20.CapShape} (hr : r.Geometry) (k : Fin r.bins) {z : ℂ} {s : ℝ} (hs : 0 < s)
    (hz : Metric.closedBall z (8 * s) ⊆ {w | 5/4 < ‖w‖ ∧ ‖w‖ < 7/4}) :
    IsOpen (spot z s '' r.V k) ∧ IsCompact (closure (spot z s '' r.V k)) ∧ closure (spot z s '' r.V k) ⊆ {w | 5/4 < ‖w‖ ∧ ‖w‖ < 7/4} := by
  obtain ⟨⟨-, ht, ht'⟩, -, hrad, h⟩ := hr
  obtain ⟨h1, -, h3, h4, -, -⟩ := h k
  have hcl : closure (spot z s '' r.V k) = spot z s '' closure (r.V k) := ((spotHomeo z hs).image_closure _).symm
  rw [hcl]
  refine ⟨(spotHomeo z hs).isOpenMap _ h1, h3.image (spotHomeo z hs).continuous, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  refine hz ?_
  rw [Metric.mem_closedBall, dist_eq_norm, show spot z s w - z = (s:ℂ) * w by unfold spot; ring, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hs.le]
  nlinarith [(h4 hw).2]

/-- The room is good as soon as both tip balls meet V. -/
theorem room_good {r : H20.CapShape} (hr : r.Geometry) (k : Fin r.bins) {z : ℂ} {s : ℝ} (hs : 0 < s)
    (hz : Metric.closedBall z (8 * s) ⊆ {w | 5/4 < ‖w‖ ∧ ‖w‖ < 7/4}) (hm : ∀ j, (Metric.ball (r.tip k j) r.rad ∩ r.V k).Nonempty) :
    (room r k z s).Good := by
  obtain ⟨⟨-, ht, ht'⟩, -, hrad, h⟩ := hr
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h k
  have hcl : closure (spot z s '' r.V k) = spot z s '' closure (r.V k) := ((spotHomeo z hs).image_closure _).symm
  have hinj : Function.Injective (spot z s) := (spotHomeo z hs).injective
  constructor
  · exact mul_pos hs hrad.1
  · exact mul_le_mul_of_nonneg_left hrad.2 hs.le
  · exact (spotHomeo z hs).isOpenMap _ h1
  · have : spot z s '' r.V k = (fun w => z + w) '' ((fun w => s • w) '' r.V k) := by
      rw [image_image]; refine image_congr fun w _ => ?_
      simp only [spot, Complex.real_smul]
    change Convex ℝ (spot z s '' r.V k)
    rw [this]
    exact (h2.smul s).translate z
  · change IsCompact (closure (spot z s '' r.V k))
    rw [hcl]; exact h3.image (spotHomeo z hs).continuous
  · change closure (spot z s '' r.V k) ⊆ spot z s '' band r.scale
    rw [hcl]; exact image_mono h4
  · exact (spotHomeo z hs).isOpenMap _ (band_open _)
  · intro j
    change Metric.closedBall (spot z s (r.tip k j)) (s * r.wide) ⊆ spot z s '' band r.scale
    rw [← spot_closedBall z hs]; exact image_mono (h5 j).1
  · intro j
    change (Metric.ball (spot z s (r.tip k j)) (s * r.rad) ∩ spot z s '' r.V k).Nonempty
    rw [← spot_ball z hs, ← image_inter hinj]; exact (hm j).image _
  · intro j
    change (Metric.ball (spot z s (r.tip k j)) (s * r.rad) \ closure (spot z s '' r.V k)).Nonempty
    rw [hcl, ← spot_ball z hs, ← image_sdiff hinj]; exact (h5 j).2.image _
  · change Disjoint (Metric.closedBall (spot z s (r.tip k 0)) (s * r.wide)) (Metric.closedBall (spot z s (r.tip k 1)) (s * r.wide))
    rw [← spot_closedBall z hs, ← spot_closedBall z hs]; exact disjoint_image_of_injective hinj h6
  · refine ⟨z, 8 * s, by positivity, ?_, hz⟩
    rintro _ ⟨w, hw, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm, show spot z s w - z = (s:ℂ) * w by unfold spot; ring, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hs.le]
    nlinarith [hw.2]

/-- A set in the coordinates of a compartment, in the coordinates of the shell. -/
theorem placed_sub {c : S15.Shell} (hc : 0 < c.radius) (z : ℂ) (s : ℝ) (m : ℕ) (A : Set ℂ) :
    placed (sub c z s m) A = coord c ⁻¹' (spot z s '' A) := by
  rw [← placed_eq hc]
  unfold placed
  rw [← place_sub c z s m A]; rfl

theorem ofReal_cancel {q u v : ℝ} {A : ℝ≥0∞} (h : ENNReal.ofReal (Real.exp q) * A ≤ ENNReal.ofReal u) (hv : u = Real.exp q * v) :
    A ≤ ENNReal.ofReal v := by
  rw [hv, ENNReal.ofReal_mul (Real.exp_pos _).le] at h
  exact (ENNReal.mul_le_mul_iff_right (by simp [Real.exp_pos]) ENNReal.ofReal_ne_top).1 h

theorem ofReal_cancel' {q u v : ℝ} {A : ℝ≥0∞} (h : ENNReal.ofReal u ≤ ENNReal.ofReal (Real.exp q) * A) (hv : u = Real.exp q * v) :
    ENNReal.ofReal v ≤ A := by
  rw [hv, ENNReal.ofReal_mul (Real.exp_pos _).le] at h
  exact (ENNReal.mul_le_mul_iff_right (by simp [Real.exp_pos]) ENNReal.ofReal_ne_top).1 h

/-- A fit in the metric with height b is a fit in the old metric, and the room is good. -/
theorem fit_of {ξ : Ioi (0:ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D) {r : H20.CapShape} (hr : r.Geometry) {k : Fin r.bins}
    {c : S15.Shell} (hc : 0 < c.radius) {z : ℂ} {s : ℝ} (hs : 0 < s) (hz : Metric.closedBall z (8 * s) ⊆ {w | 5/4 < ‖w‖ ∧ ‖w‖ < 7/4})
    {m : ℕ} {h : PlaneField} {b a A e w lam : ℝ} {p q : Chart}
    (hf : H20.MetricFit r a A e (sub c z s m) k (P569.fieldMetric ξ D (shift h b)) (w * lam) p q) :
    (room r k z s).Good ∧
      Fit (room r k z s) c w (P569.fieldMetric ξ D h) a e r.corridor (lam * Real.exp (-(ξ.val * b))) ![p, q] := by
  obtain ⟨h1, h2, h3, -, h5, h6⟩ := hf
  simp only [placed_sub hc z s, shift_metric hD] at h1 h2 h3 h5 h6
  have hexp : Real.exp (ξ.val * b) * Real.exp (-(ξ.val * b)) = 1 := by rw [← Real.exp_add]; simp
  have hcor := ofReal_cancel h5 (v := r.corridor * (lam * Real.exp (-(ξ.val * b))) * w)
    (by linear_combination (-(r.corridor * w * lam)) * hexp)
  obtain ⟨g, g0, g1, gV, -⟩ := exists_curve (hcor.trans_lt ENNReal.ofReal_lt_top)
  have hp : coord c p ∈ spot z s '' r.V k := by rw [← g0]; exact gV 0
  have hq : coord c q ∈ spot z s '' r.V k := by rw [← g1]; exact gV 1
  have hinj : Function.Injective (spot z s) := (spotHomeo z hs).injective
  have h1' : coord c p ∈ spot z s '' Metric.ball (r.tip k 0) r.rad := h1
  have h2' : coord c q ∈ spot z s '' Metric.ball (r.tip k 1) r.rad := h2
  have hball (j : Fin 2) (R : ℝ) := spot_ball z hs (r.tip k j) R
  refine ⟨room_good hr k hs hz fun j => ?_, ⟨fun j => ?_, hcor, ofReal_cancel' h3
    (by linear_combination (-(a * w * lam)) * hexp)⟩⟩
  · fin_cases j
    · have := mem_inter h1' hp
      rw [← image_inter hinj] at this; exact image_nonempty.1 ⟨_, this⟩
    · have := mem_inter h2' hq
      rw [← image_inter hinj] at this; exact image_nonempty.1 ⟨_, this⟩
  · have tips : ∀ y : Chart, coord c y ∈ Metric.ball (spot z s (r.tip k j)) (s * r.rad) →
        P02.internalDistance (P569.fieldMetric ξ D h) (coord c ⁻¹' Metric.ball (spot z s (r.tip k j)) (s * r.wide)) y (![p, q] j) ≤
          ENNReal.ofReal (e * (lam * Real.exp (-(ξ.val * b))) * w) := fun y hy => by
      have := h6 j y (by rw [hball]; exact hy)
      rw [hball] at this
      exact ofReal_cancel this (by linear_combination (-(e * w * lam)) * hexp)
    refine ⟨?_, ?_, tips⟩
    · fin_cases j
      · rw [hball] at h1'; exact h1'
      · rw [hball] at h2'; exact h2'
    · fin_cases j
      · exact hp
      · exact hq

theorem disk_eq (c : S15.GridCode) : disk c = coord (actualShell c) ⁻¹' Metric.ball 0 4 := by
  have hr := P1450.radius_pos c
  have he : shellGeometry.enlargement = 4 := by norm_num [shellGeometry]
  ext z
  change dist z.1 (actualShell c).center < shellGeometry.enlargement * (actualShell c).radius ↔ dist (coord (actualShell c) z) 0 < 4
  rw [coord_norm hr, he, dist_zero_right]
  constructor <;> intro h <;> nlinarith

/-- A visited hole, two anchors outside the disk, two points of the net with the smallest distance: the anchors of the kit. -/
theorem anchors_of {lo hi : ℕ → ℝ} (hmod : Moduli lo hi) {d τ : ℝ} {n : ℕ} {Z : Fin (n+1) → ℂ}
    (hZ : ∀ (s : S15.Shell) (w : ℝ) (m : P02.Distance Chart) (V : Set Chart) (p : Chart)
      (z : Fin (n+1) → Chart), 0 < w → P02.IsLocalLengthMetric m → Fits lo hi s w m → coord s ⁻¹' Metric.ball 0 4 ⊆ V →
      2 < ‖coord s p‖ → entry s m V p ≠ ∞ → (∀ i, coord s (z i) = Z i) → ∀ i,
      (∀ k, P02.internalDistance m V p (z i) ≤ P02.internalDistance m V p (z k)) → Hit s m V p (Z i) d (τ * w))
    {c : S15.GridCode} {m : P02.Distance Chart} {V : Set Chart} {p₀ p₁ : Chart} (hV : IsOpen V) (hdV : disk c ⊆ V) (h0 : p₀ ∉ disk c)
    (h1 : p₁ ∉ disk c) {w : ℝ} (hw : 0 < w) (hm : P02.IsLocalLengthMetric m) (hf : Fits lo hi (actualShell c) w m)
    (hvis : Visits m c V p₀ p₁) {z : Fin (n+1) → Chart} (hz : ∀ i, coord (actualShell c) (z i) = Z i) {i : Fin 2 → Fin (n+1)}
    (hi : ∀ j k, P02.internalDistance m V (![p₀, p₁] j) (z (i j)) ≤ P02.internalDistance m V (![p₀, p₁] j) (z k)) :
    Anchors lo (fun j => Z (i j)) (actualShell c) w m V d τ ![p₀, p₁] := by
  have hr := P1450.radius_pos c
  rw [disk_eq] at hdV h0 h1
  have o0 : 4 ≤ ‖coord (actualShell c) p₀‖ := by
    by_contra h; exact h0 (by change dist _ 0 < 4; rw [dist_zero_right]; exact not_le.1 h)
  have o1 : 4 ≤ ‖coord (actualShell c) p₁‖ := by
    by_contra h; exact h1 (by change dist _ 0 < 4; rw [dist_zero_right]; exact not_le.1 h)
  obtain ⟨L, γ, hγ, t, ht, hh⟩ := hvis
  obtain ⟨e0, e1, hold⟩ := visit_cost hr hmod hw hm hf (by linarith) (by linarith) hγ ⟨t, ht, by
    have h2 : dist (γ t).1 (actualShell c).center ≤ (shellGeometry.inner - shellGeometry.clearance) * (actualShell c).radius := (Metric.mem_ball.1 hh).le
    rw [coord_norm hr] at h2
    norm_num [shellGeometry] at h2
    by_contra hc
    nlinarith [not_le.1 hc]⟩
  have hout : ∀ j : Fin 2, 4 ≤ ‖coord (actualShell c) (![p₀, p₁] j)‖ := fun j => by fin_cases j; exacts [o0, o1]
  have hfin : ∀ j : Fin 2, entry (actualShell c) m V (![p₀, p₁] j) ≠ ∞ := fun j => by fin_cases j; exacts [e0, e1]
  refine ⟨hV, hdV, hout, fun j => ?_, hfin, ?_, hold⟩
  · exact hZ _ w m V _ z hw hm hf hdV (by linarith [hout j]) (hfin j) hz (i j) (hi j)
  · change P02.internalDistance m V p₀ p₁ ≠ ∞
    rw [hγ.2.2.2.2.2.2.2]; exact ENNReal.ofReal_ne_top

end CriticalFK.P1877
