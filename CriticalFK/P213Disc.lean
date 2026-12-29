import CriticalFK.P213Field
import CriticalFK.P110Mob
import CriticalFK.P101Chart
import CriticalFK.P07SineStrip
import IGBlueprint.Lib.ExtWangWuLevelAut
import CriticalFK.S10Checks
import CriticalFK.S10ChecksChart
import CriticalFK.P103Topology

/-! P213: the coordinate of the disc in which `ζ` is at `0` and `-ζ` at `∞`, its logarithm with
values in the strip, and the chord charts of the disc between the points of coordinate `∓ρ`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric Complex
namespace CriticalFK.P213
open IGBlueprint IGBlueprint.Lib
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

/-- The half-plane coordinate of the disc, `ζ ↦ 0` and `-ζ ↦ ∞`. -/
def ca (ζ z : ℂ) : ℂ := I * (ζ - z) / (ζ + z)

/-- The point of coordinate `u`. -/
def ac (ζ u : ℂ) : ℂ := ζ * (I - u) / (I + u)

variable {ζ : ℂ}

theorem zeta_ne (hζ : ‖ζ‖ = 1) : ζ ≠ 0 := by rintro rfl; simp at hζ

theorem ca_den (hζ : ‖ζ‖ = 1) {z : ℂ} (hz : ‖z‖ < 1) : ζ + z ≠ 0 := by
  intro h
  have : ‖ζ‖ = ‖z‖ := by rw [eq_neg_of_add_eq_zero_left h, norm_neg]
  linarith

theorem ac_den {u : ℂ} (hu : 0 ≤ u.im) : I + u ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

theorem ca_ac (hζ : ‖ζ‖ = 1) {u : ℂ} (hu : I + u ≠ 0) : ca ζ (ac ζ u) = u := by
  have h0 := zeta_ne hζ
  have e1 : ζ - ac ζ u = 2 * ζ * u / (I + u) := by unfold ac; field_simp; ring
  have e2 : ζ + ac ζ u = 2 * ζ * I / (I + u) := by unfold ac; field_simp; ring
  rw [ca, e1, e2]
  field_simp

theorem ac_ca (hζ : ‖ζ‖ = 1) {z : ℂ} (hz : ζ + z ≠ 0) : ac ζ (ca ζ z) = z := by
  have h0 := zeta_ne hζ
  have e1 : I - ca ζ z = 2 * I * z / (ζ + z) := by unfold ca; field_simp; ring
  have e2 : I + ca ζ z = 2 * I * ζ / (ζ + z) := by unfold ca; field_simp; ring
  rw [ac, e1, e2]
  field_simp

theorem ca_im (z : ℂ) : (ca ζ z).im = (‖ζ‖ ^ 2 - ‖z‖ ^ 2) / ‖ζ + z‖ ^ 2 := by
  rw [ca, Complex.div_im, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← sub_div]
  congr 1
  simp [Complex.normSq_apply]
  ring

theorem ac_norm (hζ : ‖ζ‖ = 1) {u : ℂ} (hu : 0 < u.im) : ‖ac ζ u‖ < 1 := by
  have h := ac_den hu.le
  rw [ac, norm_div, norm_mul, hζ, one_mul, div_lt_one (norm_pos_iff.2 h)]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]
  nlinarith

theorem ac_norm_real (hζ : ‖ζ‖ = 1) (x : ℝ) : ‖ac ζ x‖ = 1 := by
  have h := ac_den (u := x) (by simp)
  rw [ac, norm_div, norm_mul, hζ, one_mul, div_eq_one_iff_eq (norm_ne_zero_iff.2 h)]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]

theorem ca_bij (hζ : ‖ζ‖ = 1) : IsConformalBijection (ca ζ) (points dWin) (points hWin) := by
  have hD : ∀ z, z ∈ points dWin ↔ ‖z‖ < 1 := fun z => by rw [S10.points_dWin]; exact mem_ball_zero_iff
  refine ⟨?_, fun z hz => ?_, fun z hz w hw h => ?_, fun u hu => ?_⟩
  · intro z hz
    have := ca_den hζ ((hD z).1 hz)
    unfold ca
    exact (DifferentiableAt.div (by fun_prop) (by fun_prop) this).differentiableWithinAt
  · have h1 := (hD z).1 hz
    show 0 < (ca ζ z).im
    rw [ca_im, hζ]
    have := norm_pos_iff.2 (ca_den hζ h1)
    have h2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    apply div_pos <;> [linarith; positivity]
  · rw [← ac_ca hζ (ca_den hζ ((hD z).1 hz)), h, ac_ca hζ (ca_den hζ ((hD w).1 hw))]
  · have hu' : 0 < u.im := hu
    exact ⟨ac ζ u, (hD _).2 (ac_norm hζ hu'), ca_ac hζ (ac_den hu'.le)⟩

theorem norm_ca (z : ℂ) : ‖ca ζ z‖ = dist z ζ / ‖ζ + z‖ := by
  rw [ca, norm_div, norm_mul, norm_I, one_mul, dist_comm, dist_eq_norm]

/-- The coordinate of the disc with values in the strip. -/
def la (ζ z : ℂ) : ℂ := Complex.log (ca ζ z)

theorem log_bij : IsConformalBijection Complex.log (points hWin) (points P07.strip) := by
  have he := P07.Sine.exp_bijection
  have hH : ∀ u : ℂ, u ∈ points hWin → u ∈ slitPlane := fun u hu => Or.inr (ne_of_gt (show 0 < u.im from hu))
  have hle : ∀ z ∈ points P07.strip, Complex.log (Complex.exp z) = z := fun z hz =>
    Complex.log_exp (by linarith [hz.1, Real.pi_pos]) hz.2.le
  refine ⟨fun u hu => (differentiableAt_id.clog (hH u hu)).differentiableWithinAt, fun u hu => ?_,
    fun u hu v hv h => ?_, fun z hz => ⟨_, he.2.mapsTo hz, hle z hz⟩⟩
  · obtain ⟨z, hz, rfl⟩ := he.2.surjOn hu
    rw [hle z hz]; exact hz
  · rw [← Complex.exp_log (slitPlane_ne_zero (hH u hu)), h, Complex.exp_log (slitPlane_ne_zero (hH v hv))]

theorem la_bij (hζ : ‖ζ‖ = 1) : IsConformalBijection (la ζ) (points dWin) (points P07.strip) :=
  InteractingSLE.isConformalBijection_comp log_bij (ca_bij hζ)

theorem la_re (z : ℂ) : (la ζ z).re = Real.log ‖ca ζ z‖ := Complex.log_re _

/-! ### Chord charts -/

theorem frontier_dWin : frontier (onSphere dWin) = pt '' sphere 0 1 := by
  have ho : IsOpen (pt '' IGBlueprint.D) := P103.pt_emb.isOpenMap _ isOpen_ball
  rw [S10.onSphere_dWin, disc, ho.frontier_eq, P103.closure_disk, ← image_sdiff P103.pt_emb.injective]
  congr 1
  ext z
  simp only [IGBlueprint.D, Set.mem_sdiff, mem_closedBall, mem_ball, mem_sphere, not_lt]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

theorem chordChart_spec {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : x ≠ y) :
    ChordChart (S10.chordChart dWin (pt x) (pt y)) (onSphere dWin) (pt x) (pt y) :=
  (S10.chordChart_dWin hx hy h).1

theorem chart_bij {ψ : SphereMap} {x y : Sph} (h : ChordChart ψ (onSphere dWin) x y) :
    IsConformalBijection (localCoord ψ) (points hWin) (points dWin) :=
  Hydro.isConformalBijection_localCoord h.1.1

theorem chart_pt {ψ : SphereMap} {x y : Sph} (h : ChordChart ψ (onSphere dWin) x y) {z : ℂ} (hz : z ∈ H) :
    ψ (pt z) = pt (localCoord ψ z) := by
  obtain ⟨w, -, hw⟩ := h.1.1.2.2.1.mapsTo (show pt z ∈ half from ⟨z, hz, rfl⟩)
  show ψ (pt z) = pt (value (ψ (pt z)))
  rw [← hw]; rfl

theorem chart_lim {ψ : SphereMap} {x y : Sph} (h : ChordChart ψ (onSphere dWin) x y) {p : Sph} {v : ℂ}
    (hv : ψ p = pt v) {u : ℕ → ℂ} (hu : ∀ᶠ n in atTop, u n ∈ H) (hl : Tendsto (fun n => pt (u n)) atTop (𝓝 p)) :
    Tendsto (fun n => localCoord ψ (u n)) atTop (𝓝 v) := by
  have hp : p ∈ closure half := mem_closure_of_tendsto hl (hu.mono fun n hn => ⟨_, hn, rfl⟩)
  have h1 : Tendsto (fun n => ψ (pt (u n))) atTop (𝓝 (pt v)) := by
    rw [← hv]
    exact (h.1.2 p hp).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hl, hu.mono fun n hn => subset_closure ⟨_, hn, rfl⟩⟩)
  refine (P103.pt_emb.isEmbedding.tendsto_nhds_iff).2 (h1.congr' ?_)
  filter_upwards [hu] with n hn using chart_pt h hn

/-- **The chart from the point of coordinate `-ρ` to that of coordinate `ρ`.** -/
theorem chart_form (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) {ψ : SphereMap}
    (h : ChordChart ψ (onSphere dWin) (pt (ac ζ (-ρ : ℝ))) (pt (ac ζ (ρ : ℝ)))) :
    ∃ a : ℝ, 0 < a ∧ ∀ z ∈ H, ca ζ (localCoord ψ z) = ρ * (z - a) / (z + a) := by
  have hφ : IsConformalBijection (fun z => ca ζ (localCoord ψ z)) H H :=
    InteractingSLE.isConformalBijection_comp (ca_bij hζ) (chart_bij h)
  have hden : ∀ x : ℝ, ζ + ac ζ x ≠ 0 := by
    intro x h0
    have hx := ac_den (u := x) (by simp)
    have : ζ + ac ζ x = 2 * ζ * I / (I + x) := by unfold ac; field_simp; ring
    rw [this] at h0
    simp [zeta_ne hζ, hx] at h0
  have hcont : ∀ x : ℝ, ContinuousAt (ca ζ) (ac ζ x) := fun x => by
    unfold ca
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (hden x)
  have hn : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  have t0 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  -- the two boundary limits
  have l0 : Tendsto (fun n : ℕ => ca ζ (localCoord ψ (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I))) atTop (𝓝 ((-ρ : ℝ) : ℂ)) := by
    have := chart_lim h h.2.1 (u := fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I)
      (Eventually.of_forall fun n => by
        show 0 < (_ : ℂ).im
        rw [Complex.im_ofReal_mul, I_im, mul_one]; positivity)
      ((OnePoint.continuous_coe.tendsto (0 : ℂ)).comp (by
        have := ((Complex.continuous_ofReal.tendsto 0).comp t0).mul_const I
        simpa using this))
    have h2 := (hcont (-ρ)).tendsto.comp this
    rwa [ca_ac hζ (ac_den (by simp))] at h2
  have linf : Tendsto (fun n : ℕ => ca ζ (localCoord ψ ((((n : ℝ) + 1 : ℝ) : ℂ) * I))) atTop (𝓝 ((ρ : ℝ) : ℂ)) := by
    have := chart_lim h h.2.2 (u := fun n : ℕ => (((n : ℝ) + 1 : ℝ) : ℂ) * I)
      (Eventually.of_forall fun n => by
        show 0 < (_ : ℂ).im
        rw [Complex.im_ofReal_mul, I_im, mul_one]; positivity)
      (by
        refine (OnePoint.tendsto_coe_infty (X := ℂ)).comp ?_
        rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        simp only [norm_mul, norm_I, mul_one, Complex.norm_real]
        exact tendsto_norm_atTop_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
    have h2 := (hcont ρ).tendsto.comp this
    rwa [ca_ac hζ (ac_den (by simp))] at h2
  have mem0 : ∀ t : ℝ, 0 < t → (t : ℂ) * I ∈ H := fun t ht => by
    show 0 < (_ : ℂ).im
    rw [Complex.im_ofReal_mul, I_im, mul_one]; exact ht
  have c0 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp t0
    rwa [Complex.ofReal_zero] at this
  rcases ExtWangWuLevel.aut_cases hφ with ⟨a, b, ha, hab⟩ | ⟨x₀, a, b, ha, hab⟩
  · exfalso
    have h1 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * ca ζ (localCoord ψ ((((n : ℝ) + 1 : ℝ) : ℂ) * I)))
        atTop (𝓝 (0 * ((ρ : ℝ) : ℂ))) := c0.mul linf
    have h2 : Tendsto (fun n : ℕ => (a : ℂ) * I + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * b) atTop (𝓝 ((a : ℂ) * I + 0 * b)) :=
      tendsto_const_nhds.add (c0.mul_const _)
    have h3 := tendsto_nhds_unique (h1.congr fun n => ?_) h2
    · simp [ha.ne'] at h3
    · rw [hab _ (mem0 _ (hn n))]
      have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast (hn n).ne'
      push_cast; field_simp
  · -- `φ(z) (z - x₀) = b (z - x₀) - a`
    have hrel : ∀ z ∈ H, ca ζ (localCoord ψ z) * (z - x₀) = b * (z - x₀) - a := by
      intro z hz
      have hz0 : z - x₀ ≠ 0 := by
        intro h0
        have hi : 0 < z.im := hz
        rw [sub_eq_zero.1 h0] at hi; simp at hi
      rw [hab z hz, InteractingSLE.WangWu.negInv]
      field_simp; ring
    have hb : (b : ℂ) = ρ := by
      have h1 : Tendsto (fun n : ℕ => ca ζ (localCoord ψ ((((n : ℝ) + 1 : ℝ) : ℂ) * I)) *
          (I - ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * x₀)) atTop (𝓝 (((ρ : ℝ) : ℂ) * (I - 0 * x₀))) :=
        linf.mul (tendsto_const_nhds.sub (c0.mul_const _))
      have h2 : Tendsto (fun n : ℕ => (b : ℂ) * (I - ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * x₀) -
          ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * a) atTop (𝓝 ((b : ℂ) * (I - 0 * x₀) - 0 * a)) :=
        ((tendsto_const_nhds.sub (c0.mul_const _)).const_mul _).sub (c0.mul_const _)
      have h3 := tendsto_nhds_unique (h1.congr fun n => ?_) h2
      · simp only [zero_mul, sub_zero] at h3
        exact (mul_right_cancel₀ I_ne_zero h3).symm
      · have h4 := hrel _ (mem0 _ (hn n))
        have h5 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast (hn n).ne'
        have e : I - ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * x₀ = (((n : ℝ) + 1 : ℝ) * I - x₀) / (n + 1) := by
          push_cast; field_simp
        rw [e, ← mul_div_assoc, h4]
        push_cast; field_simp
    have hx : (2 * ρ : ℂ) * x₀ = -a := by
      have h1 := l0.mul ((c0.mul_const I).sub_const (x₀ : ℂ))
      have h2 : Tendsto (fun n : ℕ => (b : ℂ) * (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I - x₀) - a) atTop
          (𝓝 ((b : ℂ) * (0 * I - x₀) - a)) :=
        (((c0.mul_const I).sub_const (x₀ : ℂ)).const_mul _).sub_const _
      have h3 := tendsto_nhds_unique (h1.congr fun n => hrel _ (mem0 _ (by positivity))) h2
      rw [hb] at h3
      push_cast at h3
      linear_combination h3
    have hx' : 2 * ρ * x₀ = -a := by exact_mod_cast hx
    refine ⟨-x₀, by nlinarith, fun z hz => ?_⟩
    have hz0 : z - x₀ ≠ 0 := by
      intro h0
      have hi : 0 < z.im := hz
      rw [sub_eq_zero.1 h0] at hi; simp at hi
    have hz1 : z + (-x₀ : ℝ) = z - x₀ := by push_cast; ring
    rw [hz1, eq_div_iff hz0, hrel z hz, hb]
    push_cast
    linear_combination -hx

end CriticalFK.P213
