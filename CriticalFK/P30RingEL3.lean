import CriticalFK.P30RingEL2

/-! P30: the lower bound for the curves through the ring, and the product. -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P30
open CriticalFK.S15

variable {L : ℝ} {h : ℂ → ℂ} {D Γa Γb : Set ℂ}

/-- Points of the domain near a boundary part come from points near that boundary circle. -/
theorem RingPar.near_inner (H : RingPar L h D Γa Γb) {x : ℂ} (hx : x ∈ Γa) {b : ℝ}
    (hb : Real.exp (-L) < b) :
    ∀ᶠ y in 𝓝 x, ∀ z ∈ ann (Real.exp (-L)), h z = y → ‖z‖ < b := by
  have hK : IsCompact (cann (Real.exp (-L)) ∩ {z | b ≤ ‖z‖}) :=
    (isCompact_cann _).inter_right (isClosed_le continuous_const continuous_norm)
  have hc := (hK.image_of_continuousOn (H.cont.mono inter_subset_left)).isClosed
  have hn : x ∉ h '' (cann (Real.exp (-L)) ∩ {z | b ≤ ‖z‖}) := by
    rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
    rcases eq_or_lt_of_le hz.2 with e | e
    · exact disjoint_left.1 H.ab hx (H.outer z e)
    · exact disjoint_left.1 H.da (H.bij.mapsTo ⟨hb.trans_le hz', e⟩) hx
  filter_upwards [hc.isOpen_compl.mem_nhds hn] with y hy z hz e
  by_contra h'
  exact hy ⟨z, ⟨⟨hz.1.le, hz.2.le⟩, not_lt.1 h'⟩, e⟩

theorem RingPar.near_outer (H : RingPar L h D Γa Γb) {x : ℂ} (hx : x ∈ Γb) {b : ℝ}
    (hb : b < 1) :
    ∀ᶠ y in 𝓝 x, ∀ z ∈ ann (Real.exp (-L)), h z = y → b < ‖z‖ := by
  have hK : IsCompact (cann (Real.exp (-L)) ∩ {z | ‖z‖ ≤ b}) :=
    (isCompact_cann _).inter_right (isClosed_le continuous_norm continuous_const)
  have hc := (hK.image_of_continuousOn (H.cont.mono inter_subset_left)).isClosed
  have hn : x ∉ h '' (cann (Real.exp (-L)) ∩ {z | ‖z‖ ≤ b}) := by
    rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
    rcases eq_or_lt_of_le hz.1 with e | e
    · exact disjoint_left.1 H.ab (H.inner z e.symm) hx
    · exact disjoint_left.1 H.db (H.bij.mapsTo ⟨e, lt_of_le_of_lt hz' hb⟩) hx
  filter_upwards [hc.isOpen_compl.mem_nhds hn] with y hy z hz e
  by_contra h'
  exact hy ⟨z, ⟨⟨hz.1.le, hz.2.le⟩, not_lt.1 h'⟩, e⟩

theorem exists_time_zero {P : Time → Prop} (h : ∀ᶠ t in 𝓝 (⟨0, by norm_num⟩ : Time), P t) :
    ∃ t : Time, 0 < (t : ℝ) ∧ (t : ℝ) < 1 / 2 ∧ P t := by
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 h
  have h1 : 0 < min (ε / 2) (1 / 4) := by positivity
  have h2 := min_le_left (ε / 2) (1 / 4 : ℝ)
  have h3 := min_le_right (ε / 2) (1 / 4 : ℝ)
  refine ⟨⟨min (ε / 2) (1 / 4), h1.le, by linarith⟩, h1, by simp only; linarith, hP ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos h1]; linarith

theorem exists_time_one {P : Time → Prop} (h : ∀ᶠ t in 𝓝 (⟨1, by norm_num⟩ : Time), P t) :
    ∃ t : Time, 1 / 2 < (t : ℝ) ∧ (t : ℝ) < 1 ∧ P t := by
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 h
  have h1 : 0 < min (ε / 2) (1 / 4) := by positivity
  have h2 := min_le_left (ε / 2) (1 / 4 : ℝ)
  have h3 := min_le_right (ε / 2) (1 / 4 : ℝ)
  refine ⟨⟨1 - min (ε / 2) (1 / 4), by linarith, by linarith⟩, by simp only; linarith,
    by simp only; linarith, hP ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq]
  have : (1 - min (ε / 2) (1 / 4) - 1 : ℝ) = -min (ε / 2) (1 / 4) := by ring
  rw [this, abs_neg, abs_of_pos h1]; linarith

theorem RingPar.le_through_eps (H : RingPar L h D Γa Γb) {ε : ℝ} (hε : 0 < ε) (hε' : 2 * ε ≤ L) :
    ENNReal.ofReal ((L - 2 * ε) ^ 2 / (2 * Real.pi * L)) ≤
      extremalLength volume (crossingFamily D Γa Γb) := by
  have hL := H.pos
  let Δ : Set (Curve ℂ) := {η | (∀ t, η t ∈ D) ∧ ∀ γ : Curve ℂ,
    (∀ t, γ t ∈ ann (Real.exp (-L))) → (∀ t, η t = h (γ t)) →
      ENNReal.ofReal (L - 2 * ε) ≤ lineIntegral rlog γ}
  refine (le_EL_ring hL H.diff H.bij (ℓ := L - 2 * ε) (by linarith) (Δ := Δ)
    (fun η hη => hη.1) fun η hη => hη.2).trans (comparison' volume ?_)
  intro γ hγ
  obtain ⟨a, a0, a1, ha⟩ := exists_time_zero ((γ.continuous.tendsto _).eventually
    (H.near_inner hγ.1 (b := Real.exp (-L + ε)) (Real.exp_lt_exp.2 (by linarith))))
  obtain ⟨b, b0, b1, hb⟩ := exists_time_one ((γ.continuous.tendsto _).eventually
    (H.near_outer hγ.2.1 (b := Real.exp (-ε)) (Real.exp_lt_one_iff.2 (by linarith))))
  have hf : ∀ t : Time, 0 < (a : ℝ) + t * (b - a) ∧ (a : ℝ) + t * (b - a) < 1 := fun t => by
    have := t.2.1; have := t.2.2
    constructor <;> nlinarith
  let f : C(Time, Time) := ⟨fun t => ⟨(a : ℝ) + t * (b - a), (hf t).1.le, (hf t).2.le⟩, by fun_prop⟩
  have f0 : f ⟨0, by norm_num⟩ = a := Subtype.ext (by simp [f])
  have f1 : f ⟨1, by norm_num⟩ = b := Subtype.ext (by simp [f])
  refine ⟨γ.comp f, ⟨fun t => hγ.2.2 (f t) (hf t).1 (hf t).2, fun g hg e => ?_⟩, f,
    Or.inl fun s t hst => ?_, rfl⟩
  · obtain ⟨ζ, rfl⟩ := exists_log_curve g fun t => ann_ne_zero (Real.exp_pos (-L)) (hg t)
    refine le_trans ?_ (log_len ζ)
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have e0 := ha _ (hg ⟨0, by norm_num⟩) (by rw [← e]; show γ (f _) = _; rw [f0])
    have e1 := hb _ (hg ⟨1, by norm_num⟩) (by rw [← e]; show γ (f _) = _; rw [f1])
    change ‖Complex.exp (ζ ⟨0, _⟩)‖ < _ at e0
    change _ < ‖Complex.exp (ζ ⟨1, _⟩)‖ at e1
    rw [Complex.norm_exp, Real.exp_lt_exp] at e0 e1
    rw [dist_eq_norm]
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.sub_re]; linarith
  · show (a : ℝ) + s * (b - a) ≤ a + t * (b - a)
    have : (s : ℝ) ≤ t := hst
    have : (0 : ℝ) ≤ b - a := by linarith
    nlinarith

theorem RingPar.le_through (H : RingPar L h D Γa Γb) :
    ENNReal.ofReal (L / (2 * Real.pi)) ≤ extremalLength volume (crossingFamily D Γa Γb) := by
  have hL := H.pos
  have hpi := Real.pi_pos
  have ht : Tendsto (fun ε : ℝ => ENNReal.ofReal ((L - 2 * ε) ^ 2 / (2 * Real.pi * L))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (L / (2 * Real.pi)))) := by
    have hc : Continuous fun ε : ℝ => ENNReal.ofReal ((L - 2 * ε) ^ 2 / (2 * Real.pi * L)) := by
      exact ENNReal.continuous_ofReal.comp (by fun_prop)
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have e : (L - 2 * 0) ^ 2 / (2 * Real.pi * L) = L / (2 * Real.pi) := by field_simp; ring
    rwa [e] at this
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < L / 2 by linarith)] with ε hε
  exact H.le_through_eps hε.1 (by linarith [hε.2])

theorem RingPar.through_eq (H : RingPar L h D Γa Γb) :
    extremalLength volume (crossingFamily D Γa Γb) = ENNReal.ofReal (L / (2 * Real.pi)) :=
  le_antisymm H.through_le H.le_through

theorem RingPar.essential_eq (H : RingPar L h D Γa Γb) :
    extremalLength volume (essentialIn D) = ENNReal.ofReal (2 * Real.pi / L) :=
  le_antisymm H.essential_le H.le_essential

theorem RingPar.reciprocity (H : RingPar L h D Γa Γb) :
    0 < extremalLength volume (crossingFamily D Γa Γb) ∧
    extremalLength volume (crossingFamily D Γa Γb) < ∞ ∧
    0 < extremalLength volume (essentialIn D) ∧ extremalLength volume (essentialIn D) < ∞ ∧
    extremalLength volume (crossingFamily D Γa Γb) * extremalLength volume (essentialIn D) = 1 := by
  have hL := H.pos
  have hpi := Real.pi_pos
  rw [H.through_eq, H.essential_eq]
  refine ⟨ENNReal.ofReal_pos.2 (by positivity), ENNReal.ofReal_lt_top,
    ENNReal.ofReal_pos.2 (by positivity), ENNReal.ofReal_lt_top, ?_⟩
  rw [← ENNReal.ofReal_mul (by positivity)]
  have : L / (2 * Real.pi) * (2 * Real.pi / L) = 1 := by field_simp
  rw [this, ENNReal.ofReal_one]

end CriticalFK.P30
