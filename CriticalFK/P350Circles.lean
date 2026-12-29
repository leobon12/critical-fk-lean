import CriticalFK.S16DefsConformal
import CriticalFK.P30RingEL2
import CriticalFK.P30Sph

/-! P350: round circles on the sphere. A family of concentric circles with large ratio of radii has
small extremal length; this produces circles with small preimage, and circles which do not cross a
deep stack of rings. Here the sphere carries the chordal metric, as in the definition of `imageEL`. -/

noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P350
open CriticalFK.S15 CriticalFK.S16 CriticalFK.P30

local instance : MetricSpace ST2.Sphere := IGBlueprint.Lib.CurveBorel.sphMetric

/-- The circle with centre `c` and radius `exp s`, in the plane. -/
def pcirc (c : ℂ) (s : ℝ) : Curve ℂ :=
  ⟨fun t => c + Complex.exp ⟨s, (t : ℝ) * (2 * Real.pi)⟩, by
    have : Continuous fun t : Time => (⟨s, (t : ℝ) * (2 * Real.pi)⟩ : ℂ) := by
      have h : (fun t : Time => (⟨s, (t : ℝ) * (2 * Real.pi)⟩ : ℂ)) =
          fun t : Time => (s : ℂ) + (((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        funext t; apply Complex.ext <;> simp
      rw [h]; fun_prop
    fun_prop⟩

theorem pcirc_apply (c : ℂ) (s : ℝ) (t : Time) :
    pcirc c s t = c + Complex.exp ⟨s, (t : ℝ) * (2 * Real.pi)⟩ := rfl

/-- The circle on the sphere. -/
def circ (c : ℂ) (s : ℝ) : Curve ST2.Sphere :=
  ⟨fun t => pt (pcirc c s t), isOpenEmbedding_pt.continuous.comp (pcirc c s).continuous⟩

theorem circ_apply (c : ℂ) (s : ℝ) (t : Time) : circ c s t = pt (pcirc c s t) := rfl

theorem norm_pcirc (c : ℂ) (s : ℝ) (t : Time) : ‖pcirc c s t - c‖ = Real.exp s := by
  rw [pcirc_apply, add_sub_cancel_left, Complex.norm_exp]

theorem pcirc_surj {c w : ℂ} {s : ℝ} (h : ‖w - c‖ = Real.exp s) : ∃ t, pcirc c s t = w := by
  have hpi := Real.pi_pos
  have h0 : w - c ≠ 0 := norm_pos_iff.1 (h ▸ Real.exp_pos s)
  have hlog : (Complex.log (w - c)).re = s := by rw [Complex.log_re, h, Real.log_exp]
  have h1 := Complex.neg_pi_lt_arg (w - c)
  have h2 := Complex.arg_le_pi (w - c)
  have key : ∀ (n : ℤ) (t : Time), (t : ℝ) * (2 * Real.pi) = Complex.arg (w - c) + n * (2 * Real.pi) →
      pcirc c s t = w := by
    intro n t ht
    rw [pcirc_apply]
    have : Complex.exp ⟨s, (t : ℝ) * (2 * Real.pi)⟩ = w - c := by
      rw [← Complex.exp_log h0, Complex.exp_eq_exp_iff_exists_int]
      refine ⟨n, ?_⟩
      apply Complex.ext
      · simp [hlog, Complex.log_re, h]
      · simp [Complex.log_im, ht]
    rw [this]; ring
  rcases le_or_gt 0 (Complex.arg (w - c)) with h3 | h3
  · refine ⟨⟨Complex.arg (w - c) / (2 * Real.pi), by positivity, ?_⟩, key 0 _ ?_⟩
    · rw [div_le_one (by positivity)]; linarith
    · simp only [Int.cast_zero, zero_mul, add_zero]; field_simp
  · refine ⟨⟨(Complex.arg (w - c) + 2 * Real.pi) / (2 * Real.pi),
      div_nonneg (by linarith) (by positivity), ?_⟩, key 1 _ ?_⟩
    · rw [div_le_one (by positivity)]; linarith
    · simp only [Int.cast_one, one_mul]; field_simp

def circFam (c : ℂ) (a b : ℝ) : Set (Curve ST2.Sphere) := {γ | ∃ s ∈ Ioo a b, γ = circ c s}

theorem EL_pcirc_le (c : ℂ) {a b : ℝ} (hab : a < b) :
    extremalLength volume {γ : Curve ℂ | ∃ s ∈ Ioo a b, γ = pcirc c s} ≤
      ENNReal.ofReal (2 * Real.pi / (b - a)) := by
  set L := b - a with hLd
  have hL : 0 < L := sub_pos.2 hab
  have hpi := Real.pi_pos
  have hval : ∀ (s : ℝ) (t : Time), seg ((⟨-L, 0⟩ : ℂ) + s • (⟨L, 0⟩ : ℂ)) (⟨0, 2 * Real.pi⟩ : ℂ) t =
      ⟨-L + s * L, t * (2 * Real.pi)⟩ := fun s t => by
    rw [seg_apply]; apply Complex.ext <;> simp
  have hcrs : crs (⟨L, 0⟩ : ℂ) (⟨0, 2 * Real.pi⟩ : ℂ) = 2 * Real.pi * L := by simp [crs]; ring
  have := EL_le_image (isOpen_strip L 0 (0 + 2 * Real.pi))
    (f := fun z => c + Complex.exp (b + z))
    (by fun_prop) (fun z hz w hw e => ?_) (⟨-L, 0⟩ : ℂ) (⟨L, 0⟩ : ℂ) (⟨0, 2 * Real.pi⟩ : ℂ)
    (by rw [hcrs]; positivity) (fun s hs t h0 h1 => ?_)
    (Δ := {γ : Curve ℂ | ∃ s ∈ Ioo a b, γ = pcirc c s}) (fun s hs => ?_)
  · refine this.trans (le_of_eq ?_)
    rw [hcrs, abs_of_pos (by positivity), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    congr 1; field_simp; ring
  · refine injOn_exp_strip L 0 hz hw ?_
    have e' := add_left_cancel e
    rw [Complex.exp_add, Complex.exp_add] at e'
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) e'
  · rw [hval]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> nlinarith [hs.1, hs.2]
  · refine ⟨pcirc c (b + (-L + s * L)), ⟨_, ⟨?_, ?_⟩, rfl⟩, fun t => ?_⟩
    · nlinarith [hs.1]
    · nlinarith [hs.2]
    · rw [hval, pcirc_apply]
      congr 2
      apply Complex.ext <;> simp

/-- **Concentric circles are short in the mean** (extremal length `2π / log` of the ratio). -/
theorem EL_circ_le (c : ℂ) {a b : ℝ} (hab : a < b) :
    extremalLength roundArea (circFam c a b) ≤ ENNReal.ofReal (2 * Real.pi / (b - a)) := by
  refine le_trans ?_ (EL_pcirc_le c hab)
  refine sphChart.extremalLength_le exists_density_univ fun γ hγ => ?_
  obtain ⟨s, hs, rfl⟩ := hγ
  exact ⟨circ c s, ⟨s, hs, rfl⟩, fun t _ _ => ⟨mem_univ _, rfl⟩⟩

theorem mem_mapped (f : ST2.Sphere ≃ₜ ST2.Sphere) {Γ : Set (Curve ST2.Sphere)} {γ : Curve ST2.Sphere}
    (h : (⟨fun t => f.symm (γ t), f.symm.continuous.comp γ.continuous⟩ : Curve ST2.Sphere) ∈ Γ) :
    γ ∈ mappedFamily f Γ :=
  ⟨_, h, ContinuousMap.ext fun t => f.apply_symm_apply (γ t)⟩

/-- Some circle of a thick annulus has a small preimage. -/
theorem exists_small (f : ST2.Sphere ≃ₜ ST2.Sphere) {c₀ : ℝ≥0∞} {δ : ℝ}
    (h : c₀ ≤ imageEL f (sphericalAdvance δ)) (c : ℂ) {a b : ℝ} (hab : a < b)
    (hc : ENNReal.ofReal (2 * Real.pi / (b - a)) < c₀) :
    ∃ s ∈ Ioo a b, ∀ w w' : ℂ, ‖w - c‖ = Real.exp s → ‖w' - c‖ = Real.exp s →
      IGBlueprint.sdist (f.symm (pt w)) (f.symm (pt w')) < Real.pi / 2 * δ := by
  by_contra hne
  push Not at hne
  refine absurd (h.trans ((extremalLength_anti _ ?_).trans (EL_circ_le c hab))) (not_le.2 hc)
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨w, w', h1, h2, h3⟩ := hne s hs
  obtain ⟨t, rfl⟩ := pcirc_surj h1
  obtain ⟨t', rfl⟩ := pcirc_surj h2
  refine mem_mapped f ⟨t, t', ?_⟩
  have h4 := h3.trans (IGBlueprint.Lib.CurveBorel.sdist_le_dist _ _)
  exact le_of_mul_le_mul_left h4 (by positivity)

end CriticalFK.P350
