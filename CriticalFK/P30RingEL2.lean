import CriticalFK.P30RingEL
import CriticalFK.S15DefsGeometry

/-! P30: the two extremal lengths of a ring which is conformally a round annulus. -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P30
open CriticalFK.S15

/-- A conformal parametrization of the ring domain `D` with boundary parts `Γa`, `Γb`. -/
structure RingPar (L : ℝ) (h : ℂ → ℂ) (D Γa Γb : Set ℂ) : Prop where
  pos : 0 < L
  cont : ContinuousOn h (cann (Real.exp (-L)))
  diff : DifferentiableOn ℂ h (ann (Real.exp (-L)))
  bij : BijOn h (ann (Real.exp (-L))) D
  inner : ∀ z, ‖z‖ = Real.exp (-L) → h z ∈ Γa
  outer : ∀ z, ‖z‖ = 1 → h z ∈ Γb
  da : Disjoint D Γa
  db : Disjoint D Γb
  ab : Disjoint Γa Γb

variable {L : ℝ} {h : ℂ → ℂ} {D Γa Γb : Set ℂ}

theorem seg_apply (p v : ℂ) (t : Time) : seg p v t = p + (t : ℝ) • v := rfl

theorem RingPar.through_le (H : RingPar L h D Γa Γb) :
    extremalLength volume (crossingFamily D Γa Γb) ≤ ENNReal.ofReal (L / (2 * Real.pi)) := by
  have hL := H.pos
  have hpi := Real.pi_pos
  have hexp : ∀ z ∈ strip L 0 (0 + 2 * Real.pi), Complex.exp z ∈ ann (Real.exp (-L)) :=
    fun z hz => exp_mem_ann hz.1
  have hval : ∀ (s : ℝ) (t : Time), seg ((⟨-L, 0⟩ : ℂ) + s • (⟨0, 2 * Real.pi⟩ : ℂ)) (⟨L, 0⟩ : ℂ) t =
      ⟨-L + t * L, s * (2 * Real.pi)⟩ := fun s t => by
    rw [seg_apply]; apply Complex.ext <;> simp
  have hcrs : crs (⟨0, 2 * Real.pi⟩ : ℂ) (⟨L, 0⟩ : ℂ) = -(2 * Real.pi * L) := by simp [crs]
  have := EL_le_image (isOpen_strip L 0 (0 + 2 * Real.pi)) (f := h ∘ Complex.exp)
    (H.diff.comp Complex.differentiable_exp.differentiableOn hexp)
    (H.bij.injOn.comp (injOn_exp_strip L 0) hexp) (⟨-L, 0⟩ : ℂ) (⟨0, 2 * Real.pi⟩ : ℂ) (⟨L, 0⟩ : ℂ)
    (by rw [hcrs]; exact neg_ne_zero.2 (by positivity)) (fun s hs t h0 h1 => ?_)
    (Δ := crossingFamily D Γa Γb) (fun s hs => ?_)
  · refine this.trans (le_of_eq ?_)
    rw [hcrs, abs_neg, abs_of_pos (by positivity), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    congr 1; field_simp; ring
  · rw [hval]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> nlinarith [hs.1, hs.2]
  · have hn : ∀ t : Time, ‖Complex.exp (seg ((⟨-L, 0⟩ : ℂ) + s • (⟨0, 2 * Real.pi⟩ : ℂ))
        (⟨L, 0⟩ : ℂ) t)‖ = Real.exp (-L + t * L) := fun t => by rw [Complex.norm_exp, hval]
    refine ⟨⟨fun t => h (Complex.exp (seg ((⟨-L, 0⟩ : ℂ) + s • (⟨0, 2 * Real.pi⟩ : ℂ))
        (⟨L, 0⟩ : ℂ) t)), H.cont.comp_continuous (by fun_prop) fun t => ?_⟩, ⟨?_, ?_, ?_⟩,
        fun t => rfl⟩
    · constructor
      · rw [hn]; exact Real.exp_le_exp.2 (by nlinarith [t.2.1])
      · rw [hn]; exact Real.exp_le_one_iff.2 (by nlinarith [t.2.2])
    · refine H.inner _ ?_; rw [hn]; simp
    · refine H.outer _ ?_; rw [hn]; simp
    · intro t h0 h1
      refine H.bij.mapsTo ⟨?_, ?_⟩
      · rw [hn]; exact Real.exp_lt_exp.2 (by nlinarith)
      · rw [hn]; exact Real.exp_lt_one_iff.2 (by nlinarith)

/-- Inverse images of curves. -/
theorem RingPar.pull (H : RingPar L h D Γa Γb) {T : Type*} [TopologicalSpace T] {g : T → ℂ}
    (hg : Continuous g) (hD : ∀ t, g t ∈ D) :
    ∃ G : C(T, ℂ), ∀ t, G t ∈ ann (Real.exp (-L)) ∧ h (G t) = g t := by
  have hinv := continuousOn_inv_holo (isOpen_ann _) H.diff H.bij.injOn
  rw [H.bij.image_eq] at hinv
  refine ⟨⟨fun t => Function.invFunOn h (ann (Real.exp (-L))) (g t),
    hinv.comp_continuous hg hD⟩, fun t => ?_⟩
  obtain ⟨z, hz, e⟩ := H.bij.surjOn (hD t)
  exact ⟨Function.invFunOn_mem ⟨z, hz, e⟩, Function.invFunOn_eq ⟨z, hz, e⟩⟩

theorem RingPar.circle_not (H : RingPar L h D Γa Γb) {ζ η : Curve ℂ}
    (hζ : ∀ t, -L < (ζ t).re ∧ (ζ t).re < 0)
    (h1 : ζ ⟨1, by norm_num⟩ ≠ ζ ⟨0, by norm_num⟩) (hη : ∀ t, η t = h (Complex.exp (ζ t))) :
    ¬ ContractibleIn D η := by
  rintro ⟨K, k0, ⟨x, k1⟩, k2, k3⟩
  obtain ⟨G, hG⟩ := H.pull K.continuous k3
  have hr := Real.exp_pos (-L)
  obtain ⟨F, hF⟩ := exists_log_square G fun p => ann_ne_zero hr (hG p).1
  have inj : ∀ p q, K p = K q → Complex.exp (F p) = Complex.exp (F q) := fun p q e => by
    rw [hF, hF]
    exact H.bij.injOn (hG p).1 (hG q).1 (by rw [(hG p).2, (hG q).2, e])
  -- the period is constant
  have per := const_exp (φ := ⟨fun s => F (s, ⟨1, by norm_num⟩) - F (s, ⟨0, by norm_num⟩),
    by fun_prop⟩) (fun s t => by
      have : ∀ s, Complex.exp (F (s, ⟨1, by norm_num⟩) - F (s, ⟨0, by norm_num⟩)) = 1 := fun s => by
        rw [Complex.exp_sub, inj _ _ (k2 s), div_self (Complex.exp_ne_zero _)]
      exact (this s).trans (this t).symm) ⟨0, by norm_num⟩ ⟨1, by norm_num⟩
  have end1 := const_exp (φ := ⟨fun t => F (⟨1, by norm_num⟩, t), by fun_prop⟩)
    (fun s t => inj _ _ ((k1 s).trans (k1 t).symm)) ⟨1, by norm_num⟩ ⟨0, by norm_num⟩
  have start := const_exp (φ := ⟨fun t => F (⟨0, by norm_num⟩, t) - ζ t, by fun_prop⟩)
    (fun s t => by
      have : ∀ t, Complex.exp (F (⟨0, by norm_num⟩, t) - ζ t) = 1 := fun t => by
        have e : Complex.exp (F (⟨0, by norm_num⟩, t)) = Complex.exp (ζ t) := by
          rw [hF]
          refine H.bij.injOn (hG _).1 (exp_mem_ann (hζ t)) ?_
          rw [(hG _).2, k0, hη]
        rw [Complex.exp_sub, e, div_self (Complex.exp_ne_zero _)]
      exact (this s).trans (this t).symm) ⟨1, by norm_num⟩ ⟨0, by norm_num⟩
  simp only [ContinuousMap.coe_mk] at per end1 start
  rw [end1, sub_self] at per
  apply h1
  linear_combination per - start

/-- The loops of the domain which are not contractible in it. -/
def essentialIn (D : Set ℂ) : Set (Curve ℂ) :=
  {γ | γ ⟨0, by norm_num⟩ = γ ⟨1, by norm_num⟩ ∧ (∀ t, γ t ∈ D) ∧ ¬ ContractibleIn D γ}

theorem RingPar.essential_le (H : RingPar L h D Γa Γb) :
    extremalLength volume (essentialIn D) ≤ ENNReal.ofReal (2 * Real.pi / L) := by
  have hL := H.pos
  have hpi := Real.pi_pos
  have hexp : ∀ z ∈ strip L 0 (0 + 2 * Real.pi), Complex.exp z ∈ ann (Real.exp (-L)) :=
    fun z hz => exp_mem_ann hz.1
  have hval : ∀ (s : ℝ) (t : Time), seg ((⟨-L, 0⟩ : ℂ) + s • (⟨L, 0⟩ : ℂ)) (⟨0, 2 * Real.pi⟩ : ℂ) t =
      ⟨-L + s * L, t * (2 * Real.pi)⟩ := fun s t => by
    rw [seg_apply]; apply Complex.ext <;> simp
  have hcrs : crs (⟨L, 0⟩ : ℂ) (⟨0, 2 * Real.pi⟩ : ℂ) = 2 * Real.pi * L := by simp [crs]; ring
  have := EL_le_image (isOpen_strip L 0 (0 + 2 * Real.pi)) (f := h ∘ Complex.exp)
    (H.diff.comp Complex.differentiable_exp.differentiableOn hexp)
    (H.bij.injOn.comp (injOn_exp_strip L 0) hexp) (⟨-L, 0⟩ : ℂ) (⟨L, 0⟩ : ℂ) (⟨0, 2 * Real.pi⟩ : ℂ)
    (by rw [hcrs]; positivity) (fun s hs t h0 h1 => ?_)
    (Δ := essentialIn D) (fun s hs => ?_)
  · refine this.trans (le_of_eq ?_)
    rw [hcrs, abs_of_pos (by positivity), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    congr 1; field_simp; ring
  · rw [hval]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> nlinarith [hs.1, hs.2]
  · have hre : ∀ t : Time, -L < (seg ((⟨-L, 0⟩ : ℂ) + s • (⟨L, 0⟩ : ℂ))
        (⟨0, 2 * Real.pi⟩ : ℂ) t).re ∧ (seg ((⟨-L, 0⟩ : ℂ) + s • (⟨L, 0⟩ : ℂ))
        (⟨0, 2 * Real.pi⟩ : ℂ) t).re < 0 := fun t => by
      rw [hval]; constructor <;> simp only <;> nlinarith [hs.1, hs.2]
    refine ⟨⟨fun t => h (Complex.exp (seg ((⟨-L, 0⟩ : ℂ) + s • (⟨L, 0⟩ : ℂ))
        (⟨0, 2 * Real.pi⟩ : ℂ) t)), H.diff.continuousOn.comp_continuous (by fun_prop)
        fun t => exp_mem_ann (hre t)⟩, ⟨?_, fun t => H.bij.mapsTo (exp_mem_ann (hre t)), ?_⟩,
        fun t => rfl⟩
    · show h (Complex.exp _) = h (Complex.exp _)
      rw [hval, hval]
      congr 1
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-1, ?_⟩
      apply Complex.ext <;> simp
    · refine H.circle_not hre (fun e => ?_) (fun t => rfl)
      rw [hval, hval] at e
      have := congrArg Complex.im e
      simp at this

theorem RingPar.le_essential (H : RingPar L h D Γa Γb) :
    ENNReal.ofReal (2 * Real.pi / L) ≤ extremalLength volume (essentialIn D) := by
  have hL := H.pos
  have hpi := Real.pi_pos
  have key := le_EL_ring hL H.diff H.bij (ℓ := 2 * Real.pi) (by positivity) (Δ := essentialIn D)
    (fun η hη => hη.2.1) (fun η hη γ hγ hγη => ?_)
  · refine (le_of_eq ?_).trans key
    congr 1; field_simp
  · obtain ⟨ζ, rfl⟩ := exists_log_curve γ fun t => ann_ne_zero (Real.exp_pos (-L)) (hγ t)
    refine le_trans ?_ (log_len ζ)
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : Complex.exp (ζ ⟨1, by norm_num⟩) = Complex.exp (ζ ⟨0, by norm_num⟩) := by
      refine H.bij.injOn (hγ _) (hγ _) ?_
      have := hη.1
      rw [hγη, hγη] at this
      exact this.symm
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
    have hre : ∀ t, -L < (ζ t).re ∧ (ζ t).re < 0 := fun t => by
      have := hγ t
      have h1 : Real.exp (-L) < ‖Complex.exp (ζ t)‖ := this.1
      have h2 : ‖Complex.exp (ζ t)‖ < 1 := this.2
      rw [Complex.norm_exp] at h1 h2
      exact ⟨Real.exp_lt_exp.1 h1, Real.exp_lt_one_iff.1 h2⟩
    have hn0 : n ≠ 0 := by
      rintro rfl
      apply hη.2.2
      have hc : ∀ s : Time, ∀ t : Time,
          -L < (((1 - (s : ℝ) : ℝ) : ℂ) * ζ t + ((s : ℝ) : ℂ) * ζ ⟨0, by norm_num⟩).re ∧
          (((1 - (s : ℝ) : ℝ) : ℂ) * ζ t + ((s : ℝ) : ℂ) * ζ ⟨0, by norm_num⟩).re < 0 := by
        intro s t
        have a := hre t; have b := hre ⟨0, by norm_num⟩
        have s0 := s.2.1; have s1 := s.2.2
        simp only [Complex.add_re, Complex.re_ofReal_mul]
        rcases eq_or_lt_of_le s0 with h | h
        · rw [← h]; constructor <;> linarith
        · constructor <;> nlinarith
      refine ⟨⟨fun p => h (Complex.exp (((1 - (p.1 : ℝ) : ℝ) : ℂ) * ζ p.2 +
        ((p.1 : ℝ) : ℂ) * ζ ⟨0, by norm_num⟩)), H.diff.continuousOn.comp_continuous (by fun_prop)
          fun p => exp_mem_ann (hc p.1 p.2)⟩, fun t => ?_, ⟨h (Complex.exp (ζ ⟨0, by norm_num⟩)),
          fun t => ?_⟩, fun s => ?_, fun p => H.bij.mapsTo (exp_mem_ann (hc p.1 p.2))⟩
      · rw [hγη]; simp [expC]
      · simp
      · have : ζ ⟨1, by norm_num⟩ = ζ ⟨0, by norm_num⟩ := by simpa using hn
        simp only [ContinuousMap.coe_mk, this]
    rw [hn, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_mul, norm_mul, Complex.norm_I,
      Complex.norm_real, Complex.norm_two, mul_one, Real.norm_of_nonneg hpi.le, Complex.norm_intCast]
    have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    nlinarith

end CriticalFK.P30
