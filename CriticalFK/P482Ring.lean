import CriticalFK.P482Disc

/-! A closed ring along the unit circle, given by a map `Q (angle) (height)` of period 1 in the angle; the outer
side `Q · 1` is the unit circle, the inner side `Q · 0` may have pinches. If it has none, a homeomorphism
of the disc squeezes the ring radially to the circle. -/
noncomputable section
open Set Filter Topology Metric
namespace CriticalFK.P482
open InteractingSLE.WangWu
open LQGMetric.JordanMap (IsJordanCurve)

structure Ring (Q : ℝ → ℝ → ℂ) : Prop where
  cont : Continuous fun p : ℝ × ℝ => Q p.1 p.2
  per : ∀ θ s, Q (θ + 1) s = Q θ s
  top : ∀ θ, ‖Q θ 1‖ = 1
  low : ∀ θ, ∀ s ∈ Ico (0 : ℝ) 1, ‖Q θ s‖ < 1
  inj : ∀ θ θ', ∀ s ∈ Ioc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, Q θ s = Q θ' s' → s = s' ∧ ∃ n : ℤ, θ - θ' = n
  onto : ∀ u : ℂ, ‖u‖ = 1 → ∃ θ, Q θ 1 = u

/-- No pinches. -/
def Embedded (Q : ℝ → ℝ → ℂ) : Prop := ∀ θ θ', Q θ 0 = Q θ' 0 → ∃ n : ℤ, θ - θ' = n

variable {Q : ℝ → ℝ → ℂ}

theorem Ring.per_int (h : Ring Q) (θ s : ℝ) (n : ℤ) : Q (θ + n) s = Q θ s := by
  have hp : Function.Periodic (fun θ => Q θ s) 1 := fun θ => h.per θ s
  have := hp.int_mul n θ
  simpa using this

theorem Ring.le_one (h : Ring Q) (θ : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ‖Q θ s‖ ≤ 1 := by
  rcases hs.2.eq_or_lt with e | e
  · rw [e]; exact (h.top θ).le
  · exact (h.low θ s ⟨hs.1, e⟩).le

theorem Ring.fract (h : Ring Q) (θ s : ℝ) : Q (Int.fract θ) s = Q θ s := by
  have := h.per_int (Int.fract θ) s ⌊θ⌋
  rwa [Int.fract_add_floor, eq_comm] at this

/-- A set which is preconnected, off a Jordan curve of the closed disc, and meets the unit circle, is outside. -/
theorem outside_of_unit {J S : Set ℂ} (hJ : IsJordanCurve J) (hJb : J ⊆ closedBall 0 1) (hS : IsPreconnected S)
    (hd : Disjoint S J) {u : ℂ} (hu : u ∈ S) (hu1 : ‖u‖ = 1) : S ⊆ jordanOut J := by
  rcases InteractingSLE.WangWu.IsPreconnected.subset_jordanIn_or_subset_jordanOut hJ hS hd with h | h
  · have := IGBlueprint.Lib.N30_1Disk.jordanIn_subset_ball hJ hJb (h hu)
    rw [mem_ball_zero_iff, hu1] at this
    exact absurd this (lt_irrefl _)
  · exact h

/-- Continuity through a compact parametrization. -/
theorem continuousOn_of_param {X : Type*} [TopologicalSpace X] {K : Set X} {A : Set ℂ} {q : X → ℂ} {g : ℂ → ℂ}
    (hK : IsCompact K) (hq : ContinuousOn q K) (hA : q '' K = A) (hg : ContinuousOn (fun x => g (q x)) K) :
    ContinuousOn g A := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let k : K → A := fun x => ⟨q x, hA ▸ mem_image_of_mem q x.2⟩
  have hk : Continuous k := (hq.domRestrict).subtype_mk _
  have hs : Function.Surjective k := by
    rintro ⟨z, hz⟩
    obtain ⟨x, hx, e⟩ := hA.symm ▸ hz
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  have hquot : IsQuotientMap k := hk.isClosedMap.isQuotientMap hk hs
  rw [continuousOn_iff_continuous_domRestrict, hquot.continuous_iff]
  exact hg.domRestrict

section Squeeze
variable (h : Ring Q)

/-- An angle of a point. -/
def ang (z : ℂ) : ℝ := if hz : z = 0 then 0 else
  (h.onto (z / (‖z‖ : ℝ)) (mem_sphere_zero_iff_norm.1
    (InteractingSLE.Foundations.Schoenflies.div_norm_mem_sphere hz))).choose

theorem ang_spec {z : ℂ} (hz : z ≠ 0) : Q (ang h z) 1 = z / (‖z‖ : ℝ) := by
  rw [ang, dite_eq_right hz]
  exact (h.onto (z / (‖z‖ : ℝ)) (mem_sphere_zero_iff_norm.1
    (InteractingSLE.Foundations.Schoenflies.div_norm_mem_sphere hz))).choose_spec

theorem ang_smul (θ : ℝ) {r : ℝ} (hr : 0 < r) : ∃ n : ℤ, ang h (r * Q θ 1) - θ = n := by
  have h1 : (r : ℂ) * Q θ 1 ≠ 0 := by
    refine mul_ne_zero (by exact_mod_cast hr.ne') fun h0 => ?_
    have := h.top θ; rw [h0, norm_zero] at this; exact zero_ne_one this
  have h2 := ang_spec h h1
  rw [norm_mul, h.top, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, mul_one,
    mul_div_cancel_left₀ _ (by exact_mod_cast hr.ne')] at h2
  exact (h.inj _ _ 1 (by simp) 1 (by simp) h2).2

theorem ang_val (θ s : ℝ) {r : ℝ} (hr : 0 < r) : Q (ang h (r * Q θ 1)) s = Q θ s := by
  obtain ⟨n, hn⟩ := ang_smul h θ hr
  rw [show ang h (r * Q θ 1) = θ + n by linarith, h.per_int]

include h in
theorem norm_rad (θ : ℝ) {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ) * Q θ 1‖ = r := by
  rw [norm_mul, h.top, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, mul_one]

end Squeeze

/-- **The radial squeeze** of an embedded ring. -/
theorem squeeze (h : Ring Q) (he : Embedded Q) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ W : ℂ ≃ₜ ℂ, W '' closedBall 0 1 = closedBall 0 1 ∧ W '' sphere 0 1 = sphere 0 1 ∧
      ∀ θ, ∀ s ∈ Icc (0 : ℝ) 1, W (Q θ s) = ((1 - ρ * (1 - s) : ℝ) : ℂ) * Q θ 1 := by
  have hr : 0 < 1 - ρ := by linarith
  let R : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  have hR : IsCompact R := isCompact_Icc.prod isCompact_Icc
  let q : ℝ × ℝ → ℂ := fun p => ((1 - ρ * (1 - p.2) : ℝ) : ℂ) * Q p.1 1
  have hpos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < 1 - ρ * (1 - s) := by nlinarith [hs.1, hs.2]
  have hqn (θ : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ‖q (θ, s)‖ = 1 - ρ * (1 - s) := norm_rad h θ (hpos hs).le
  have ht : Continuous fun θ => Q θ 1 := h.cont.comp (by fun_prop : Continuous fun θ : ℝ => (θ, (1 : ℝ)))
  have hqc : Continuous q := by
    refine Continuous.mul (by fun_prop) (ht.comp continuous_fst)
  let A : Set ℂ := {z | 1 - ρ ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
  have hqA : q '' R = A := by
    ext z
    constructor
    · rintro ⟨⟨θ, s⟩, ⟨-, hs⟩, rfl⟩
      have hs' : s ∈ Icc (0 : ℝ) 1 := hs
      change 1 - ρ ≤ ‖q (θ, s)‖ ∧ ‖q (θ, s)‖ ≤ 1
      rw [hqn θ hs']
      constructor <;> nlinarith [hs'.1, hs'.2]
    · rintro ⟨h1, h2⟩
      have hz : z ≠ 0 := fun h0 => by rw [h0, norm_zero] at h1; linarith
      refine ⟨(Int.fract (ang h z), (‖z‖ - (1 - ρ)) / ρ), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_, ?_⟩, ?_⟩
      · exact div_nonneg (by linarith) hρ.le
      · rw [div_le_one hρ]; linarith
      · change ((1 - ρ * (1 - (‖z‖ - (1 - ρ)) / ρ) : ℝ) : ℂ) * Q (Int.fract (ang h z)) 1 = z
        rw [h.fract, ang_spec h hz]
        have : 1 - ρ * (1 - (‖z‖ - (1 - ρ)) / ρ) = ‖z‖ := by field_simp; ring
        rw [this, mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.2 hz)]
  let g : ℂ → ℂ := fun z => Q (ang h z) ((‖z‖ - (1 - ρ)) / ρ)
  have hgq (θ : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : g (q (θ, s)) = Q θ s := by
    have e : (‖q (θ, s)‖ - (1 - ρ)) / ρ = s := by rw [hqn θ hs]; field_simp; ring
    change Q (ang h (q (θ, s))) ((‖q (θ, s)‖ - (1 - ρ)) / ρ) = _
    rw [e]
    exact ang_val h θ s (hpos hs)
  have hgc : ContinuousOn g A := continuousOn_of_param hR hqc.continuousOn hqA
    (h.cont.continuousOn.congr fun p hp => hgq p.1 hp.2)
  have hgi : InjOn g A := by
    intro z hz w hw e
    obtain ⟨⟨θ, s⟩, ⟨-, hs⟩, rfl⟩ := hqA.symm ▸ hz
    obtain ⟨⟨θ', s'⟩, ⟨-, hs'⟩, rfl⟩ := hqA.symm ▸ hw
    have hs1 : s ∈ Icc (0 : ℝ) 1 := hs
    have hs2 : s' ∈ Icc (0 : ℝ) 1 := hs'
    rw [hgq θ hs1, hgq θ' hs2] at e
    have key : s = s' ∧ ∃ n : ℤ, θ - θ' = n := by
      rcases hs1.1.eq_or_lt with h0 | h0
      · rcases hs2.1.eq_or_lt with h0' | h0'
        · refine ⟨h0.symm.trans h0', he _ _ ?_⟩
          rwa [← h0, ← h0'] at e
        · obtain ⟨e1, n, hn⟩ := h.inj _ _ s' ⟨h0', hs2.2⟩ s hs1 e.symm
          exact ⟨e1.symm, -n, by push_cast; linarith⟩
      · exact h.inj _ _ s ⟨h0, hs1.2⟩ s' hs2 e
    obtain ⟨rfl, n, hn⟩ := key
    change ((1 - ρ * (1 - s) : ℝ) : ℂ) * Q θ 1 = ((1 - ρ * (1 - s) : ℝ) : ℂ) * Q θ' 1
    rw [show θ = θ' + n by linarith, h.per_int]
  -- the inner side, as a parametrized Jordan curve
  let b : ℂ → ℂ := fun u => g (((1 - ρ : ℝ) : ℂ) * u)
  have hbA {u : ℂ} (hu : u ∈ sphere (0 : ℂ) 1) : ((1 - ρ : ℝ) : ℂ) * u ∈ A := by
    have : ‖((1 - ρ : ℝ) : ℂ) * u‖ = 1 - ρ := by
      rw [norm_mul, mem_sphere_zero_iff_norm.1 hu, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, mul_one]
    exact ⟨this.ge, by rw [this]; linarith⟩
  have hbc : ContinuousOn b (sphere 0 1) := hgc.comp (by fun_prop) fun u hu => hbA hu
  have hr0 : ((1 - ρ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hbi : InjOn b (sphere 0 1) := fun u hu v hv e => mul_left_cancel₀ hr0 (hgi (hbA hu) (hbA hv) e)
  have hbQ {u : ℂ} (hu : u ∈ sphere (0 : ℂ) 1) : ∃ θ, b u = Q θ 0 := by
    obtain ⟨θ, rfl⟩ := h.onto u (mem_sphere_zero_iff_norm.1 hu)
    refine ⟨θ, ?_⟩
    have := hgq θ (s := 0) (by simp)
    simpa [q, b] using this
  have hJ : IsJordanCurve (b '' sphere 0 1) := ⟨b, hbc, hbi, rfl⟩
  have hJb : b '' sphere 0 1 ⊆ closedBall 0 1 := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨θ, e⟩ := hbQ hu
    rw [e, mem_closedBall_zero_iff]; exact h.le_one θ (by simp)
  obtain ⟨E, hE1, hE2⟩ := IGBlueprint.Lib.N30_1Arc.exists_homeo_param hbc hbi
  have hout : (fun p : ℝ × ℝ => Q p.1 p.2) '' (univ ×ˢ Ioc 0 1) ⊆ jordanOut (b '' sphere 0 1) := by
    refine outside_of_unit hJ hJb ((isPreconnected_univ.prod isPreconnected_Ioc).image _ h.cont.continuousOn) ?_
      ⟨(0, 1), by simp, rfl⟩ (h.top 0)
    rw [disjoint_left]
    rintro _ ⟨⟨θ, s⟩, ⟨-, hs⟩, rfl⟩ ⟨u, hu, e⟩
    obtain ⟨θ', e'⟩ := hbQ hu
    have hs' : s ∈ Ioc (0 : ℝ) 1 := hs
    exact hs'.1.ne' (h.inj θ θ' s hs' 0 (by simp) (e.symm.trans e')).1
  have hEcl {z : ℂ} (hz : ‖z‖ ≤ 1) : E z ∉ jordanOut (b '' sphere 0 1) := by
    intro ho
    rcases hz.eq_or_lt with h1 | h1
    · exact ho.1 ⟨z, mem_sphere_zero_iff_norm.2 h1, (hE1 z (mem_sphere_zero_iff_norm.2 h1)).symm⟩
    · have : E z ∈ jordanIn (b '' sphere 0 1) := hE2 ▸ mem_image_of_mem E (mem_ball_zero_iff.2 h1)
      exact disjoint_left.1 (disjoint_jordanIn_jordanOut _) this ho
  -- the inverse of the squeeze
  let V : ℂ → ℂ := fun z => if ‖z‖ ≤ 1 - ρ then E (z / ((1 - ρ : ℝ) : ℂ)) else g z
  have hVA {z : ℂ} (hz : z ∈ A) : V z = g z := by
    by_cases h1 : ‖z‖ ≤ 1 - ρ
    · have h2 : ‖z‖ = 1 - ρ := le_antisymm h1 hz.1
      have h3 : z / ((1 - ρ : ℝ) : ℂ) ∈ sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_div, h2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
          div_self hr.ne']
      simp only [V, ite_eq_left h1]
      rw [hE1 _ h3]
      simp only [b]
      rw [mul_div_cancel₀ _ hr0]
    · simp only [V, ite_eq_right h1]
  have hdiv {z : ℂ} (h1 : ‖z‖ ≤ 1 - ρ) : ‖z / ((1 - ρ : ℝ) : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_le_one hr]; exact h1
  have hcov : closedBall (0 : ℂ) 1 = closedBall 0 (1 - ρ) ∪ A := by
    ext z
    simp only [mem_closedBall_zero_iff, mem_union, A, mem_ofPred_eq]
    constructor
    · intro h1
      rcases le_total ‖z‖ (1 - ρ) with h2 | h2
      · exact Or.inl h2
      · exact Or.inr ⟨h2, h1⟩
    · rintro (h1 | h1)
      · linarith
      · exact h1.2
  have hVc : ContinuousOn V (closedBall 0 1) := by
    rw [hcov]
    refine ContinuousOn.union_of_isClosed ?_ (hgc.congr fun z hz => hVA hz) isClosed_closedBall ?_
    · refine (E.continuous.comp (continuous_id.div_const ((1 - ρ : ℝ) : ℂ))).continuousOn.congr fun z hz => ?_
      simp only [V, ite_eq_left (mem_closedBall_zero_iff.1 hz)]; rfl
    · exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have hmix {z w : ℂ} (hz : ‖z‖ ≤ 1 - ρ) (hw : w ∈ A) (hw' : ¬ ‖w‖ ≤ 1 - ρ) : V z ≠ V w := by
    intro e
    rw [hVA hw] at e
    simp only [V, ite_eq_left hz] at e
    obtain ⟨⟨θ, s⟩, ⟨-, hs⟩, rfl⟩ := hqA.symm ▸ hw
    have hs' : s ∈ Icc (0 : ℝ) 1 := hs
    rw [hqn θ hs'] at hw'
    have hs0 : 0 < s := by
      by_contra hn; exact hw' (by nlinarith [hs'.1])
    rw [hgq θ hs'] at e
    exact hEcl (hdiv hz) (e ▸ hout ⟨(θ, s), ⟨mem_univ _, hs0, hs'.2⟩, rfl⟩)
  have hVi : InjOn V (closedBall 0 1) := by
    intro z hz w hw e
    rw [mem_closedBall_zero_iff] at hz hw
    by_cases h1 : ‖z‖ ≤ 1 - ρ <;> by_cases h2 : ‖w‖ ≤ 1 - ρ
    · simp only [V, ite_eq_left h1, ite_eq_left h2] at e
      exact (div_left_inj' hr0).1 (E.injective e)
    · exact (hmix h1 ⟨(not_le.1 h2).le, hw⟩ h2 e).elim
    · exact (hmix h2 ⟨(not_le.1 h1).le, hz⟩ h1 e.symm).elim
    · have a1 : z ∈ A := ⟨(not_le.1 h1).le, hz⟩
      have a2 : w ∈ A := ⟨(not_le.1 h2).le, hw⟩
      rw [hVA a1, hVA a2] at e
      exact hgi a1 a2 e
  have hVq (θ : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : V (q (θ, s)) = Q θ s := by
    rw [hVA ?_, hgq θ hs]
    change 1 - ρ ≤ ‖q (θ, s)‖ ∧ ‖q (θ, s)‖ ≤ 1
    rw [hqn θ hs]; constructor <;> nlinarith [hs.1, hs.2]
  have hVu {u : ℂ} (hu : u ∈ sphere (0 : ℂ) 1) : V u = u := by
    obtain ⟨θ, rfl⟩ := h.onto u (mem_sphere_zero_iff_norm.1 hu)
    have := hVq θ (s := 1) (by simp)
    simpa [q] using this
  have hVo : IsOpen (V '' ball 0 1) := IGBlueprint.Lib.N14_1FinTrcInn.open_image isOpen_ball
    (hVc.mono ball_subset_closedBall) (hVi.mono ball_subset_closedBall)
  have hS : V '' sphere 0 1 = sphere 0 1 := (image_congr fun u hu => hVu hu).trans (image_id' _)
  have hB : V '' ball 0 1 = ball 0 1 := by
    rw [IGBlueprint.Lib.N30_1DiskEmbedding.image_disk_eq_jordanIn hVc hVi hVo, hS]
    exact IGBlueprint.Lib.N30_1Disk.jordanIn_sphere
  obtain ⟨W, hW⟩ := IGBlueprint.Lib.N30_1DiskEmbedding.exists_homeo_extending_disk hVc hVi hVo
  have hWS : W '' sphere 0 1 = sphere 0 1 := (image_congr (hW.mono sphere_subset_closedBall)).trans hS
  have hWC : W '' closedBall 0 1 = closedBall 0 1 := by
    rw [image_congr hW, ← ball_union_sphere, image_union, hB, hS]
  have hinv {S : Set ℂ} (hS : W '' S = S) : W.symm '' S = S := by
    conv_lhs => rw [← hS]
    exact W.symm_image_image S
  refine ⟨W.symm, hinv hWC, hinv hWS, fun θ s hs => ?_⟩
  rw [Homeomorph.symm_apply_eq]
  have : q (θ, s) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, hqn θ hs]; nlinarith [hs.1, hs.2]
  exact (hVq θ hs).symm.trans (hW this).symm

#print axioms squeeze
end CriticalFK.P482
