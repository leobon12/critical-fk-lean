import CriticalFK.P144Lamination
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.Convex

/-! A homeomorphism from the closed upper half disk to the closed disk which carries a
prescribed boundary parametrization to the round one: the cone over the boundary loop. -/

noncomputable section
open Set Filter Topology
namespace CriticalFK.P144

/-- A continuous map descends through a map of a compact set. -/
theorem compact_descend {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace Z] [Nonempty X] {K : Set X} (hK : IsCompact K) {P : X → Y} {G : X → Z}
    (hP : ContinuousOn P K) (hG : ContinuousOn G K)
    (h : ∀ a ∈ K, ∀ b ∈ K, P a = P b → G a = G b) :
    ∃ f : Y → Z, ContinuousOn f (P '' K) ∧ ∀ a ∈ K, f (P a) = G a := by
  classical
  let s : Y → X := fun y => if hy : ∃ a ∈ K, P a = y then hy.choose else Classical.arbitrary X
  have hs : ∀ a ∈ K, s (P a) ∈ K ∧ P (s (P a)) = P a := by
    intro a ha
    have hy : ∃ a' ∈ K, P a' = P a := ⟨a, ha, rfl⟩
    simp only [s, dite_eq_left hy]
    exact hy.choose_spec
  have hf : ∀ a ∈ K, G (s (P a)) = G a := fun a ha => h _ (hs a ha).1 _ ha (hs a ha).2
  refine ⟨fun y => G (s y), ?_, hf⟩
  rw [continuousOn_iff_isClosed]
  intro t ht
  obtain ⟨u, hu, hut⟩ := continuousOn_iff_isClosed.mp hG t ht
  refine ⟨P '' (K ∩ u), ((hK.inter_right hu).image_of_continuousOn
    (hP.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, a, ha, rfl⟩
    refine ⟨⟨a, ⟨ha, ?_⟩, rfl⟩, a, ha, rfl⟩
    have : a ∈ G ⁻¹' t ∩ K := ⟨by rwa [mem_preimage, ← hf a ha], ha⟩
    exact (hut ▸ this).1
  · rintro ⟨⟨a, ⟨ha, hau⟩, rfl⟩, _⟩
    refine ⟨?_, a, ha, rfl⟩
    have : a ∈ u ∩ K := ⟨hau, ha⟩
    have h1 : a ∈ G ⁻¹' t := (hut ▸ this : a ∈ G ⁻¹' t ∩ K).1
    show G (s (P a)) ∈ t
    rw [hf a ha]
    exact h1

open Lam

theorem pt_eq {L : ℝ} (hL : 0 < L) {u w : ℝ} (hu : u ∈ Icc 0 L) (hw : w ∈ Icc 0 L)
    (h : pt L u = pt L w) : u = w ∨ (u = 0 ∧ w = L) ∨ (u = L ∧ w = 0) := by
  rw [pt, pt, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have h1 : 2 * Real.pi * u / L = 2 * Real.pi * w / L + n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa using this
  have hpi := Real.pi_pos
  have h2 : u = w + n * L := by
    field_simp at h1
    nlinarith
  have h3 : (n : ℝ) ≤ 1 := by nlinarith [hu.2, hw.1]
  have h4 : (-1 : ℝ) ≤ n := by nlinarith [hu.1, hw.2]
  have h3' : n ≤ 1 := by exact_mod_cast h3
  have h4' : -1 ≤ n := by exact_mod_cast h4
  obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by omega
  · right; left
    push_cast at h2
    constructor <;> linarith [hu.1, hw.2]
  · left; simpa using h2
  · right; right
    push_cast at h2
    constructor <;> linarith [hu.2, hw.1]

theorem pt_zero {L : ℝ} : pt L 0 = 1 := by simp [pt]

theorem pt_last {L : ℝ} (hL : 0 < L) : pt L L = 1 := by
  rw [pt, show 2 * Real.pi * L / L = 2 * Real.pi by field_simp]
  push_cast
  exact Complex.exp_two_pi_mul_I

theorem pt_surj {L : ℝ} (hL : 0 < L) {w : ℂ} (hn : ‖w‖ = 1) : ∃ u ∈ Icc 0 L, pt L u = w := by
  obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos w.arg 0
  rw [zsmul_eq_mul, zero_add] at hk
  have hpi := Real.pi_pos
  refine ⟨(w.arg - k * (2 * Real.pi)) * L / (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
  · have := hk.1; positivity
  · rw [div_le_iff₀ (by positivity)]; nlinarith [hk.2]
  · have he : 2 * Real.pi * ((w.arg - k * (2 * Real.pi)) * L / (2 * Real.pi)) / L =
        w.arg - k * (2 * Real.pi) := by field_simp
    rw [pt, he]
    have h1 := Complex.norm_mul_exp_arg_mul_I w
    rw [hn, Complex.ofReal_one, one_mul] at h1
    refine Eq.trans ?_ h1
    push_cast
    rw [sub_mul, Complex.exp_sub]
    have : (k * (2 * Real.pi) * Complex.I : ℂ) = k * (2 * Real.pi * Complex.I) := by ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I, div_one]

/-- The closed upper half disk. -/
def HD : Set ℂ := {z | ‖z‖ ≤ 1 ∧ 0 ≤ z.im}

theorem HD_compact : IsCompact HD := by
  apply (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
  · exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_im)
  · intro z hz; simpa using hz.1

theorem HD_convex : Convex ℝ HD := by
  have h1 : HD = Metric.closedBall 0 1 ∩ {z | 0 ≤ z.im} := by ext z; simp [HD]
  rw [h1]
  exact (convex_closedBall _ _).inter (convex_halfSpace_im_ge 0)

/-- Boundary loop: the outer half circle for labels up to 1, then the diameter. -/
def loop (L u : ℝ) : ℂ :=
  if u ≤ 1 then Complex.exp ((Real.pi * u : ℝ) * Complex.I)
  else ((2 * (u - 1) / (L - 1) - 1 : ℝ) : ℂ)

theorem loop_continuous (L : ℝ) : Continuous (loop L) := by
  unfold loop
  apply Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
  intro u hu
  subst hu
  simp

theorem loop_arc {L u : ℝ} (h : u ≤ 1) : loop L u = Complex.exp ((Real.pi * u : ℝ) * Complex.I) :=
  ite_eq_left h

theorem loop_diam {L u : ℝ} (h : 1 ≤ u) :
    loop L u = ((2 * (u - 1) / (L - 1) - 1 : ℝ) : ℂ) := by
  rcases h.eq_or_lt with h | h
  · subst h; rw [loop_arc le_rfl]; simp
  · exact ite_eq_right (not_le.mpr h)

/-- Boundary points of the half disk. -/
def HB : Set ℂ := {z | z ∈ HD ∧ (‖z‖ = 1 ∨ z.im = 0)}

theorem loop_mem {L u : ℝ} (hL : 1 < L) (hu : u ∈ Icc 0 L) : loop L u ∈ HB := by
  have hpi := Real.pi_pos
  rcases le_total u 1 with h | h
  · rw [loop_arc h]
    refine ⟨⟨(Complex.norm_exp_ofReal_mul_I _).le, ?_⟩, .inl (Complex.norm_exp_ofReal_mul_I _)⟩
    rw [Complex.exp_ofReal_mul_I_im]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hpi.le hu.1) (by nlinarith)
  · rw [loop_diam h]
    have h1 : 0 < L - 1 := by linarith
    have h2 : 0 ≤ 2 * (u - 1) / (L - 1) := div_nonneg (by linarith) h1.le
    have h3 : 2 * (u - 1) / (L - 1) ≤ 2 := by rw [div_le_iff₀ h1]; linarith [hu.2]
    refine ⟨⟨?_, (Complex.ofReal_im _).ge⟩, .inr (Complex.ofReal_im _)⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith

theorem loop_surj {L : ℝ} (hL : 1 < L) {z : ℂ} (hz : z ∈ HB) : ∃ u ∈ Icc 0 L, loop L u = z := by
  have hpi := Real.pi_pos
  have h1 : 0 < L - 1 := by linarith
  rcases hz.2 with h | h
  · have ha : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr hz.1.2
    have h2 : z.arg / Real.pi ≤ 1 := by rw [div_le_one hpi]; exact Complex.arg_le_pi z
    refine ⟨z.arg / Real.pi, ⟨by positivity, by linarith⟩, ?_⟩
    rw [loop_arc h2, mul_div_cancel₀ _ hpi.ne']
    simpa [h] using Complex.norm_mul_exp_arg_mul_I z
  · have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using h)
    have hn := hz.1.1
    rw [hz', Complex.norm_real, Real.norm_eq_abs, abs_le] at hn
    refine ⟨1 + (z.re + 1) * (L - 1) / 2, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [loop_diam (by nlinarith), hz']
    congr 1
    simp only [Complex.ofReal_re]
    field_simp
    ring

theorem loop_inj {L : ℝ} (hL : 1 < L) {u w : ℝ} (hu : u ∈ Icc 0 L) (hw : w ∈ Icc 0 L)
    (h : loop L u = loop L w) : pt L u = pt L w := by
  have hpi := Real.pi_pos
  have h1 : 0 < L - 1 := by linarith
  have hL0 : 0 < L := by linarith
  have key : ∀ u w, u ∈ Icc 0 L → w ∈ Icc 0 L → loop L u = loop L w → u ≤ 1 → 1 < w →
      pt L u = pt L w := by
    intro u w hu hw h hu1 hw1
    rw [loop_arc hu1, loop_diam hw1.le] at h
    have him := congrArg Complex.im h
    have hre := congrArg Complex.re h
    rw [Complex.exp_ofReal_mul_I_im, Complex.ofReal_im] at him
    rw [Complex.exp_ofReal_mul_I_re, Complex.ofReal_re] at hre
    have h0 : u = 0 ∨ u = 1 := by
      by_contra hn
      have hn := not_or.mp hn
      have : 0 < Real.sin (Real.pi * u) := Real.sin_pos_of_pos_of_lt_pi
        (mul_pos hpi (lt_of_le_of_ne hu.1 (Ne.symm hn.1)))
        (by nlinarith [lt_of_le_of_ne hu1 hn.2])
      linarith
    rcases h0 with rfl | rfl
    · have : 2 * (w - 1) / (L - 1) = 2 := by simp at hre; linarith
      rw [div_eq_iff h1.ne'] at this
      have : w = L := by linarith
      rw [this, pt_zero, pt_last hL0]
    · have : 2 * (w - 1) / (L - 1) = 0 := by simp at hre; linarith
      rw [div_eq_iff h1.ne'] at this
      linarith
  rcases le_or_gt u 1 with hu1 | hu1 <;> rcases le_or_gt w 1 with hw1 | hw1
  · rw [loop_arc hu1, loop_arc hw1] at h
    have hre := congrArg Complex.re h
    rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re] at hre
    have := Real.injOn_cos ⟨mul_nonneg hpi.le hu.1, by nlinarith⟩
      ⟨mul_nonneg hpi.le hw.1, by nlinarith⟩ hre
    rw [mul_left_cancel₀ hpi.ne' this]
  · exact key u w hu hw h hu1 hw1
  · exact (key w u hw hu h.symm hw1 hu1).symm
  · rw [loop_diam hu1.le, loop_diam hw1.le] at h
    have h2 := Complex.ofReal_injective h
    have h3 : 2 * (u - 1) / (L - 1) = 2 * (w - 1) / (L - 1) := by linarith
    rw [div_left_inj' h1.ne'] at h3
    rw [show u = w by linarith]

theorem loop_eq_of_pt {L : ℝ} (hL : 1 < L) {u w : ℝ} (hu : u ∈ Icc 0 L) (hw : w ∈ Icc 0 L)
    (h : pt L u = pt L w) : loop L u = loop L w := by
  have h0 : loop L 0 = 1 := by rw [loop_arc zero_le_one]; simp
  have h1 : loop L L = 1 := by
    have : L - 1 ≠ 0 := by linarith
    rw [loop_diam hL.le, mul_div_assoc, div_self this]; norm_num
  rcases pt_eq (by linarith) hu hw h with h | ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [h]
  · rw [h, h', h0, h1]
  · rw [h, h', h0, h1]

/-- Centre of the cone. -/
def ctr : ℂ := (1 / 2 : ℝ) * Complex.I

theorem open_segment_inner {z : ℂ} (hz : z ∈ HD) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    ‖ctr + t * (z - ctr)‖ < 1 ∧ 0 < (ctr + t * (z - ctr)).im := by
  constructor
  · have he : ctr + t * (z - ctr) = ((1 - t : ℝ) : ℂ) * ctr + (t : ℂ) * z := by push_cast; ring
    rw [he]
    have hc : ‖ctr‖ = 1 / 2 := by simp [ctr]
    calc _ ≤ ‖((1 - t : ℝ) : ℂ) * ctr‖ + ‖(t : ℂ) * z‖ := norm_add_le _ _
      _ = (1 - t) * (1 / 2) + t * ‖z‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, hc, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg h0, abs_of_nonneg (by linarith)]
      _ < 1 := by nlinarith [hz.1]
  · have : (ctr + t * (z - ctr)).im = (1 - t) * (1 / 2) + t * z.im := by
      simp [ctr]; ring
    rw [this]
    nlinarith [hz.2]

theorem cone_surj {w : ℂ} (hw : w ∈ HD) : ∃ t ∈ Icc (0 : ℝ) 1, ∃ z ∈ HB, ctr + t * (z - ctr) = w := by
  by_cases hc : w = ctr
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨⟨by simp, by simp⟩, .inl (by simp)⟩, by simp [hc]⟩
  have hwc : 0 < ‖w - ctr‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hc)
  let S : Set ℝ := {t | 1 ≤ t ∧ ctr + t * (w - ctr) ∈ HD}
  have hcn : ‖ctr‖ = 1 / 2 := by simp [ctr]
  have hS : IsCompact S := by
    apply (isCompact_Icc (a := (1 : ℝ)) (b := 2 / ‖w - ctr‖)).of_isClosed_subset
    · exact isClosed_Ici.inter (HD_compact.isClosed.preimage (by fun_prop))
    · intro t ht
      refine ⟨ht.1, ?_⟩
      rw [le_div_iff₀ hwc]
      have h1 : ‖(t : ℂ) * (w - ctr)‖ ≤ ‖ctr + t * (w - ctr)‖ + ‖ctr‖ := by
        simpa using norm_sub_le (ctr + t * (w - ctr)) ctr
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.1])] at h1
      linarith [ht.2.1]
  obtain ⟨t, ht, htm⟩ := hS.exists_isGreatest ⟨1, le_rfl, by simpa using hw⟩
  have ht0 : 0 < t := by linarith [ht.1]
  refine ⟨t⁻¹, ⟨by positivity, inv_le_one_of_one_le₀ ht.1⟩, ctr + t * (w - ctr), ⟨ht.2, ?_⟩, ?_⟩
  · by_contra hn
    have hn := not_or.mp hn
    have hopen : IsOpen {s : ℝ | ‖ctr + s * (w - ctr)‖ < 1 ∧ 0 < (ctr + s * (w - ctr)).im} := by
      have hc : Continuous fun s : ℝ => ctr + s * (w - ctr) := by fun_prop
      exact (isOpen_lt hc.norm continuous_const).inter
        (isOpen_lt continuous_const (Complex.continuous_im.comp hc))
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen t
      ⟨lt_of_le_of_ne ht.2.1 hn.1, lt_of_le_of_ne ht.2.2 (Ne.symm hn.2)⟩
    have h1 : t + ε / 2 ∈ Metric.ball t ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      rw [show t + ε / 2 - t = ε / 2 by ring, abs_of_pos (by linarith)]; linarith
    have h2 := hball h1
    have := htm ⟨by linarith [ht.1], h2.1.le, h2.2.le⟩
    linarith
  · have : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    push_cast
    field_simp
    ring

theorem cone_le {t s : ℝ} (ht : 0 ≤ t) (hts : t < s) {z w : ℂ} (hz : z ∈ HD) (hw : w ∈ HB)
    (h : ctr + t * (z - ctr) = ctr + s * (w - ctr)) : False := by
  have hs : 0 < s := ht.trans_lt hts
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h1 : w = ctr + (t / s : ℝ) * (z - ctr) := by
    push_cast
    field_simp
    linear_combination -h
  have h2 := open_segment_inner hz (t := t / s) (by positivity) (by rwa [div_lt_one hs])
  rw [← h1] at h2
  rcases hw.2 with h | h <;> linarith [h2.1, h2.2]

/-- The half-disk chart. -/
theorem exists_halfDisk {L : ℝ} (hL : 1 < L) : ∃ N : ℂ → ℂ, ContinuousOn N HD ∧
    BijOn N HD (Metric.closedBall 0 1) ∧ (∀ u ∈ Icc 0 L, N (loop L u) = pt L u) ∧
    ∀ z ∈ HD, ‖N z‖ = 1 → z ∈ HB := by
  have hL0 : 0 < L := by linarith
  let K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 L
  let G : ℝ × ℝ → ℂ := fun a => ctr + a.1 * (loop L a.2 - ctr)
  let P : ℝ × ℝ → ℂ := fun a => a.1 * pt L a.2
  have hG : Continuous G := by
    have := loop_continuous L
    fun_prop
  have hP : Continuous P := by
    have := continuous_pt (L := L)
    fun_prop
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hnP : ∀ a ∈ K, ‖P a‖ = a.1 := by
    intro a ha
    simp only [P, norm_mul, norm_pt, Complex.norm_real, Real.norm_eq_abs, mul_one]
    exact abs_of_nonneg ha.1.1
  have hinj : ∀ a ∈ K, ∀ b ∈ K, G a = G b → P a = P b := by
    intro a ha b hb h
    have ha2 := loop_mem hL ha.2
    have hb2 := loop_mem hL hb.2
    rcases lt_trichotomy a.1 b.1 with h1 | h1 | h1
    · exact (cone_le ha.1.1 h1 ha2.1 hb2 h).elim
    · rcases ha.1.1.eq_or_lt with h0 | h0
      · simp [P, ← h1, ← h0]
      · have hac : (a.1 : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
        have h2 : loop L a.2 = loop L b.2 := by
          simp only [G, ← h1] at h
          have := mul_left_cancel₀ hac (add_left_cancel h)
          exact sub_left_injective this
        simp only [P, ← h1, loop_inj hL ha.2 hb.2 h2]
    · exact (cone_le hb.1.1 h1 hb2.1 ha2 h.symm).elim
  obtain ⟨N, hNc, hN⟩ := compact_descend hK hG.continuousOn hP.continuousOn hinj
  have hGK : G '' K = HD := by
    ext w
    constructor
    · rintro ⟨a, ha, rfl⟩
      have h1 := loop_mem hL ha.2
      rcases ha.1.2.eq_or_lt with h | h
      · simpa [G, h] using h1.1
      · have := open_segment_inner h1.1 ha.1.1 h
        exact ⟨this.1.le, this.2.le⟩
    · intro hw
      obtain ⟨t, ht, z, hz, h⟩ := cone_surj hw
      obtain ⟨u, hu, rfl⟩ := loop_surj hL hz
      exact ⟨(t, u), ⟨ht, hu⟩, h⟩
  rw [hGK] at hNc
  refine ⟨N, hNc, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro w hw
    rw [← hGK] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    rw [hN a ha, mem_closedBall_zero_iff, hnP a ha]
    exact ha.1.2
  · intro w hw w' hw' h
    rw [← hGK] at hw hw'
    obtain ⟨a, ha, rfl⟩ := hw
    obtain ⟨b, hb, rfl⟩ := hw'
    rw [hN a ha, hN b hb] at h
    have h1 : a.1 = b.1 := by rw [← hnP a ha, ← hnP b hb, h]
    rcases ha.1.1.eq_or_lt with h0 | h0
    · simp [G, ← h1, ← h0]
    · have hac : (a.1 : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
      simp only [P, ← h1] at h
      simp only [G, ← h1, loop_eq_of_pt hL ha.2 hb.2 (mul_left_cancel₀ hac h)]
  · intro z hz
    have hn : ‖z‖ ≤ 1 := by simpa using hz
    by_cases h0 : z = 0
    · refine ⟨G (0, 0), hGK ▸ mem_image_of_mem G ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, hL0.le⟩⟩, ?_⟩
      rw [hN _ ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, hL0.le⟩⟩]
      simp [P, h0]
    · have hz0 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr h0).ne'
      obtain ⟨u, hu, hu'⟩ := pt_surj hL0 (w := z / ‖z‖) (by
        rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_pos_iff.mpr h0).ne'])
      have hm : (‖z‖, u) ∈ K := ⟨⟨norm_nonneg _, hn⟩, hu⟩
      refine ⟨G (‖z‖, u), hGK ▸ mem_image_of_mem G hm, ?_⟩
      rw [hN _ hm]
      simp only [P, hu']
      field_simp
  · intro u hu
    have hm : ((1 : ℝ), u) ∈ K := ⟨⟨zero_le_one, le_rfl⟩, hu⟩
    have := hN _ hm
    simpa [G, P] using this
  · intro z hz h
    rw [← hGK] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    rw [hN a ha, hnP a ha] at h
    simpa [G, h] using loop_mem hL ha.2

end CriticalFK.P144
