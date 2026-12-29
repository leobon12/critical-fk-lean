import CriticalFK.P227NearTarget
import CriticalFK.P227AnchorPrefix
import CriticalFK.P104Arc

/-! The targets whose paths use one interior arc form one open interval of the circle
cut at the source (p. 107): two such targets are joined off every path which does not
use the arc, so the other target cannot lie between them. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint IGBlueprint.Lib
open scoped Classical ComplexConjugate
namespace CriticalFK.P227
open S11

/-- The side formula in angles. -/
theorem arcSide_exp (x : ℂ) (hx : ‖x‖ = 1) (α β θ : ℝ) :
    arcSide (S04.circleFrom x α) (S04.circleFrom x β) (S04.circleFrom x θ) =
      4 * Real.sin (Real.pi * (θ - α)) * Real.sin (Real.pi * (β - α)) *
        Real.sin (Real.pi * (θ - β)) := by
  have hxx : x * conj x = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hx]; norm_num
  unfold arcSide S04.circleFrom
  have h1 : (x * Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I) -
      x * Complex.exp ((2 * Real.pi * α : ℝ) * Complex.I)) *
      conj (x * Complex.exp ((2 * Real.pi * β : ℝ) * Complex.I) -
        x * Complex.exp ((2 * Real.pi * α : ℝ) * Complex.I)) =
      (Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I) -
        Complex.exp ((2 * Real.pi * α : ℝ) * Complex.I)) *
      conj (Complex.exp ((2 * Real.pi * β : ℝ) * Complex.I) -
        Complex.exp ((2 * Real.pi * α : ℝ) * Complex.I)) := by
    simp only [map_sub, map_mul]
    linear_combination ((Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I) -
        Complex.exp ((2 * Real.pi * α : ℝ) * Complex.I)) *
      (conj (Complex.exp ((2 * Real.pi * β : ℝ) * Complex.I)) -
        conj (Complex.exp ((2 * Real.pi * α : ℝ) * Complex.I)))) * hxx
  rw [h1]
  set a := Real.pi * (θ - α) with ha
  set b := Real.pi * (β - α) with hb
  have e1 : 2 * Real.pi * θ = 2 * Real.pi * α + 2 * a := by rw [ha]; ring
  have e2 : 2 * Real.pi * β = 2 * Real.pi * α + 2 * b := by rw [hb]; ring
  have e3 : Real.pi * (θ - β) = a - b := by rw [ha, hb]; ring
  rw [e1, e2, e3]
  set c := 2 * Real.pi * α
  simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [Real.cos_add, Real.cos_add, Real.sin_add, Real.sin_add, Real.cos_two_mul, Real.sin_two_mul,
    Real.cos_two_mul b, Real.sin_two_mul b, Real.sin_sub]
  have h2 := Real.sin_sq_add_cos_sq a
  have h3 := Real.sin_sq_add_cos_sq b
  have h4 := Real.sin_sq_add_cos_sq c
  have ca : Real.cos a ^ 2 = 1 - Real.sin a ^ 2 := by linarith
  have cb : Real.cos b ^ 2 = 1 - Real.sin b ^ 2 := by linarith
  have cc : Real.cos c ^ 2 = 1 - Real.sin c ^ 2 := by linarith
  rw [ca, cb]
  linear_combination (4 * Real.sin a * Real.sin b * (Real.sin a * Real.cos b - Real.cos a * Real.sin b)) * h4

theorem turn_ne_zero {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : x ≠ y) : 0 < S04.turn x y :=
  (P104.turn_pos hx hy h.symm).1

/-- Interlaced pairs, in turns. -/
theorem side_neg {x y₁ y₂ u : ℂ} (hx : ‖x‖ = 1) (h1 : ‖y₁‖ = 1) (h2 : ‖y₂‖ = 1) (hu : ‖u‖ = 1)
    (hy : x ≠ y₁) (h3 : S04.turn x y₁ < S04.turn x u) (h4 : S04.turn x u < S04.turn x y₂) :
    arcSide y₁ y₂ x * arcSide y₁ y₂ u < 0 := by
  have hα := turn_ne_zero hx h1 hy
  have hβ := (P91.turn_mem x y₂).2
  set α := S04.turn x y₁
  set β := S04.turn x y₂
  set θ := S04.turn x u
  have e1 : y₁ = S04.circleFrom x α := (P91.circleFrom_turn hx h1).symm
  have e2 : y₂ = S04.circleFrom x β := (P91.circleFrom_turn hx h2).symm
  have e3 : u = S04.circleFrom x θ := (P91.circleFrom_turn hx hu).symm
  have hs : ∀ t : ℝ, 0 < t → t < 1 → 0 < Real.sin (Real.pi * t) := fun t h0 h1' =>
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hx' := arcSide_exp x hx α β 0
  rw [P91.circleFrom_zero] at hx'
  rw [e1, e2, e3, hx', arcSide_exp x hx]
  have s1 := hs α hα (by linarith)
  have s2 := hs β (by linarith) hβ
  have s3 := hs (β - α) (by linarith) (by linarith)
  have s4 := hs (θ - α) (by linarith) (by linarith)
  have s5 := hs (β - θ) (by linarith) (by linarith)
  rw [show Real.pi * (0 - α) = -(Real.pi * α) by ring, show Real.pi * (0 - β) = -(Real.pi * β) by ring,
    show Real.pi * (θ - β) = -(Real.pi * (β - θ)) by ring, Real.sin_neg, Real.sin_neg, Real.sin_neg]
  have : 0 < 16 * (Real.sin (Real.pi * α) * Real.sin (Real.pi * (β - α)) * Real.sin (Real.pi * β) *
    (Real.sin (Real.pi * (θ - α)) * Real.sin (Real.pi * (β - α)) * Real.sin (Real.pi * (β - θ)))) := by
    positivity
  linarith

section fan
variable {F : SphereMap} {x : ℂ} {y : ℕ → ℂ} {p : ℕ → Curve}

/-- The time at which a path passes the end of an arc which it uses. -/
theorem visit_of_uses (hF : CallerMap F) (h : DiskFan x y p) {i : ℕ} {a : Curve}
    (hi : UsesAnchor ((p i).map F) a) :
    ∃ r ∈ unitInterval, a.finish = F ((p i).run r) := by
  obtain ⟨s, t, hs, hst, ht, hP⟩ := hi
  obtain ⟨r, hr, h1, -⟩ := pull_time hF h i ⟨hs.trans hst.le, ht⟩
  exact ⟨r, hr, (through_anchor hF h hs hst ht hP).1.trans h1⟩

/-- A path which visits a path behind the arc uses the arc. -/
theorem uses_of_visit (hF : CallerMap F) (h : DiskFan x y p) {i k : ℕ} {a : Curve}
    (hi : UsesAnchor ((p i).map F) a) {r : ℝ} (hr : r ∈ unitInterval)
    (hra : a.finish = F ((p i).run r)) {t v : ℝ} (hrt : r ≤ t) (ht : t ≤ 1)
    (hv : v ∈ unitInterval) (he : (p i).run t = (p k).run v) : UsesAnchor ((p k).map F) a := by
  have htI : t ∈ unitInterval := ⟨hr.1.trans hrt, ht⟩
  have h1 := P222.common_prefix_eq (h.facts.simple i) (h.facts.simple k) (h.facts.meets i k)
    htI hv he
  obtain ⟨q, hq, hqe⟩ : ∃ q ∈ unitInterval, (p k).run q = (p i).run r := by
    have h2 : (p i).run r ∈ ((p i).part 0 t).trace := by
      rw [N15_1.trace_part _ le_rfl htI.1 htI.2]; exact ⟨r, ⟨hr.1, hrt⟩, rfl⟩
    rw [h1, N15_1.trace_part _ le_rfl hv.1 hv.2] at h2
    obtain ⟨q, hq, hqe⟩ := h2
    exact ⟨q, ⟨hq.1, hq.2.trans hv.2⟩, hqe⟩
  obtain ⟨s, t', hs, hst, ht', hP⟩ := hi
  have hf := (through_anchor hF h hs hst ht' hP).1
  have htI' : t' ∈ unitInterval := ⟨hs.trans hst.le, ht'⟩
  obtain ⟨-, -, -, -, -, hrun, -⟩ :=
    N5_4.mapped_prefix_clock compact_cdisc (h.inside k) hF.cont hF.inj (h.nontrivial k)
  obtain ⟨u, hu⟩ : ∃ u : unitInterval, ((p k).map F).run u = F ((p k).run q) :=
    ⟨_, hrun ⟨q, hq⟩⟩
  have he' : ((p i).map F).run t' = ((p k).map F).run u := by rw [← hf, hra, hu, hqe]
  have hsh : Shared ((p i).map F) ((p k).map F) t' u :=
    ⟨map_simple hF h i, map_simple hF h k, htI', u.2, map_meets hF h i k htI' u.2 he'⟩
  have ht0 : 0 < t' := hs.trans_lt hst
  have hv0 : (0 : ℝ) < u := hsh.pos_of_pos ht0
  have hsi : s / t' ∈ unitInterval := ⟨div_nonneg hs ht0.le, (div_le_one ht0).2 hst.le⟩
  refine ⟨u * (s / t'), u, mul_nonneg hv0.le hsi.1,
    mul_lt_of_lt_one_right hv0 ((div_lt_one ht0).2 hst), u.2.2, ?_⟩
  have h2 := congrArg (fun c : Curve => c.part (s / t') 1) hsh.eq
  rw [P222.prefix_part _ htI' hsi ⟨zero_le_one, le_rfl⟩,
    P222.prefix_part _ u.2 hsi ⟨zero_le_one, le_rfl⟩, mul_one, mul_one,
    mul_div_cancel₀ s ht0.ne'] at h2
  rw [← h2, hP]

/-- **The targets of an arc are convex in turn from the source.** -/
theorem uses_convex (hF : CallerMap F) (h : DiskFan x y p) {i j k : ℕ} {a : Curve}
    (hi : UsesAnchor ((p i).map F) a) (hj : UsesAnchor ((p j).map F) a)
    (h1 : S04.turn x (y i) < S04.turn x (y k)) (h2 : S04.turn x (y k) < S04.turn x (y j)) :
    UsesAnchor ((p k).map F) a := by
  by_contra hk
  obtain ⟨r, hr, hra⟩ := visit_of_uses hF h hi
  obtain ⟨q, hq, hqa⟩ := visit_of_uses hF h hj
  have hrq : (p i).run r = (p j).run q := hF.inj (h.inside i (mem_image_of_mem _ hr))
    (h.inside j (mem_image_of_mem _ hq)) (hra.symm.trans hqa)
  let T : Set Sph := (p i).run '' Icc r 1 ∪ (p j).run '' Icc q 1
  have hT : IsPreconnected T := IsPreconnected.union _ (mem_image_of_mem _ ⟨le_rfl, hr.2⟩)
    (hrq ▸ mem_image_of_mem _ ⟨le_rfl, hq.2⟩)
    (isPreconnected_Icc.image _ (P222.continuous_run _).continuousOn)
    (isPreconnected_Icc.image _ (P222.continuous_run _).continuousOn)
  have hTc : IsClosed T := (isCompact_Icc.image (P222.continuous_run _)).isClosed.union
    (isCompact_Icc.image (P222.continuous_run _)).isClosed
  have hTd : T ⊆ closure disc := union_subset
    ((image_mono (Icc_subset_Icc_left hr.1)).trans (h.inside i))
    ((image_mono (Icc_subset_Icc_left hq.1)).trans (h.inside j))
  have hC : IsPreconnected (p k).trace :=
    isPreconnected_Icc.image _ (P222.continuous_run _).continuousOn
  have hCT : Disjoint (p k).trace T := by
    rw [disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ (⟨v, hv, he⟩ | ⟨v, hv, he⟩)
    · exact hk (uses_of_visit hF h hi hr hra hv.1 hv.2 hu he)
    · exact hk (uses_of_visit hF h hj hq hqa hv.1 hv.2 hu he)
  have hne : y i ≠ y j := fun he => by rw [he] at h1; exact lt_asymm h1 h2
  have h3 := not_interlaced hC hT hTc (h.inside k) hTd hCT h.source (h.target k) (h.target i)
    (h.target j) ⟨0, ⟨le_rfl, zero_le_one⟩, h.start k⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, h.finish k⟩
    (Or.inl ⟨1, ⟨hr.2, le_rfl⟩, h.finish i⟩) (Or.inr ⟨1, ⟨hq.2, le_rfl⟩, h.finish j⟩) hne
  exact lt_asymm h3 (side_neg h.source (h.target i) (h.target j) (h.target k) (h.ne i) h1 h2)

end fan

/-- A dense list has a point in every interval of turns. -/
theorem dense_between {e : CallerEndpoints} (h : DenseList e) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) : ∃ k, a < S04.turn e.1 (e.2 k) ∧ S04.turn e.1 (e.2 k) < b := by
  have hx : e.1 ∈ S04.boundaryCircle := h.1.1
  let K : Set ℂ := S04.circleFrom e.1 '' (Icc 0 a ∪ Icc b 1)
  have hK : IsClosed K :=
    ((isCompact_Icc.union isCompact_Icc).image (P91.continuous_circleFrom _)).isClosed
  let c := (a + b) / 2
  have hc : S04.circleFrom e.1 c ∈ Kᶜ ∩ S04.boundaryCircle := by
    refine ⟨?_, P91.circleFrom_mem hx _⟩
    rintro ⟨u, hu, he⟩
    have hcI : c ∈ Ico (0 : ℝ) 1 := ⟨by simp only [c]; linarith, by simp only [c]; linarith⟩
    rcases hu with hu | hu
    · have := P91.circleFrom_inj hx ⟨hu.1, by linarith [hu.2]⟩ hcI he
      simp only [c] at this; linarith [hu.2]
    · rcases hu.2.lt_or_eq with h1 | h1
      · have := P91.circleFrom_inj hx ⟨by linarith [hu.1], h1⟩ hcI he
        simp only [c] at this; linarith [hu.1]
      · rw [h1, P91.circleFrom_one] at he
        have := P91.circleFrom_inj hx ⟨le_rfl, one_pos⟩ hcI
          ((P91.circleFrom_zero e.1).trans he)
        simp only [c] at this; linarith
  obtain ⟨k, hk⟩ := h.2 _ hK.isOpen_compl ⟨_, hc⟩
  have ht := P91.turn_mem e.1 (e.2 k)
  have hce := P91.circleFrom_turn hx (show e.2 k ∈ S04.boundaryCircle from (h.1.2.2 k).1)
  refine ⟨k, not_le.1 fun hh => hk ⟨_, Or.inl ⟨ht.1, hh⟩, hce⟩,
    not_le.1 fun hh => hk ⟨_, Or.inr ⟨hh, ht.2.le⟩, hce⟩⟩

/-- A dense list has points on both sides of a circle point, arbitrarily close. -/
theorem dense_sides {e : CallerEndpoints} (h : DenseList e) {z : ℂ} (hz : ‖z‖ = 1) (hxz : e.1 ≠ z)
    {O : Set ℂ} (hO : O ∈ 𝓝 z) :
    (∃ k, e.2 k ∈ O ∧ S04.turn e.1 (e.2 k) < S04.turn e.1 z) ∧
      ∃ k, e.2 k ∈ O ∧ S04.turn e.1 z < S04.turn e.1 (e.2 k) := by
  have hx : e.1 ∈ S04.boundaryCircle := h.1.1
  set θ := S04.turn e.1 z with hθ
  have hθ0 : 0 < θ := turn_ne_zero h.1.1 hz hxz
  have hθ1 : θ < 1 := (P91.turn_mem e.1 z).2
  have hcz : S04.circleFrom e.1 θ = z := P91.circleFrom_turn hx hz
  have h1 : ∀ᶠ t in 𝓝 θ, S04.circleFrom e.1 t ∈ O :=
    (P91.continuous_circleFrom e.1).continuousAt.eventually_mem (hcz.symm ▸ hO)
  obtain ⟨δ, hδ, hs⟩ := Metric.eventually_nhds_iff.1 h1
  have key : ∀ k, |S04.turn e.1 (e.2 k) - θ| < δ → e.2 k ∈ O := fun k hk => by
    have := hs (show dist (S04.turn e.1 (e.2 k)) θ < δ from hk)
    rwa [P91.circleFrom_turn hx (show e.2 k ∈ S04.boundaryCircle from (h.1.2.2 k).1)] at this
  constructor
  · obtain ⟨k, k1, k2⟩ := dense_between h (a := max 0 (θ - δ)) (b := θ) (le_max_left _ _)
      (max_lt hθ0 (by linarith)) hθ1.le
    refine ⟨k, key k ?_, k2⟩
    have := (le_max_right 0 (θ - δ)).trans_lt k1
    rw [abs_lt]; constructor <;> linarith
  · obtain ⟨k, k1, k2⟩ := dense_between h (a := θ) (b := min 1 (θ + δ)) hθ0.le
      (lt_min hθ1 (by linarith)) (min_le_left _ _)
    refine ⟨k, key k ?_, k1⟩
    have := k2.trans_le (min_le_right 1 (θ + δ))
    rw [abs_lt]; constructor <;> linarith

end CriticalFK.P227
#print axioms CriticalFK.P227.uses_convex
#print axioms CriticalFK.P227.dense_sides
