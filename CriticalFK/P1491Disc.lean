import CriticalFK.P1491Thick
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Convex

/-! P1491: regions whose limit in the chart is a closed disc. No small set separates two large connected sets, and
points on both sides of the rim of a disc which are close to each other are close to the rim. -/
noncomputable section
open Set Filter Topology Metric
namespace CriticalFK.P1491

variable {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)] {Y : Type*} [MetricSpace Y]

/-- The regions `C n` tend in the chart to the closed disc `ψ '' closedBall 0 1`, with uniform local connectivity. -/
structure Disc (C : ∀ n, Set (X n)) (h : ∀ n, X n → Y) (ψ : ℂ → Y) : Prop where
  cont : ContinuousOn ψ (closedBall 0 1)
  inj : InjOn ψ (closedBall 0 1)
  into : ∀ ε > 0, ∀ᶠ n in atTop, ∀ p ∈ C n, ∃ u ∈ closedBall (0:ℂ) 1, dist (h n p) (ψ u) < ε
  dense : Dense C h (ψ '' closedBall 0 1)
  linked : Linked C h

theorem Linked.comp {C : ∀ n, Set (X n)} {h : ∀ n, X n → Y} (hL : Linked C h) {θ : ℕ → ℕ} (hθ : Tendsto θ atTop atTop) :
    Linked (fun j => C (θ j)) (fun j => h (θ j)) := fun ε hε => by
  obtain ⟨δ, hδ, H⟩ := hL ε hε; exact ⟨δ, hδ, hθ.eventually H⟩

theorem Disc.comp {C : ∀ n, Set (X n)} {h : ∀ n, X n → Y} {ψ : ℂ → Y} (hD : Disc C h ψ) {θ : ℕ → ℕ}
    (hθ : Tendsto θ atTop atTop) : Disc (fun j => C (θ j)) (fun j => h (θ j)) ψ :=
  ⟨hD.cont, hD.inj, fun ε hε => hθ.eventually (hD.into ε hε), fun u hu ε hε => hθ.eventually (hD.dense u hu ε hε),
    hD.linked.comp hθ⟩

/-- In the closed disc two points are joined by a connected compact set which avoids a third one. -/
theorem ball_avoid {a b s : ℂ} (ha : a ∈ closedBall (0:ℂ) 1) (hb : b ∈ closedBall (0:ℂ) 1) (has : a ≠ s) (hbs : b ≠ s) :
    ∃ Q ⊆ closedBall (0:ℂ) 1, IsCompact Q ∧ IsConnected Q ∧ a ∈ Q ∧ b ∈ Q ∧ s ∉ Q := by
  have hcv := convex_closedBall (0:ℂ) 1
  have seg : ∀ x y : ℂ, IsCompact (segment ℝ x y) ∧ IsConnected (segment ℝ x y) := fun x y => by
    constructor
    · rw [segment_eq_image]
      exact isCompact_Icc.image (by fun_prop)
    · exact ⟨⟨x, left_mem_segment ℝ x y⟩, (convex_segment x y).isPreconnected⟩
  by_cases hs : s ∈ segment ℝ a b
  swap
  · exact ⟨_, hcv.segment_subset ha hb, (seg a b).1, (seg a b).2, left_mem_segment ℝ a b, right_mem_segment ℝ a b, hs⟩
  have hab : a ≠ b := by rintro rfl; rw [segment_same] at hs; exact has hs.symm
  have hso : s ∈ openSegment ℝ a b := mem_openSegment_of_ne_left_right has hbs hs
  have hs1 : s ∈ ball (0:ℂ) 1 := by
    rw [← interior_closedBall (0:ℂ) one_ne_zero]
    exact (strictConvex_closedBall ℝ (0:ℂ) 1).openSegment_subset ha hb hab hso
  obtain ⟨p, q, hp, hq, hpq, hs2⟩ := hso
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have hn : 0 < ‖b - a‖ := norm_pos_iff.2 hba
  rw [mem_ball_zero_iff] at hs1
  set τ : ℝ := (1 - ‖s‖) / ‖b - a‖ with hτ
  have hτ0 : 0 < τ := div_pos (by linarith) hn
  set c : ℂ := s + (τ:ℂ) * Complex.I * (b - a) with hcdef
  have hcb : c ∈ closedBall (0:ℂ) 1 := by
    rw [mem_closedBall_zero_iff]
    calc ‖c‖ ≤ ‖s‖ + ‖(τ:ℂ) * Complex.I * (b - a)‖ := norm_add_le _ _
      _ = ‖s‖ + τ * ‖b - a‖ := by simp [abs_of_pos hτ0]
      _ = 1 := by rw [hτ, div_mul_cancel₀ _ hn.ne']; ring
      _ ≤ 1 := le_rfl
  -- the coordinate along the segment and across it
  have miss : ∀ (x : ℂ) (α : ℝ), α ≠ 0 → x - s = (α:ℂ) * (b - a) → s ∉ segment ℝ x c := by
    intro x α hα hx hmem
    obtain ⟨m, l, hm, hl, hml, h1⟩ := hmem
    have h2 : ((m * α : ℝ) + (l * τ : ℝ) * Complex.I) * (b - a) = 0 := by
      have e1 : (m:ℂ) + l = 1 := by exact_mod_cast hml
      have h1' : (m:ℂ) * x + (l:ℂ) * c = s := by simpa [Complex.real_smul] using h1
      have e2 : x = s + (α:ℂ) * (b - a) := by rw [← hx]; ring
      rw [e2, hcdef] at h1'
      push_cast
      linear_combination h1' - s * e1
    have h3 := (mul_eq_zero.1 h2).resolve_right hba
    have hre : m * α = 0 := by simpa using congrArg Complex.re h3
    have him : l * τ = 0 := by simpa using congrArg Complex.im h3
    have hl0 : l = 0 := (mul_eq_zero.1 him).resolve_right hτ0.ne'
    have hm0 : m = 0 := (mul_eq_zero.1 hre).resolve_right hα
    rw [hl0, hm0] at hml; norm_num at hml
  have epq : (p:ℂ) + q = 1 := by exact_mod_cast hpq
  have es : (p:ℂ) * a + (q:ℂ) * b = s := by simpa [Complex.real_smul] using hs2
  have h1 : s ∉ segment ℝ a c := miss a (-q) (by simpa using hq.ne') (by push_cast; linear_combination -a * epq + es)
  have h2 : s ∉ segment ℝ b c := miss b p hp.ne' (by linear_combination -b * epq + es)
  refine ⟨segment ℝ a c ∪ segment ℝ b c, union_subset (hcv.segment_subset ha hcb) (hcv.segment_subset hb hcb),
    (seg a c).1.union (seg b c).1, ?_, .inl (left_mem_segment ℝ a c), .inr (left_mem_segment ℝ b c), fun h => h.elim h1 h2⟩
  exact ⟨⟨a, .inl (left_mem_segment ℝ a c)⟩, (seg a c).2.isPreconnected.union c (right_mem_segment ℝ a c) (right_mem_segment ℝ b c)
    (seg b c).2.isPreconnected⟩

/-- **No bottleneck.** Two points of the region away from `y` are joined in the region away from `y`, uniformly. -/
theorem Disc.avoid {C : ∀ n, Set (X n)} {h : ∀ n, X n → Y} {ψ : ℂ → Y} (hD : Disc C h ψ) {c : ℝ} (hc : 0 < c) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ a ∈ C n, ∀ b ∈ C n, ∀ s ∈ C n, c ≤ dist (h n a) (h n s) → c ≤ dist (h n b) (h n s) →
      ∃ T ⊆ C n, IsPreconnected T ∧ a ∈ T ∧ b ∈ T ∧ ∀ p ∈ T, δ ≤ dist (h n p) (h n s) := by
  by_contra hcon
  push Not at hcon
  have hk : ∀ k : ℕ, (0:ℝ) < 1 / ((k:ℝ) + 1) := fun k => by positivity
  have hex : ∀ k : ℕ, ∃ n, k ≤ n ∧ ∃ a ∈ C n, ∃ b ∈ C n, ∃ s ∈ C n, ∃ α ∈ closedBall (0:ℂ) 1,
      ∃ β ∈ closedBall (0:ℂ) 1, ∃ σ ∈ closedBall (0:ℂ) 1, c ≤ dist (h n a) (h n s) ∧ c ≤ dist (h n b) (h n s) ∧
      (∀ T ⊆ C n, IsPreconnected T → a ∈ T → b ∈ T → ∃ p ∈ T, dist (h n p) (h n s) < 1 / ((k:ℝ) + 1)) ∧
      dist (h n a) (ψ α) < 1 / ((k:ℝ) + 1) ∧ dist (h n b) (ψ β) < 1 / ((k:ℝ) + 1) ∧
      dist (h n s) (ψ σ) < 1 / ((k:ℝ) + 1) := by
    intro k
    obtain ⟨n, ⟨a, ha, b, hb, s, hs, h1, h2, h3⟩, h4, h5⟩ :=
      ((hcon _ (hk k)).and_eventually ((hD.into _ (hk k)).and (eventually_ge_atTop k))).exists
    obtain ⟨α, hα, hα'⟩ := h4 a ha
    obtain ⟨β, hβ, hβ'⟩ := h4 b hb
    obtain ⟨σ, hσ, hσ'⟩ := h4 s hs
    exact ⟨n, h5, a, ha, b, hb, s, hs, α, hα, β, hβ, σ, hσ, h1, h2, h3, hα', hβ', hσ'⟩
  choose n hn a ha b hb s hs α hα β hβ σ hσ h1 h2 h3 hα' hβ' hσ' using hex
  have hcp := ((isCompact_closedBall (0:ℂ) 1).prod ((isCompact_closedBall (0:ℂ) 1).prod (isCompact_closedBall (0:ℂ) 1)))
  obtain ⟨⟨α₀, β₀, σ₀⟩, ⟨m1, m2, m3⟩, κ, hκ, hlim⟩ := hcp.tendsto_subseq (x := fun k => (α k, β k, σ k)) fun k => ⟨hα k, hβ k, hσ k⟩
  have l1 : Tendsto (α ∘ κ) atTop (𝓝 α₀) := (continuous_fst.tendsto _).comp hlim
  have l2 : Tendsto (β ∘ κ) atTop (𝓝 β₀) := ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have l3 : Tendsto (σ ∘ κ) atTop (𝓝 σ₀) := ((continuous_snd.comp continuous_snd).tendsto _).comp hlim
  have hz : Tendsto (fun j => 1 / ((κ j : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hκ.tendsto_atTop
  have conv : ∀ (x : ∀ k, X (n k)) (ξ : ℕ → ℂ) (ξ₀ : ℂ), ξ₀ ∈ closedBall (0:ℂ) 1 → (∀ k, ξ k ∈ closedBall (0:ℂ) 1) →
      (∀ k, dist (h (n k) (x k)) (ψ (ξ k)) < 1 / ((k:ℝ) + 1)) → Tendsto (ξ ∘ κ) atTop (𝓝 ξ₀) →
      Tendsto (fun j => h (n (κ j)) (x (κ j))) atTop (𝓝 (ψ ξ₀)) := by
    intro x ξ ξ₀ h0 hξ hd hl
    have e1 : Tendsto (fun j => ψ (ξ (κ j))) atTop (𝓝 (ψ ξ₀)) :=
      (hD.cont ξ₀ h0).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hl, Eventually.of_forall fun j => hξ _⟩)
    refine (tendsto_iff_of_dist ?_).2 e1
    exact squeeze_zero (fun _ => dist_nonneg) (fun j => (hd (κ j)).le) hz
  have c1 := conv a α α₀ m1 hα hα' l1
  have c2 := conv b β β₀ m2 hβ hβ' l2
  have c3 := conv s σ σ₀ m3 hσ hσ' l3
  have n1 : α₀ ≠ σ₀ := by
    rintro rfl
    have := le_of_tendsto_of_tendsto' tendsto_const_nhds (c1.dist c3) fun j => h1 (κ j)
    rw [dist_self] at this; linarith
  have n2 : β₀ ≠ σ₀ := by
    rintro rfl
    have := le_of_tendsto_of_tendsto' tendsto_const_nhds (c2.dist c3) fun j => h2 (κ j)
    rw [dist_self] at this; linarith
  obtain ⟨Q, hQb, hQc, hQ1, hQa, hQs, hQσ⟩ := ball_avoid m1 m2 n1 n2
  have hψQ : IsCompact (ψ '' Q) := hQc.image_of_continuousOn (hD.cont.mono hQb)
  have hnot : ψ σ₀ ∉ ψ '' Q := by
    rintro ⟨u, hu, he⟩
    have e : u = σ₀ := hD.inj (hQb hu) m3 he
    exact hQσ (e ▸ hu)
  obtain ⟨d, hd, hdQ⟩ : ∃ d > 0, ∀ v ∈ ψ '' Q, 3 * d ≤ dist v (ψ σ₀) := by
    have hne : (ψ '' Q).Nonempty := ⟨_, mem_image_of_mem ψ hQa⟩
    refine ⟨infDist (ψ σ₀) (ψ '' Q) / 3, div_pos ((hψQ.isClosed.notMem_iff_infDist_pos hne).1 hnot) (by norm_num), fun v hv => ?_⟩
    have := infDist_le_dist_of_mem (x := ψ σ₀) hv
    rw [dist_comm]; linarith
  have hθ : Tendsto (fun j => n (κ j)) atTop atTop :=
    tendsto_atTop_mono (fun j => (hκ.id_le j).trans (hn (κ j))) tendsto_id
  obtain ⟨δ, hδ, hT⟩ := thicken (hD.linked.comp hθ) (Q := ψ '' Q)
    (fun u hu ε hε => hθ.eventually (hD.dense u (image_mono hQb hu) ε hε)) hψQ
    (hQ1.isPreconnected.image ψ (hD.cont.mono hQb)) ⟨_, mem_image_of_mem ψ hQa⟩ hd
  obtain ⟨j, g1, g2, g3, g4, g5⟩ := (hT.and (((tendsto_iff_dist_tendsto_zero.1 c1).eventually (gt_mem_nhds hδ)).and
    (((tendsto_iff_dist_tendsto_zero.1 c2).eventually (gt_mem_nhds hδ)).and
      (((tendsto_iff_dist_tendsto_zero.1 c3).eventually (gt_mem_nhds hd)).and (hz.eventually (gt_mem_nhds hd)))))).exists
  obtain ⟨T, hTC, hT1, hET, hT2⟩ := g1 {a (κ j), b (κ j)} (by rintro p (rfl | rfl); exacts [ha _, hb _]) (by
    rintro p (rfl | rfl)
    · exact ⟨_, mem_image_of_mem ψ hQa, g2⟩
    · exact ⟨_, mem_image_of_mem ψ hQs, g3⟩)
  obtain ⟨p, hp, hp2⟩ := h3 (κ j) T hTC hT1.isPreconnected (hET (.inl rfl)) (hET (.inr rfl))
  obtain ⟨v, hv, hpv⟩ := hT2 p hp
  have := hdQ v hv
  have := dist_triangle4 v (h (n (κ j)) p) (h (n (κ j)) (s (κ j))) (ψ σ₀)
  rw [dist_comm] at hpv
  linarith

/-- **Close points on both sides of the rim are close to the rim.** `O n` are points which stay away from the open disc,
`R n` the rim of the region. -/
theorem rim_near {K O R : ∀ n, Set (X n)} {h : ∀ n, X n → Y} {ψ : ℂ → Y} (hD : Disc K h ψ)
    (hR : ∀ u ∈ sphere (0:ℂ) 1, ∀ ε > 0, ∀ᶠ n in atTop, ∃ b ∈ R n, dist (h n b) (ψ u) < ε)
    (hO : ∀ r < 1, ∃ δ > 0, ∀ᶠ n in atTop, ∀ p ∈ O n, ∀ u ∈ closedBall (0:ℂ) r, δ ≤ dist (h n p) (ψ u))
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ᶠ n in atTop, ∀ x ∈ O n, ∀ x' ∈ K n, dist (h n x) (h n x') < δ →
      ∃ b ∈ R n, dist (h n x') (h n b) < ε := by
  have hu := (isCompact_closedBall (0:ℂ) 1).uniformContinuousOn_of_continuous hD.cont
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.1 hu (ε/4) (by positivity)
  -- a finite net of the circle
  obtain ⟨t, htS, htf, htc⟩ := (isCompact_sphere (0:ℂ) 1).finite_cover_balls (half_pos hη)
  have hnet : ∀ᶠ n in atTop, ∀ u ∈ t, ∃ b ∈ R n, dist (h n b) (ψ u) < ε/4 :=
    htf.eventually_all.2 fun u hu => hR u (htS hu) _ (by positivity)
  set r : ℝ := 1 - min (η/2) (1/2) with hr
  have hr1 : r < 1 := by have : 0 < min (η/2) (1/2) := by positivity
                         linarith
  have hr0 : 0 < r := by have : min (η/2) (1/2) ≤ 1/2 := min_le_right _ _
                         linarith
  obtain ⟨δ, hδ, hO⟩ := hO r hr1
  refine ⟨δ/2, half_pos hδ, ?_⟩
  filter_upwards [hnet, hO, hD.into (min (δ/2) (ε/4)) (by positivity)] with n g1 g2 g3 x hx x' hx' hxx
  obtain ⟨u, hu1, hd⟩ := g3 x' hx'
  have hd1 := hd.trans_le (min_le_left _ _)
  have hd2 := hd.trans_le (min_le_right _ _)
  by_cases hur : ‖u‖ ≤ r
  · have := g2 x hx u (mem_closedBall_zero_iff.2 hur)
    have := dist_triangle (h n x) (h n x') (ψ u)
    linarith
  · push Not at hur
    have hu0 : 0 < ‖u‖ := hr0.trans hur
    have hu1' := mem_closedBall_zero_iff.1 hu1
    set w : ℂ := ((‖u‖⁻¹ : ℝ) : ℂ) * u with hw
    have hwn : ‖w‖ = 1 := by simp [hw, hu0.ne']
    have hwu : dist u w < η/2 + η/2 := by
      have e1 : u - w = ((1 - ‖u‖⁻¹ : ℝ) : ℂ) * u := by rw [hw]; push_cast; ring
      have e2 : 1 ≤ ‖u‖⁻¹ := (one_le_inv₀ hu0).2 hu1'
      rw [dist_eq_norm, e1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      have : -(1 - ‖u‖⁻¹) * ‖u‖ = 1 - ‖u‖ := by field_simp; ring
      rw [this]
      have : min (η/2) (1/2) ≤ η/2 := min_le_left _ _
      linarith
    obtain ⟨v, hv, hwv⟩ := mem_iUnion₂.1 (htc (mem_sphere_zero_iff_norm.2 hwn))
    obtain ⟨b, hb, hbv⟩ := g1 v hv
    have hwc : w ∈ closedBall (0:ℂ) 1 := mem_closedBall_zero_iff.2 hwn.le
    have hvc : v ∈ closedBall (0:ℂ) 1 := sphere_subset_closedBall (htS hv)
    have f1 := hu u hu1 w hwc (by linarith)
    have f2 := hu w hwc v hvc (by rw [mem_ball] at hwv; linarith)
    refine ⟨b, hb, ?_⟩
    have t1 := dist_triangle4 (h n x') (ψ u) (ψ w) (ψ v)
    have t2 := dist_triangle (h n x') (ψ v) (h n b)
    rw [dist_comm] at hbv
    linarith

end CriticalFK.P1491
