import CriticalFK.P25Green
import InteractingSLE.GFF.LocalSets.Prop38Version
import InteractingSLE.Spec.Sec7.LocalExtOCov

/-! P25: the density of the weighted disc in the cell of `z` as a measurable function of the closed
set and the point. -/
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory TopologicalSpace
open scoped ENNReal
open QuantumZipper (H greenH zeroGFFTestCov)
open InteractingSLE InteractingSLE.GFF InteractingSLE.Sec6 InteractingSLE.LocalSets
namespace CriticalFK.P25
open Disc

theorem greenH_comm' (x y : ℂ) : greenH x y = greenH y x := by
  unfold greenH
  have h1 : ‖x - (starRingEnd ℂ) y‖ = ‖y - (starRingEnd ℂ) x‖ := by
    rw [← Complex.norm_conj, map_sub, Complex.conj_conj, ← norm_neg]; congr 1; ring
  rw [h1, norm_sub_rev x y]

theorem greenH_harmonic {x : ℂ} (hx : x ∈ H) {S : Set ℂ} (hS : S ⊆ H) (hxS : x ∉ S) :
    InnerProductSpace.HarmonicOnNhd (fun y => greenH y x) S := by
  intro y hy
  have hx' : 0 < x.im := hx
  have hy' : 0 < y.im := hS hy
  have h1 : InnerProductSpace.HarmonicAt (fun y : ℂ => Real.log ‖y - (starRingEnd ℂ) x‖) y := by
    refine (analyticAt_id.sub analyticAt_const).harmonicAt_log_norm fun h => ?_
    have := congrArg Complex.im h
    simp at this; linarith
  have h2 : InnerProductSpace.HarmonicAt (fun y : ℂ => Real.log ‖y - x‖) y := by
    refine (analyticAt_id.sub analyticAt_const).harmonicAt_log_norm fun h => hxS ?_
    have : y = x := sub_eq_zero.1 h
    exact this ▸ hy
  exact h1.sub h2

/-- In `ℍ` the covariance of two bumps with disjoint discs is the Green function. -/
theorem cov_H_two {x₀ y₀ : ℂ} {δ : ℝ} (hδ : 0 < δ) (hx : closedBall x₀ δ ⊆ H)
    (hy : closedBall y₀ δ ⊆ H) (hd : Disjoint (closedBall x₀ δ) (closedBall y₀ δ)) :
    zeroGFFTestCov H (bumpFun x₀ δ) (bumpFun y₀ δ) = (δ ^ 2 * bumpMass) ^ 2 * greenH x₀ y₀ := by
  let bH : LQGMetric.TestOn upperHalfPlaneOpens := bumpTest x₀ hδ hx
  let bH' : LQGMetric.TestOn upperHalfPlaneOpens := bumpTest y₀ hδ hy
  set b := bumpFun x₀ δ with hb
  set b' := bumpFun y₀ δ with hb'
  set M := δ ^ 2 * bumpMass with hM
  have hHo : IsOpen H := QuantumZipper.isOpen_H
  have hs : ∀ x, b x ≠ 0 → x ∈ closedBall x₀ δ := fun x h => by
    rw [mem_closedBall]; by_contra hc; exact h (bumpFun_eq_zero hδ (not_le.1 hc).le)
  have g1 : zeroGFFTestCov H b b' =
      ∫ p : ℂ × ℂ, b p.1 * b' p.2 * greenH p.1 p.2 ∂((volume : Measure ℂ).prod volume) :=
    LQGMetric.zeroGFFTestCov_eq_green (V := upperHalfPlaneOpens) subset_rfl
      isConformalOnto_id_H bH bH'
  have i1 : Integrable (fun p : ℂ × ℂ => b p.1 * b' p.2 * greenH p.1 p.2)
      ((volume : Measure ℂ).prod volume) :=
    integrable_green_two (U := upperHalfPlaneOpens) subset_rfl isConformalOnto_id_H bH bH'
      (fun x => bumpFun_nonneg _ _ x) fun x => bumpFun_nonneg _ _ x
  rw [g1, integral_prod _ i1]
  have hyo : ∀ x ∈ closedBall x₀ δ, ∃ O : Set ℂ, IsOpen O ∧ O ⊆ H ∧ closedBall y₀ δ ⊆ O ∧ x ∉ O :=
    fun x hx' => ⟨H \ {x}, hHo.sdiff isClosed_singleton, sdiff_subset, fun y hy' =>
      ⟨hy hy', fun h => hd.le_bot ⟨(show y = x from h) ▸ hx', hy'⟩⟩, fun h => h.2 rfl⟩
  have hinner : ∀ x, ∫ y, b x * b' y * greenH x y = b x * (greenH y₀ x * M) := by
    intro x
    by_cases hxb : b x = 0
    · simp [hxb]
    obtain ⟨O, hO, hOH, hyO, hxO⟩ := hyo x (hs x hxb)
    have hmv := integral_mul_bumpFun_of_harmonic hO
      (greenH_harmonic (hx (hs x hxb)) hOH hxO) hδ hyO
    rw [← hmv, ← integral_const_mul]
    congr 1; funext y
    rw [greenH_comm' x y]; ring
  simp_rw [hinner]
  have hmv := integral_mul_bumpFun_of_harmonic (hHo.sdiff (isClosed_singleton (x := y₀)))
    (greenH_harmonic (hy (mem_closedBall_self hδ.le)) (S := H \ {y₀}) sdiff_subset
      fun h => h.2 rfl) hδ (x := x₀) fun x hx' => ⟨hx hx', fun h => hd.le_bot
        ⟨hx', (show x = y₀ from h) ▸ mem_closedBall_self hδ.le⟩⟩
  have e : (fun x => b x * (greenH y₀ x * M)) = fun x => M * (greenH x y₀ * b x) := by
    funext x; rw [greenH_comm' y₀ x]; ring
  rw [e, integral_const_mul, hmv]
  ring

/-- The point has distance at least `δ` from the set and from the real line. -/
def Fr (δ : ℝ) (S : Set ℂ) (y : ℂ) : Prop := δ < y.im ∧ Disjoint S (ball y δ)

theorem Fr.sub {δ : ℝ} {S : Set ℂ} {y : ℂ} (hδ : 0 < δ) (h : Fr (2 * δ) S y) :
    closedBall y δ ⊆ H \ S := fun w hw => by
  refine ⟨(closedBall_subset_H_iff (by linarith : (0 : ℝ) ≤ 2 * δ)).2 h.1
    (closedBall_subset_closedBall (by linarith) hw), fun hS => h.2.le_bot ⟨hS, ?_⟩⟩
  exact closedBall_subset_ball (by linarith) hw

theorem eventually_Fr {S : Set ℂ} (hS : IsOpen (H \ S)) {y : ℂ} (hy : y ∈ H \ S) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), Fr (2 * δ) S y := by
  obtain ⟨r, hr, hr2⟩ := Metric.isOpen_iff.1 hS y hy
  have hyi : 0 < y.im := hy.1
  have : Ioo 0 (min r y.im / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by positivity)
  filter_upwards [this] with δ hδ
  have h1 := min_le_left r y.im
  have h2 := min_le_right r y.im
  have h3 := hδ.2
  refine ⟨by linarith, Set.disjoint_left.2 fun w hw hw2 => ?_⟩
  exact (hr2 (ball_subset_ball (by linarith) hw2)).2 hw

/-- The Green function of the complement at two points, from bumps. -/
def gr (δ : ℝ) (S : Set ℂ) (z y : ℂ) : ℝ :=
  zeroGFFTestCov (H \ S) (bumpFun z δ) (bumpFun y δ) / (δ ^ 2 * bumpMass) ^ 2

open Classical in
/-- The density of the weighted disc of radius `ρ` in the cell of `z`, read with bumps. -/
def densA (δ ρ : ℝ) (S : Set ℂ) (z y : ℂ) : ℝ≥0∞ :=
  if Fr (2 * δ) S z ∧ Fr (2 * δ) S y ∧ Real.exp (-gr δ S z y) < ρ then
    ENNReal.ofReal ((1 - Real.exp (-(2 * gr δ S z y))) *
      Real.exp (2 * rcov (H \ S) δ y y) / (2 * y.im) ^ 2)
  else 0

variable {S V : Set ℂ} {z y : ℂ} {φ f : ℂ → ℂ}

/-- For small bumps this is the density of `P25Cell`. -/
theorem densA_eq (hS : IsOpen (H \ S)) (hV : Cell V z φ f) (hVS : V ⊆ H \ S)
    (hVo : IsOpen ((H \ S) \ V)) (hVc : ∀ y ∈ (H \ S) \ V, ∀ δ, closedBall y δ ⊆ H \ S →
      closedBall y δ ⊆ (H \ S) \ V) (hVc' : ∀ y ∈ V, ∀ δ, closedBall y δ ⊆ H \ S →
      closedBall y δ ⊆ V) (hyz : y ≠ z) {ρ : ℝ} (hρ : ρ < 1) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), densA δ ρ S z y = dens V φ ρ y := by
  have hzS : z ∈ H \ S := hVS hV.mem
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  by_cases hyS : y ∈ H \ S
  swap
  · filter_upwards [hpos] with δ hδ
    have h1 : ¬ Fr (2 * δ) S y := fun h => hyS (h.sub hδ (mem_closedBall_self hδ.le))
    rw [densA, if_neg fun h => h1 h.2.1, dens, indicator_of_notMem fun h => hyS (hVS h.1)]
  by_cases hyV : y ∈ V
  · have hdist : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < dist z y / 2 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (half_pos (dist_pos.2 hyz.symm)))
    filter_upwards [hpos, eventually_Fr hS hzS, eventually_Fr hS hyS, hdist] with δ hδ h1 h2 h3
    have bz := hVc' z hV.mem δ (h1.sub hδ)
    have by' := hVc' y hyV δ (h2.sub hδ)
    have hVH : V ⊆ H := hVS.trans sdiff_subset
    have hd : Disjoint (closedBall z δ) (closedBall y δ) :=
      closedBall_disjoint_closedBall (by linarith)
    have hm := bump_mass_ne hδ
    have hgr : gr δ S z y = -Real.log ‖φ y‖ := by
      have e1 := rcov_cell sdiff_subset hV hVS hVo hδ bz by'
      rw [rcov, cov_H_two hδ (bz.trans hVH) (by'.trans hVH) hd, sub_div,
        mul_div_cancel_left₀ _ hm] at e1
      rw [← greenDiff_base hV hyV hyz, ← e1, gr]; ring
    have hrc : rcov (H \ S) δ y y = Real.log (2 * y.im) - Real.log (cr φ y) := by
      rw [rcov_cell sdiff_subset hV hVS hVo hδ by' by', greenDiff_diag hVH hV hyV]
    have hφ0 : 0 < ‖φ y‖ := norm_pos_iff.2 fun h =>
      hyz (hV.injφ hyV hV.mem (h.trans hV.φ_zero.symm))
    have hφ1 : ‖φ y‖ < 1 := by simpa using hV.mφ hyV
    have hyi : 0 < 2 * y.im := by have : 0 < y.im := hVH hyV; linarith
    have hcr := hV.cr_pos hyV
    have e2 : Real.exp (-gr δ S z y) = ‖φ y‖ := by rw [hgr, neg_neg, Real.exp_log hφ0]
    have e3 : Real.exp (-(2 * gr δ S z y)) = ‖φ y‖ ^ 2 := by
      rw [← e2, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have e4 : Real.exp (2 * rcov (H \ S) δ y y) = ((2 * y.im) / cr φ y) ^ 2 := by
      rw [hrc, ← Real.log_div hyi.ne' hcr.ne']
      rw [show (2 : ℝ) * Real.log (2 * y.im / cr φ y) = (2 : ℕ) * Real.log (2 * y.im / cr φ y) by
        norm_num, Real.exp_nat_mul, Real.exp_log (by positivity)]
    by_cases hρy : ‖φ y‖ < ρ
    · rw [densA, if_pos ⟨h1, h2, by rwa [e2]⟩, dens,
        indicator_of_mem (show y ∈ V ∩ {y | ‖φ y‖ < ρ} from ⟨hyV, hρy⟩), e3, e4]
      congr 1
      have h4 : 0 < 1 - ‖φ y‖ ^ 2 := by nlinarith
      have h5 := hV.deriv_pos hyV
      have h6 : y.im ≠ 0 := by intro h; rw [h] at hyi; simp at hyi
      rw [cr, wt]
      field_simp
    · rw [densA, if_neg (by rw [e2]; exact fun h => hρy h.2.2), dens,
        indicator_of_notMem fun h => hρy h.2]
  · filter_upwards [hpos] with δ hδ
    rw [dens, indicator_of_notMem fun h => hyV h.1, densA]
    split_ifs with h
    · exfalso
      obtain ⟨h1, h2, h3⟩ := h
      have bz := hVc' z hV.mem δ (h1.sub hδ)
      have by' := hVc y ⟨hyS, hyV⟩ δ (h2.sub hδ)
      have e0 : gr δ S z y = 0 := by
        rw [gr, InteractingSLE.Theorem14.GW3Joint.zeroGFFTestCov_eq_zero_of_split hS sdiff_subset
          hV.isOpen hVo hVS (contDiff_bumpFun z δ).continuous (hasCompactSupport_bumpFun hδ)
          ((tsupport_bumpFun_subset hδ).trans bz) (contDiff_bumpFun y δ).continuous
          (hasCompactSupport_bumpFun hδ) ((tsupport_bumpFun_subset hδ).trans by'), zero_div]
      rw [e0] at h3
      simp at h3; linarith
    · rfl

section Meas
variable {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Set ℂ}

theorem measurableSet_Fr (hA : Measurable[_, hittingSigma] A) (δ : ℝ) :
    MeasurableSet {p : Ω × ℂ | Fr δ (A p.1 ∩ H) p.2} := by
  have e : {p : Ω × ℂ | Fr δ (A p.1 ∩ H) p.2} = {p | δ < p.2.im} \ ⋃ q : ℕ × ℚ,
      {p | (A p.1 ∩ (ball (denseSeq ℂ q.1) q.2 ∩ H)).Nonempty} ∩
        {p | dist (denseSeq ℂ q.1) p.2 + q.2 ≤ δ} := by
    ext ⟨ω, y⟩
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun h => ?_⟩
      obtain ⟨q, ⟨w, hwA, hwb, hwH⟩, hq⟩ := mem_iUnion.1 h
      refine h2.le_bot ⟨⟨hwA, hwH⟩, ?_⟩
      have hq' : dist (denseSeq ℂ q.1) y + q.2 ≤ δ := hq
      have := dist_triangle w (denseSeq ℂ q.1) y
      rw [mem_ball] at hwb ⊢; linarith
    · rintro ⟨h1, h2⟩
      refine ⟨h1, Set.disjoint_left.2 fun w hw hwb => h2 ?_⟩
      have hwb' : dist w y < δ := hwb
      obtain ⟨n, hn⟩ := (denseRange_denseSeq ℂ).exists_dist_lt w
        (show 0 < (δ - dist w y) / 4 by linarith)
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show (δ - dist w y) / 4 < (δ - dist w y) / 2 by
        linarith)
      refine mem_iUnion.2 ⟨(n, r), ⟨w, hw.1, ?_, hw.2⟩, ?_⟩
      · rw [mem_ball]; exact hn.trans hr1
      · show dist (denseSeq ℂ n) y + r ≤ δ
        have := dist_triangle (denseSeq ℂ n) w y
        rw [dist_comm _ w] at this; linarith
  rw [e]
  refine (measurableSet_lt measurable_const (Complex.measurable_im.comp measurable_snd)).diff
    (MeasurableSet.iUnion fun q => MeasurableSet.inter ?_ ?_)
  · exact measurable_fst (hA (measurableSet_hitting (isOpen_ball.inter QuantumZipper.isOpen_H)
      inter_subset_right))
  · exact measurableSet_le ((measurable_const.dist measurable_snd).add_const _) measurable_const

end Meas
end CriticalFK.P25
