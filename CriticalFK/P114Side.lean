import CriticalFK.P105Side
import CriticalFK.P114Swallow
import IGBlueprint.Lib.N59_2BoundaryFiberAnalytic
import InteractingSLE.Foundations.Loewner.YuanCharacterisationArc
import InteractingSLE.Spec.Supplement.SB2LrInj

/-! P114: a cut region either contains a neighbourhood of a real point seen from an earlier time, on its own side of
the driver, or its whole boundary is on the later part of the trace; the later part is then not a simple arc. -/
noncomputable section
open Set Filter Topology Metric
namespace CriticalFK.P114
open QuantumZipper (H Hbar fwdHull fwdMap fwdMapInv IsForwardSol)
open QuantumZipper.RS (shiftDrive)
open InteractingSLE (IsLoewnerTrace RealSwallowAt)
open P105 (CutOff meet_frontier)

/-- The boundary of a bounded open set is not on a compact set which misses it and does not separate. -/
theorem no_region' {K U : Set ℂ} (hK : IsCompact K) (h1 : IsPreconnected Kᶜ)
    (hne : U.Nonempty) (hb : Bornology.IsBounded U) (hd : ∀ z ∈ U, z ∉ K) (hf : frontier U ⊆ K) : False := by
  have h2 : ¬ Bornology.IsBounded (univ : Set ℂ) := NormedSpace.unbounded_univ ℝ ℂ
  have h3 : (U ∪ K) ≠ univ := fun h => h2 (h ▸ hb.union hK.isBounded)
  obtain ⟨z, hz⟩ := (ne_univ_iff_exists_notMem _).1 h3
  rw [mem_union, not_or] at hz
  obtain ⟨y, hy⟩ := hne
  obtain ⟨w, hw, hw'⟩ := meet_frontier h1 ⟨y, hd y hy, hy⟩ ⟨z, hz.2, hz.1⟩
  exact hw (hf hw')

/-- The boundary of a bounded open set is not on an arc which misses it. -/
theorem arc_no_region {η : ℝ → ℂ} {a b : ℝ} (hab : a < b) (hc : ContinuousOn η (Icc a b)) (hi : InjOn η (Icc a b)) {U : Set ℂ}
    (hne : U.Nonempty) (hb : Bornology.IsBounded U) (hd : ∀ z ∈ U, z ∉ η '' Icc a b)
    (hf : frontier U ⊆ η '' Icc a b) : False := by
  exact no_region' (isCompact_Icc.image_of_continuousOn hc)
    (InteractingSLE.YuanCharacterisation.isConnected_compl_image_Icc hab hc hi).isPreconnected hne hb hd hf

variable {W : ℝ → ℝ} {η : ℝ → ℂ} {s u : ℝ} {U : Set ℂ}

section
variable (hη : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0)
include hη hW hW0

theorem ext_cont (hu : 0 ≤ u) : ContinuousOn (extendFrom H (fwdMapInv W u)) Hbar := by
  refine continuousOn_extendFrom (by rw [InteractingSLE.closure_H]) fun x hx => hη.hasBdryLimits hW hW0 hu x hx

theorem ext_eq (hu : 0 ≤ u) {z : ℂ} (hz : z ∈ H) : extendFrom H (fwdMapInv W u) z = fwdMapInv W u z :=
  InteractingSLE.extendFrom_H_eq (InteractingSLE.isConformalBijection_fwdMapInv hW hW0 hu).1.continuousOn hz

/-- The region at time `u` is bounded. -/
theorem img_bdd (c : CutOff W η s U) (hu : 0 ≤ u) (hus : u < s) : Bornology.IsBounded (fwdMap W u '' U) := by
  refine (InteractingSLE.isBounded_fwdHull (QuantumZipper.RS.continuous_shiftDrive hW u) (s - u)).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  have h1 : z ∈ fwdHull W (u + (s - u)) \ fwdHull W u := by
    rw [add_sub_cancel]; exact ⟨c.dead hz, (CutOff.dom hη hW hW0 c hu hus hz).2⟩
  rw [QuantumZipper.fwdHull_add_diff hW hu (sub_pos.2 hus).le] at h1
  exact h1.2

/-- **A free real point, or the boundary is on the later part of the trace.** -/
theorem free_or_arc (c : CutOff W η s U) (hu : 0 ≤ u) (hus : u < s) :
    (∃ x : ℝ, x ≠ 0 ∧ ∃ ε > 0, ball (x : ℂ) ε ∩ H ⊆ fwdMap W u '' U) ∨ frontier U ⊆ η '' Icc u s := by
  by_cases hfree : ∃ x : ℝ, x ≠ 0 ∧ ∃ ε > 0, ball (x : ℂ) ε ∩ H ⊆ fwdMap W u '' U
  · exact Or.inl hfree
  right
  intro p hp
  have hVH : fwdMap W u '' U ⊆ H := by rw [CutOff.img_eq hη hW hW0 c hu hus]; exact fun _ h => h.1
  have hVo := CutOff.img_open hη hW hW0 c hu hus
  have hcl : closure (fwdMap W u '' U) ⊆ Hbar := by rw [← InteractingSLE.closure_H]; exact closure_mono hVH
  have hK : IsCompact (closure (fwdMap W u '' U)) := (img_bdd hη hW hW0 c hu hus).isCompact_closure
  have hE := (hK.image_of_continuousOn ((ext_cont hη hW hW0 hu).mono hcl)).isClosed
  have hUE : U ⊆ extendFrom H (fwdMapInv W u) '' closure (fwdMap W u '' U) := fun z hz =>
    ⟨_, subset_closure ⟨z, hz, rfl⟩, by
      rw [ext_eq hη hW hW0 hu (hVH ⟨z, hz, rfl⟩), CutOff.inv hη hW hW0 c hu hus hz]⟩
  obtain ⟨x, hx, rfl⟩ := closure_minimal hUE hE (frontier_subset_closure hp)
  have hxV : x ∉ fwdMap W u '' U := fun h => by
    rw [ext_eq hη hW hW0 hu (hVH h)] at hp
    rw [CutOff.img_eq hη hW hW0 c hu hus] at h
    rw [frontier, c.op.interior_eq] at hp
    exact hp.2 h.2
  have hxf : x ∈ frontier (fwdMap W u '' U) := by rw [frontier, hVo.interior_eq]; exact ⟨hx, hxV⟩
  rcases CutOff.front hη hW hW0 c hu hus hxf with ⟨h0, ε, hε, h⟩ | h
  · exfalso
    have hxr : x = (x.re : ℂ) := Complex.ext rfl (by rw [h0]; rfl)
    by_cases hr : x.re = 0
    · refine hfree ⟨ε / 2, by positivity, ε / 2, by positivity, (inter_subset_inter_left _ (ball_subset_ball' ?_)).trans h⟩
      rw [hxr, hr, Complex.dist_eq, Complex.ofReal_zero, sub_zero, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    · exact hfree ⟨x.re, hr, ε, hε, by rwa [← hxr]⟩
  · exact h

/-- Late, all points of the region away from the tip are strictly on one side. -/
theorem late_side (hs : 0 < s) (c : CutOff W η s U) {m : ℝ} (hmp : 0 < m) :
    ∀ᶠ u in 𝓝[<] s, (∀ z ∈ U, m ≤ ‖z - η s‖ → 0 < (fwdMap W u z).re) ∨ ∀ z ∈ U, m ≤ ‖z - η s‖ → (fwdMap W u z).re < 0 := by
  obtain ⟨p, hp⟩ : ∃ p, p = η s := ⟨_, rfl⟩
  rw [← hp]
  have hpm : p ∈ η '' Icc 0 s := ⟨s, ⟨hs.le, le_rfl⟩, hp.symm⟩
  obtain ⟨R₀, hR₀⟩ := ((InteractingSLE.isBounded_fwdHull hW s).subset c.dead).subset_closedBall p
  obtain ⟨R, hR⟩ : ∃ R, R = max R₀ 1 := ⟨_, rfl⟩
  have hR1 : ∀ z ∈ U, ‖z - p‖ ≤ R := fun z hz => ((dist_eq_norm z p) ▸ mem_closedBall.1 (hR₀ hz)).trans (hR ▸ le_max_left _ _)
  have hRp : 0 < R := hR ▸ lt_max_of_lt_right one_pos
  obtain ⟨A, hA⟩ : ∃ A, A = max (Real.log R - Real.log m) 0 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := hA ▸ le_max_right _ _
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * A + 1 := ⟨_, rfl⟩
  have hBp : 0 < B := by rw [hB]; positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = R * Real.exp (-B) := ⟨_, rfl⟩
  have hδp : 0 < δ := by rw [hδ]; positivity
  have hδR : δ < R := by rw [hδ]; exact mul_lt_of_lt_one_right hRp (Real.exp_lt_one_iff.2 (by linarith))
  have hlog : Real.log (R / δ) = B := by
    rw [hδ, div_mul_eq_div_div, div_self hRp.ne', Real.log_div one_ne_zero (Real.exp_pos _).ne', Real.log_one, Real.log_exp]; ring
  have hsmall : ∀ z, m ≤ ‖z - p‖ → Real.pi * ((Real.log R - Real.log ‖z - p‖) / Real.log (R / δ)) < Real.pi / 2 := fun z hz => by
    have h1 : Real.log R - Real.log ‖z - p‖ ≤ A := (sub_le_sub_left (Real.log_le_log hmp hz) _).trans (hA ▸ le_max_left _ _)
    have h2 : (Real.log R - Real.log ‖z - p‖) / Real.log (R / δ) < 1 / 2 := by
      rw [hlog, div_lt_iff₀ hBp]; linarith
    nlinarith [Real.pi_pos]
  have hc : ContinuousWithinAt η (Ici 0) s := hη.2.1 s hs.le
  obtain ⟨r, hr, hrη⟩ := Metric.continuousWithinAt_iff.1 hc δ hδp
  filter_upwards [Ioo_mem_nhdsLT hs, Ioo_mem_nhdsLT (show s - r < s by linarith)] with u hu hur
  have hηδ : ∀ t ∈ Icc u s, ‖η t - p‖ < δ := fun t ht => by
    have := hrη (show t ∈ Ici 0 from hu.1.le.trans ht.1) (by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1, hur.1])
    rwa [dist_eq_norm, ← hp] at this
  have him : ∀ z ∈ U, 0 < (fwdMap W u z).im := fun z hz =>
    QuantumZipper.FwdHolo.mapsTo_fwdMap hW hu.1.le (CutOff.dom hη hW hW0 c hu.1.le hu.2 hz)
  rcases CutOff.one_side hη hW hW0 c hu.1.le hu.2 hpm hδp hδR hηδ hR1 with h | h
  · left; intro z hz hzm
    have h1 := (h z hz).trans_lt (hsmall z hzm)
    rcases Complex.arg_lt_pi_div_two_iff.1 h1 with h2 | h2 | h2
    · exact h2
    · linarith [him z hz]
    · have := him z hz; rw [h2] at this; simp at this
  · right; intro z hz hzm
    have h1 := (h z hz).trans_lt (hsmall z hzm)
    by_contra hre
    have h2 := Complex.arg_le_pi_div_two_iff.2 (Or.inl (not_lt.1 hre))
    linarith

/-- A free real point lies on the side on which the region is seen late. -/
theorem free_sign (c : CutOff W η s U) (hu : 0 ≤ u) (hus : u < s) {x : ℝ} (hx : x ≠ 0)
    (hf : ∃ ε > 0, ball (x : ℂ) ε ∩ H ⊆ fwdMap W u '' U) {q : ℂ} (hq : q ∈ U) :
    (x < 0 → ∀ᶠ v in 𝓝[<] s, (fwdMap W v q).re < 0) ∧ (0 < x → ∀ᶠ v in 𝓝[<] s, 0 < (fwdMap W v q).re) := by
  obtain ⟨ε, hε, hf⟩ := hf
  have hs : 0 < s := hu.trans_lt hus
  have hVH : fwdMap W u '' U ⊆ H := by rw [CutOff.img_eq hη hW hW0 c hu hus]; exact fun _ h => h.1
  obtain ⟨r, hr⟩ : ∃ r, r = min ε |x| := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact lt_min hε (abs_pos.2 hx)
  have hcf := InteractingSLE.isConformalBijection_fwdMapInv hW hW0 hu
  have hEc := ext_cont hη hW hW0 hu
  -- a free point near `x` which is not over the tip
  obtain ⟨x', hx', hne⟩ : ∃ x' : ℝ, (x' : ℂ) ∈ ball (x : ℂ) r ∧ extendFrom H (fwdMapInv W u) x' ≠ η s := by
    by_contra hno
    push Not at hno
    refine IGBlueprint.Lib.N59_2.no_constant_boundary_interval (F := extendFrom H (fwdMapInv W u)) (x := x) hr0 ?_ ?_ (hEc.mono inter_subset_left)
      (p := η s) fun z hz hz0 => ?_
    · exact (hcf.1.mono inter_subset_left).congr fun z hz => ext_eq hη hW hW0 hu hz.1
    · intro z hz w hw e
      rw [ext_eq hη hW hW0 hu hz.1, ext_eq hη hW hW0 hu hw.1] at e
      rw [← QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 hu hz.1, e, QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 hu hw.1]
    · have hzr : z = (z.re : ℂ) := Complex.ext rfl (by rw [hz0]; rfl)
      rw [hzr] at hz ⊢
      exact hno _ hz
  have hxd : |x' - x| < r := by rwa [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real] at hx'
  have hxa : |x' - x| < |x| := hxd.trans_le (hr ▸ min_le_right _ _)
  have hfx : ∃ ρ > 0, ball (x' : ℂ) ρ ∩ H ⊆ fwdMap W u '' U := by
    refine ⟨r - dist (x' : ℂ) x, sub_pos.2 hx', (inter_subset_inter_left _ (ball_subset_ball' ?_)).trans hf⟩
    rw [sub_add_cancel, hr]; exact min_le_left _ _
  obtain ⟨m, hm⟩ : ∃ m, m = ‖extendFrom H (fwdMapInv W u) x' - η s‖ / 2 := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; exact half_pos (norm_pos_iff.2 (sub_ne_zero.2 hne))
  have hxb : (x' : ℂ) ∈ Hbar := show 0 ≤ (x' : ℂ).im by simp
  have hfar : ∀ᶠ z in 𝓝[H] (x' : ℂ), m ≤ ‖fwdMapInv W u z - η s‖ := by
    have h1 : Tendsto (fun z => ‖extendFrom H (fwdMapInv W u) z - η s‖) (𝓝[H] (x' : ℂ)) (𝓝 ‖extendFrom H (fwdMapInv W u) x' - η s‖) :=
      ((((hEc _ hxb).mono QuantumZipper.H_subset_Hbar).tendsto).sub_const _).norm
    filter_upwards [h1.eventually (lt_mem_nhds (show m < _ by rw [hm]; exact half_lt_self (by linarith))), eventually_mem_nhdsWithin] with z hz hzH
    rw [ext_eq hη hW hW0 hu hzH] at hz; exact hz.le
  have hin : ∀ᶠ z in 𝓝[H] (x' : ℂ), z ∈ fwdMap W u '' U := by
    obtain ⟨ρ, hρ, h⟩ := hfx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hρ), eventually_mem_nhdsWithin] with z h1 h2 using h ⟨h1, h2⟩
  have hsw := CutOff.swallow hη hW hW0 c hu hus (x := x') (fun h => by rw [h, zero_sub, abs_neg] at hxa; exact lt_irrefl _ hxa) hfx
  have hqp : 0 < ‖q - η s‖ := norm_pos_iff.2 fun h => c.off q hq (sub_eq_zero.1 h ▸ ⟨s, ⟨hs.le, le_rfl⟩, rfl⟩)
  have hWs := QuantumZipper.RS.continuous_shiftDrive hW u
  have hNB : (𝓝[H] (x' : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by rw [InteractingSLE.closure_H]; exact hxb)
  -- a point of the region, far from the tip, seen near the image of `x'`
  have hpt : ∀ v ∈ Ioo u s, ∀ O : Set ℝ, IsOpen O → (fwdMap (shiftDrive W u) (v - u) (x' : ℂ)).re ∈ O →
      ∃ z ∈ U, m ≤ ‖z - η s‖ ∧ (fwdMap W v z).re ∈ O := fun v hv O hO hX => by
    obtain ⟨w, hw⟩ := hsw.2.1 (v - u) ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have h1 := (InteractingSLE.Theorem14.SB.Lk.continuousWithinAt_fwdMap_real hWs (by linarith [hv.1]) hw).1
    have h2 := (Complex.continuous_re.continuousAt.tendsto.comp h1).eventually (hO.mem_nhds hX)
    obtain ⟨y, hy1, hy2, hy3⟩ := (h2.and (hfar.and hin)).exists
    obtain ⟨z, hz, rfl⟩ := hy3
    rw [CutOff.inv hη hW hW0 c hu hus hz] at hy2
    refine ⟨z, hz, hy2, ?_⟩
    have h3 := (InteractingSLE.fwdMap_add_shift hW hW0 hu (show 0 ≤ v - u by linarith [hv.1])
      (z := z) (by rw [add_sub_cancel]; exact CutOff.dom hη hW hW0 c (hu.trans hv.1.le) hv.2 hz)).2
    rw [add_sub_cancel] at h3
    rw [← h3]; exact hy1
  have hls := late_side hη hW hW0 hs c (lt_min hm0 hqp)
  constructor
  · intro hneg
    have hx0 : x' < 0 := by rw [abs_of_neg hneg] at hxa; linarith [(abs_lt.1 hxa).2]
    filter_upwards [hls, Ioo_mem_nhdsLT hus] with v hv hvm
    rcases hv with h | h
    · obtain ⟨w, hw⟩ := hsw.2.1 (v - u) ⟨by linarith [hvm.1], by linarith [hvm.2]⟩
      obtain ⟨z, hz, h1, h2⟩ := hpt v hvm (Iio 0) isOpen_Iio
        (InteractingSLE.ZhanGT4.re_fwdMap_neg hWs (InteractingSLE.shiftDrive_zero W u) hx0 hw ⟨by linarith [hvm.1], le_rfl⟩)
      exact absurd (h z hz ((min_le_left _ _).trans h1)) (not_lt.2 (le_of_lt h2))
    · exact h q hq (min_le_right _ _)
  · intro hpos
    have hx0 : 0 < x' := by rw [abs_of_pos hpos] at hxa; linarith [(abs_lt.1 hxa).1]
    filter_upwards [hls, Ioo_mem_nhdsLT hus] with v hv hvm
    rcases hv with h | h
    · exact h q hq (min_le_right _ _)
    · obtain ⟨w, hw⟩ := hsw.2.1 (v - u) ⟨by linarith [hvm.1], by linarith [hvm.2]⟩
      obtain ⟨z, hz, h1, h2⟩ := hpt v hvm (Ioi 0) isOpen_Ioi
        (InteractingSLE.re_fwdMap_pos hWs (InteractingSLE.shiftDrive_zero W u) hx0 hw ⟨by linarith [hvm.1], le_rfl⟩)
      exact absurd (h z hz ((min_le_left _ _).trans h1)) (not_lt.2 (le_of_lt h2))

end
end CriticalFK.P114
