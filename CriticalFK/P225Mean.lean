import CriticalFK.P225Change
import CriticalFK.P225Data
import IGBlueprint.Lib.N26_2R
import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N43_5FinVan

/-!
# P225: the two mean functions agree at the line

`mean_match`: if the words `v` and `u` have the same height at some point of each interval on which the coordinate change is increasing,
then the difference of their bounded harmonic extensions, in the chart, has the limit `0` at every point of `J`, marks and the point
which goes to infinity included.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace CriticalFK.P225

open IGBlueprint IGBlueprint.Lib

namespace Chg

variable {φ ψ : SphereMap} {D R : Region} {W : Set ℂ} {J : Set ℝ} (C : Chg φ ψ D R W J)
include C

/-- The change into the chart turned at infinity. -/
theorem turn : Chg φ (ψ ∘ exchange) D R W J := ⟨C.A, N16_1Fin.mob_exchange.pre C.B, C.poleA, C.poleB, C.opn, C.up, C.maps, C.nhd, C.off⟩

theorem turn_mvS {x : ℝ} (hx : x ∈ J) : mvS φ (ψ ∘ exchange) W x = exchange (mvS φ ψ W x) := by
  refine tendsto_nhds_unique (C.turn.lim hx).1 ?_
  refine ((N16_1Fin.mob_exchange.cont.tendsto _).comp (C.lim hx).1).congr' ?_
  obtain ⟨r, hr, h1, -⟩ := C.nhd x hx
  filter_upwards [inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr))] with z hz
  obtain ⟨a1, a2⟩ := C.pre_mem (h1 hz)
  obtain ⟨b1, b2⟩ := C.turn.pre_mem (h1 hz)
  have h3 : exchange (pre φ (ψ ∘ exchange) z) = pre φ ψ z :=
    C.B.1.2.2.1.injOn (N16_1Fin.mob_exchange.half.mapsTo b1) a1 (b2.trans a2.symm)
  rw [Function.comp_apply, ← h3]
  exact N3_2.exchange_exchange _

/-- A finite set of real values and infinity is avoided near each point of `J`, except perhaps at the point. -/
theorem isolated {S : Set ℝ} (hS : S.Finite) {x : ℝ} (hx : x ∈ J) : ∃ r > 0, H ∩ ball (x : ℂ) r ⊆ W ∧ Ioo (x - r) (x + r) ⊆ J ∧
    ∀ y ∈ Ioo (x - r) (x + r), y ≠ x → mvS φ ψ W y ≠ pole ∧ (mv φ ψ W y).re ∉ S := by
  by_cases hp : mvS φ ψ W x = pole
  · have h1 : mvS φ (ψ ∘ exchange) W x = pt 0 := by rw [C.turn_mvS hx, hp, N33_1Fin.exchange_pole]
    obtain ⟨r, hr, h2, h3, h4, h5, -⟩ := C.turn.near hx (by rw [h1]; exact OnePoint.coe_ne_infty _)
    -- near infinity the values are large
    obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ s ∈ S, |s| < K := by
      obtain ⟨K, hK⟩ := (hS.isCompact).isBounded.exists_norm_le
      exact ⟨K + 1, fun s hs => (hK s hs).trans_lt (lt_add_one K)⟩
    have h6 : {q : Sph | q ∉ realPt '' Icc (-K) K} ∈ 𝓝 (mvS φ ψ W x) := by
      rw [hp]
      refine IsOpen.mem_nhds ?_ ?_
      · exact ((isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed).isOpen_compl
      · rintro ⟨y, -, h⟩; exact OnePoint.coe_ne_infty _ h
    obtain ⟨ε, hε, h7⟩ := Metric.mem_nhdsWithin_iff.1 ((C.mvS_cont _ (Or.inr ⟨x, hx, rfl⟩)).preimage_mem_nhdsWithin h6)
    refine ⟨min r ε, lt_min hr hε, (inter_subset_inter_right _ (ball_subset_ball (min_le_left _ _))).trans h2,
      (Ioo_subset_Ioo (by linarith [min_le_left r ε]) (by linarith [min_le_left r ε])).trans h3, fun y hy hyx => ?_⟩
    have hyr : y ∈ Ioo (x - r) (x + r) := ⟨by linarith [hy.1, min_le_left r ε], by linarith [hy.2, min_le_left r ε]⟩
    have hyJ := h3 hyr
    have hfin : mvS φ ψ W y ≠ pole := fun h => hyx (by
      have e1 : mvS φ (ψ ∘ exchange) W y = pt 0 := by rw [C.turn_mvS hyJ, h, N33_1Fin.exchange_pole]
      refine h5.injOn hyr ⟨by linarith, by linarith⟩ ?_
      show (value (mvS φ (ψ ∘ exchange) W y)).re = (value (mvS φ (ψ ∘ exchange) W x)).re
      rw [e1, h1])
    refine ⟨hfin, fun hs => ?_⟩
    have h8 : mvS φ ψ W y ∉ realPt '' Icc (-K) K := h7 ⟨by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [hy.1, hy.2, min_le_right r ε], Or.inr ⟨y, hyJ, rfl⟩⟩
    refine h8 ⟨(mv φ ψ W y).re, ?_, (C.mv_real hyJ hfin).1⟩
    have := abs_lt.1 (hK _ hs)
    exact ⟨this.1.le, this.2.le⟩
  · obtain ⟨r, hr, h2, h3, h4, h5, -⟩ := C.near hx hp
    set B : Set ℝ := {y ∈ Ioo (x - r) (x + r) | (mv φ ψ W y).re ∈ S ∧ y ≠ x} with hB
    have hBf : B.Finite := by
      refine Set.Finite.of_finite_image (f := fun y : ℝ => (mv φ ψ W y).re) (hS.subset ?_) (h5.injOn.mono fun y hy => hy.1)
      rintro _ ⟨y, hy, rfl⟩; exact hy.2.1
    obtain ⟨ε, hε, h6⟩ := Metric.mem_nhds_iff.1 (hBf.isClosed.isOpen_compl.mem_nhds (show x ∈ Bᶜ from fun h => h.2.2 rfl))
    rw [Real.ball_eq_Ioo] at h6
    refine ⟨min r ε, lt_min hr hε, (inter_subset_inter_right _ (ball_subset_ball (min_le_left _ _))).trans h2,
      (Ioo_subset_Ioo (by linarith [min_le_left r ε]) (by linarith [min_le_left r ε])).trans h3, fun y hy hyx => ?_⟩
    have hyr : y ∈ Ioo (x - r) (x + r) := ⟨by linarith [hy.1, min_le_left r ε], by linarith [hy.2, min_le_left r ε]⟩
    exact ⟨h4 y hyr, fun hs => h6 ⟨by linarith [hy.1, min_le_right r ε], by linarith [hy.2, min_le_right r ε]⟩ ⟨hyr, hs, hyx⟩⟩

/-- The words agree at some point of each interval of increase. -/
def DM (φ ψ : SphereMap) (W : Set ℂ) (J : Set ℝ) (v u : Word) : Prop :=
  ∀ a b : ℝ, a < b → Ioo a b ⊆ J → (0 : ℝ) ∉ Ioo a b → (∀ x ∈ Ioo a b, mvS φ ψ W x ≠ pole ∧ (mv φ ψ W x).re ≠ 0) →
    StrictMonoOn (fun x : ℝ => (mv φ ψ W x).re) (Ioo a b) →
    ∃ t ∈ Ioo a b, t ∉ v.marks ∧ (mv φ ψ W t).re ∉ u.marks ∧ v.heights 4 t = u.heights 4 (mv φ ψ W t).re

theorem heights_eq {v u : Word} (hDM : DM φ ψ W J v u) {x : ℝ} (hx : x ∈ J) (hp : mvS φ ψ W x ≠ pole) (hv : x ∉ v.marks)
    (hu : (mv φ ψ W x).re ∉ u.marks) : v.heights 4 x = u.heights 4 (mv φ ψ W x).re := by
  obtain ⟨r, hr, h2, h3, h4, h5, -⟩ := C.near hx hp
  have hc : ContinuousAt (fun y : ℝ => (mv φ ψ W y).re) x := by
    have h6 := C.mv_cont _ ⟨Or.inr ⟨x, hx, rfl⟩, hp⟩
    have h7 : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝 x) (𝓝[{z | z ∈ W ∪ Complex.ofReal '' J ∧ mvS φ ψ W z ≠ pole}] (x : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨Complex.continuous_ofReal.tendsto x, ?_⟩
      filter_upwards [Ioo_mem_nhds (show x - r < x by linarith) (show x < x + r by linarith)] with y hy
      exact ⟨Or.inr ⟨y, h3 hy, rfl⟩, h4 y hy⟩
    exact (Complex.continuous_re.tendsto _).comp (h6.tendsto.comp h7)
  have m0 : ∀ w : Word, (0 : ℝ) ∈ w.marks := fun w => (N7_1H.mem_marks w 0).2 (Or.inl rfl)
  have hx0 : x ≠ 0 := fun h => hv (h ▸ m0 v)
  have hy0 : (mv φ ψ W x).re ≠ 0 := fun h => hu (h ▸ m0 u)
  obtain ⟨ε, hε, h6⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem (Ioo_mem_nhds (show x - r < x by linarith) (show x < x + r by linarith))
    (inter_mem (isOpen_ne.mem_nhds hx0) (hc.preimage_mem_nhds (isOpen_ne.mem_nhds hy0))))
    (inter_mem (N42_1Fin.heights_near 4 v hv) (hc.preimage_mem_nhds (N42_1Fin.heights_near 4 u hu))))
  rw [Real.ball_eq_Ioo] at h6
  obtain ⟨t, ht, -, -, h7⟩ := hDM (x - ε) (x + ε) (by linarith) (fun y hy => h3 (h6 hy).1.1) (fun h => (h6 h).1.2.1 rfl)
    (fun y hy => ⟨h4 y (h6 hy).1.1, (h6 hy).1.2.2⟩) (h5.mono fun y hy => (h6 hy).1.1)
  have h8 := (h6 ht).2
  exact h8.1.symm.trans (h7.trans h8.2)

/-- **The means agree at the line.** -/
theorem mean_match {v u : Word} (hDM : DM φ ψ W J v u) {x : ℝ} (hx : x ∈ J) :
    Tendsto (fun z => u.mean 4 (mv φ ψ W z) - v.mean 4 z) (𝓝[H] (x : ℂ)) (𝓝 0) := by
  have hu := N7_1F.mean_spec 4 u
  have hv := N7_1F.mean_spec 4 v
  obtain ⟨r₁, hr₁, h1, h2, h3⟩ := C.isolated (N4_1.marks_finite u) hx
  obtain ⟨r₂, hr₂, h4⟩ : ∃ r₂ > 0, ∀ y ∈ Ioo (x - r₂) (x + r₂), y ≠ x → y ∉ v.marks := by
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 (((N4_1.marks_finite v).subset (sdiff_subset (t := {x}))).isClosed.isOpen_compl.mem_nhds
      (show x ∈ (v.marks \ {x})ᶜ from fun h => h.2 rfl))
    rw [Real.ball_eq_Ioo] at h
    exact ⟨ε, hε, fun y hy hyx hm => h hy ⟨hm, hyx⟩⟩
  set r := min r₁ r₂ with hr
  have hr0 : 0 < r := lt_min hr₁ hr₂
  have hW : ∀ z ∈ halfDisk r, z + x ∈ W := fun z hz => h1 ⟨by
    show 0 < (z + x).im
    simpa using (show 0 < z.im from hz.1), by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right]
    have := mem_ball_zero_iff.1 hz.2
    exact this.trans_le (min_le_left _ _)⟩
  have hsh : ∀ y : ℝ, Tendsto (fun z : ℂ => z + x) (𝓝[H] (y : ℂ)) (𝓝[H] ((y + x : ℝ) : ℂ)) := fun y => by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun z : ℂ => z + x := by fun_prop
      have h := this.tendsto (y : ℂ)
      rw [← Complex.ofReal_add] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      show 0 < (z + x).im
      simpa using (show 0 < z.im from hz)
  let f : ℂ → ℝ := fun z => u.mean 4 (mv φ ψ W (z + x)) - v.mean 4 (z + x)
  have ho : IsOpen (halfDisk r) := QuantumZipper.isOpen_H.inter isOpen_ball
  have hf : Harmonic (halfDisk r) f := by
    have a1 : Harmonic (halfDisk r) fun z => u.mean 4 (mv φ ψ W (z + x)) :=
      N43_5Fin.harmonic_comp hu.1 ho (C.mv_diff.comp ((differentiable_id.add_const (x : ℂ)).differentiableOn) hW) fun z hz => (C.pt_mv (hW z hz)).2
    have a2 : Harmonic (halfDisk r) fun z => v.mean 4 (z + x) :=
      N43_5Fin.harmonic_comp hv.1 ho ((differentiable_id.add_const (x : ℂ)).differentiableOn) fun z hz => C.up (hW z hz)
    exact a1.sub a2
  obtain ⟨K, hK⟩ := hu.2.1
  obtain ⟨K', hK'⟩ := hv.2.1
  have hb : chartBound f r := fun ρ hρ => by
    refine ⟨max 1 (K + K'), lt_max_of_lt_left one_pos, fun z hz => ?_⟩
    have hz' : z ∈ halfDisk r := ⟨hz.1, ball_subset_ball hρ.2.le hz.2⟩
    have b1 := hK _ (C.pt_mv (hW z hz')).2
    have b2 := hK' _ (C.up (hW z hz'))
    have b3 : |f z| ≤ K + K' := (abs_sub _ _).trans (add_le_add b1 b2)
    have b4 : (0 : ℝ) ≤ max 0 (-Real.log z.im) := le_max_left _ _
    have b5 : (1 : ℝ) ≤ max 1 (K + K') := le_max_left _ _
    nlinarith [le_max_right 1 (K + K')]
  have hlim : ∀ y ∈ Ioo (-r) r, y ≠ 0 → Tendsto f (𝓝[H] (y : ℂ)) (𝓝 0) := by
    intro y hy hy0
    have hy1 : y + x ∈ Ioo (x - r₁) (x + r₁) := ⟨by linarith [hy.1, min_le_left r₁ r₂], by linarith [hy.2, min_le_left r₁ r₂]⟩
    have hy2 : y + x ∈ Ioo (x - r₂) (x + r₂) := ⟨by linarith [hy.1, min_le_right r₁ r₂], by linarith [hy.2, min_le_right r₁ r₂]⟩
    have hyx : y + x ≠ x := fun h => hy0 (by linarith)
    have hJ := h2 hy1
    obtain ⟨c1, c2⟩ := h3 _ hy1 hyx
    have c3 := h4 _ hy2 hyx
    have d1 : Tendsto (mv φ ψ W) (𝓝[H] ((y + x : ℝ) : ℂ)) (𝓝[H] (((mv φ ψ W (y + x : ℝ)).re : ℝ) : ℂ)) := by
      have e1 : (((mv φ ψ W (y + x : ℝ)).re : ℝ) : ℂ) = mv φ ψ W (y + x : ℝ) := Complex.ext rfl ((Complex.ofReal_im _).trans (C.mv_real hJ c1).2.symm)
      rw [e1]
      obtain ⟨ρ, hρ, e2, -⟩ := C.nhd _ hJ
      have hn : H ∩ ball ((y + x : ℝ) : ℂ) ρ ∈ 𝓝[H] ((y + x : ℝ) : ℂ) := inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hρ))
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · refine ((C.mv_cont _ ⟨Or.inr ⟨_, hJ, rfl⟩, c1⟩).tendsto).mono_left (nhdsWithin_le_iff.2 (mem_of_superset hn fun z hz => ⟨Or.inl (e2 hz), ?_⟩))
        rw [C.mvS_eq (e2 hz), ← (C.pt_mv (e2 hz)).1]; exact OnePoint.coe_ne_infty _
      · filter_upwards [hn] with z hz using (C.pt_mv (e2 hz)).2
    have d2 := (hu.2.2 _ c2).comp (d1.comp (hsh y))
    have d3 := (hv.2.2 _ c3).comp (hsh y)
    have d4 := d2.sub d3
    rw [C.heights_eq hDM hJ c1 c3 c2, sub_self] at d4
    exact d4
  have hfin := (N26_2.removable_access r hr0 f hf hb 0 ⟨by linarith, hr0⟩ hlim).1
  have hback : Tendsto (fun z : ℂ => z - x) (𝓝[H] (x : ℂ)) (𝓝[H] ((0 : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun z : ℂ => z - x := by fun_prop
      have h := this.tendsto (x : ℂ)
      rw [sub_self] at h
      simpa using h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      show 0 < (z - x).im
      simpa using (show 0 < z.im from hz)
  have := hfin.comp hback
  refine this.congr fun z => ?_
  simp only [f, Function.comp_apply, sub_add_cancel]

end Chg

end CriticalFK.P225
