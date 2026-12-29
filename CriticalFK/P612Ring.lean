import CriticalFK.S49DefsCut
import IGBlueprint.Lib.N78_1FinUqe
import IGBlueprint.Lib.RingGrowthGrow

/-! P612: the normalized automorphism calculation for round rings. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric IGBlueprint
open scoped Classical

namespace CriticalFK.P612
open S49

theorem isOpen_ring (r : ℝ) : IsOpen (ring r) :=
  (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)

theorem circle_mem_closure_ring {r : ℝ} (hr : r < 1) {z : ℂ}
    (hz : z ∈ S04.boundaryCircle) : z ∈ closure (ring r) := by
  have hzn : ‖z‖ = 1 := hz
  have hc : Continuous fun t : ℝ => ((1 - t : ℝ) : ℂ) * z := by fun_prop
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [sub_zero, Complex.ofReal_one, one_mul] at ht
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.2 hr) one_pos)] with t ht
  have hn : ‖((1 - t : ℝ) : ℂ) * z‖ = 1 - t := by
    rw [norm_mul, hzn, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [ht.2.trans_le (min_le_right (1-r) 1)])]
  constructor <;> rw [hn]
  · linarith [ht.2.trans_le (min_le_left (1-r) 1)]
  · linarith [ht.1]

/-- Continuity on an outer collar and circle-valued boundary values give a uniform
outer-edge estimate. No assertion about the inner edge is needed. -/
theorem outer_collar {r : ℝ} (hr : r < 1) {f : ℂ → ℂ}
    (hc : ContinuousOn f (ring r ∪ S04.boundaryCircle))
    (he : MapsTo f S04.boundaryCircle S04.boundaryCircle) :
    ∀ ε > (0 : ℝ), ∃ ρ < 1, ∀ z ∈ ring r, ρ < ‖z‖ → 1 - ε < ‖f z‖ := by
  intro ε hε
  let q := (r + 1) / 2
  have hrq : r < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  let C : Set ℂ := {z | q ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
  have hC : IsCompact C := by
    refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) ?_
    intro z hz
    simpa using hz.2
  have hsub : C ⊆ ring r ∪ S04.boundaryCircle := by
    intro z hz
    rcases hz.2.lt_or_eq with h | h
    · exact Or.inl ⟨hrq.trans_le hz.1, h⟩
    · exact Or.inr h
  let B := C ∩ {z | ‖f z‖ ≤ 1 - ε}
  have hB : IsCompact B := hC.of_isClosed_subset
    ((hc.mono hsub).norm.preimage_isClosed_of_isClosed hC.isClosed isClosed_Iic)
    inter_subset_left
  rcases B.eq_empty_or_nonempty with h0 | h0
  · refine ⟨q, hq1, fun z hz hqz => ?_⟩
    by_contra! hn
    have : z ∈ B := ⟨⟨hqz.le, hz.2.le⟩, hn⟩
    rw [h0] at this
    exact this.elim
  · obtain ⟨w, hw, hmax⟩ := hB.exists_isMaxOn h0 continuous_norm.continuousOn
    have hw1 : ‖w‖ < 1 := lt_of_le_of_ne hw.1.2 fun hw' => by
      have hn : ‖f w‖ = 1 := he hw'
      have : ‖f w‖ ≤ 1 - ε := hw.2
      linarith
    refine ⟨max q ‖w‖, max_lt hq1 hw1, fun z hz hρz => ?_⟩
    by_contra! hn
    have hzB : z ∈ B := ⟨⟨(le_max_left _ _).trans hρz.le, hz.2.le⟩, hn⟩
    exact hρz.not_ge ((hmax hzB).trans (le_max_right _ _))

/-- Positive radii are determined even before a boundary normalization is imposed. -/
theorem ringChart_radius_eq {r s : ℝ} {f : ℂ → ℂ}
    (hr : 0 < r) (hs : 0 < s) (hs1 : s < 1)
    (h : RingChart r (ring s) S04.boundaryCircle 1 f) : s = r := by
  let g := Function.invFunOn f (ring r)
  have er : E3.Rg (-Real.log r) = ring r := by
    simp [E3.Rg, AnnularCut.ring, ring, Real.exp_log hr]
  have es : E3.Rg (-Real.log s) = ring s := by
    simp [E3.Rg, AnnularCut.ring, ring, Real.exp_log hs]
  have hi : InjOn f (ring r) := h.inj.mono subset_union_left
  have hg : DifferentiableOn ℂ g (ring s) := by
    rw [← h.image]
    exact Lib.N79_1Ring.differentiableOn_invFunOn (isOpen_ring r) h.hol hi
  have H : E3.Equiv2 (-Real.log r) (-Real.log s) f g := by
    refine ⟨neg_pos.2 (Real.log_neg hr h.radius.2), neg_pos.2 (Real.log_neg hs hs1),
      er.symm ▸ h.hol, es.symm ▸ hg, ?_, ?_, ?_, ?_⟩
    · rw [er, es]
      exact h.image ▸ mapsTo_image f (ring r)
    · rw [er, es]
      intro z hz
      exact Function.invFunOn_mem (show z ∈ f '' ring r by rwa [h.image])
    · rw [er]
      exact fun z hz => hi.leftInvOn_invFunOn hz
    · rw [es]
      exact fun z hz => Function.invFunOn_eq (show z ∈ f '' ring r by rwa [h.image])
  have he := E3.ring_unique H
  exact (Real.log_injOn_pos hs hr) (neg_injective he)

/-- The only normalized holomorphic bijection of two positive round rings that
maps the outer circle to the outer circle is the identity. -/
theorem normalized_ringChart {r s : ℝ} {f : ℂ → ℂ}
    (hr : 0 < r) (hs : 0 < s) (hs1 : s < 1)
    (h : RingChart r (ring s) S04.boundaryCircle 1 f) :
    s = r ∧ EqOn f id (ring r ∪ S04.boundaryCircle) := by
  have hsr := ringChart_radius_eq hr hs hs1 h
  subst s
  have hm : MapsTo f (ring r) (ring r) := by
    conv_rhs => rw [← h.image]
    exact mapsTo_image f (ring r)
  have he : MapsTo f S04.boundaryCircle S04.boundaryCircle := by
    conv_rhs => rw [← h.edge]
    exact mapsTo_image f S04.boundaryCircle
  obtain ⟨c, hc, hf⟩ := (Lib.RingGrowth.goalGrow r r f hr h.radius.2 hr
    h.hol hm (outer_collar h.radius.2 h.cont he)).2 rfl
  have h1 : (1 : ℂ) ∈ S04.boundaryCircle := by simp [S04.boundaryCircle]
  have hf' : EqOn f (fun z => c * z) (ring r) := hf
  have hfA : EqOn f (fun z => c * z) (ring r ∪ S04.boundaryCircle) :=
    hf'.of_subset_closure h.cont (by fun_prop) subset_union_left (by
      rintro z (hz | hz)
      · exact subset_closure hz
      · exact circle_mem_closure_ring h.radius.2 hz)
  have hc1 : c = 1 := by
    have := hfA (Or.inr h1)
    simpa only [h.root, mul_one] using this.symm
  refine ⟨rfl, fun z hz => ?_⟩
  simpa only [hc1, one_mul, id_eq] using hfA hz

end CriticalFK.P612
