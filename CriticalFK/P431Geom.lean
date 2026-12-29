import CriticalFK.P431Coupling
import MoT.S13C1
import MoT.S15A4I
import MoT.S16C3AD
import IGBlueprint.Lib.N30_1DiskFiber
import IGBlueprint.Lib.N14_2Adjacent

/-! P431, part 2: the pocket of `-1`. The trunk `X` is at the last point of this pocket when it meets `[-∞,-1]` first, and the pocket is a component
of the complement of the first piece already. Contacts far away exist also at `κ = 4`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P431
attribute [-instance] IGBlueprint.curveTopology

/-! ## The first visit -/

theorem left_ray {x : ℝ} : x ∈ Side.left.ray ↔ x < 0 := by
  show 0 < (-1 : ℝ) * x ↔ _
  constructor <;> intro h <;> linarith

theorem right_ray {x : ℝ} : x ∈ Side.right.ray ↔ 0 < x := by
  show 0 < (1 : ℝ) * x ↔ _
  constructor <;> intro h <;> linarith

theorem realPt_inj {x y : ℝ} (h : realPt x = realPt y) : x = y := N7_3Fin.realPt_inj h

theorem realPt_ne_pole (x : ℝ) : realPt x ≠ pole := OnePoint.coe_ne_infty _

/-- **The first visit of `[-∞,-1]` is the end of the pocket of `-1`.** -/
theorem first_pocket {X : Curve} (hG : N4_5I.Good X) (hc : N5_3Fin.Good X) (h1 : realPt (-1) ∉ X.trace)
    (hf : ∀ R : ℝ, ∃ x ∈ Side.left.ray, R < |x| ∧ realPt x ∈ X.trace) :
    ∃ q : Pocket, q.ofChord X ∧ q.side = .left ∧ realPt (-1) ∈ q.base ∧ q.last < 1 ∧ X.firstTime behindL = q.last := by
  obtain ⟨q, hq, hs, hb⟩ := S12G.exists_base (s := .left) hG (left_ray.2 (by norm_num)) h1
  refine ⟨q, hq, hs, hb, ?_⟩
  have hdis := hq.2.2.2.2.2.2.1
  obtain ⟨x, hx, hx1, h2 | ⟨hl, y, hxy, hy, hB⟩⟩ := S12G.base_eq hc hq
  · exfalso
    obtain ⟨z, hz, hzx, hzt⟩ := hf |x|
    refine disjoint_left.1 hdis ?_ hzt
    rw [h2.2.2, hs]
    refine ⟨z, ?_, rfl⟩
    show (-1 : ℝ) * x < -1 * z
    have := left_ray.1 hz
    rw [abs_of_neg this] at hzx
    linarith [le_abs_self x, neg_abs_le x]
  · refine ⟨hl, ?_⟩
    rw [hs] at hx hxy hB
    have hx' : x ≤ 0 := by have : (0 : ℝ) ≤ -1 * x := hx; linarith
    have hxy' : y < x := by have : (-1 : ℝ) * x < -1 * y := hxy; linarith
    have hB' : ∀ z : ℝ, realPt z ∈ q.base ↔ y < z ∧ z < x := fun z => by
      rw [hB]
      constructor
      · rintro ⟨w, ⟨h3, h4⟩, e⟩
        obtain rfl := realPt_inj e
        have h3 : (-1 : ℝ) * x < -1 * w := h3
        have h4 : (-1 : ℝ) * w < -1 * y := h4
        constructor <;> linarith
      · rintro ⟨h3, h4⟩
        exact ⟨z, ⟨show (-1 : ℝ) * x < -1 * z by linarith, show (-1 : ℝ) * z < -1 * y by linarith⟩, rfl⟩
    have h3 := (hB' (-1)).1 hb
    have hI : q.last ∈ unitInterval := ⟨hq.1.trans hq.2.1.le, hl.le⟩
    refine first_eq hI (by rw [hy]; exact mem_insert_of_mem _ ⟨y, h3.1.le, rfl⟩) fun u hu => ?_
    have huI : u ∈ unitInterval := ⟨hu.1, hu.2.le.trans hl.le⟩
    rintro (h | ⟨z, hz, h⟩)
    · have h4 : X.run u = X.run 1 := by rw [h]; exact hc.2.2.1.symm
      exact absurd (hc.1 huI ⟨zero_le_one, le_rfl⟩ h4) (hu.2.trans hl).ne
    · have hz' : z ≤ -1 := hz
      have h4 := (S12G.order_contacts hc .left z (left_ray.2 (by linarith)) y (left_ray.2 (by linarith)) u huI q.last hI h.symm hy).1 hu.2
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at h4
      exact disjoint_left.1 hdis ((hB' z).2 ⟨by linarith, by linarith⟩) (by rw [h]; exact N9_8.run_mem_trace X u)

/-! ## Components -/

/-- Two components of the half-plane off a closed set which are both near one free real point are equal. -/
theorem same_comp {C : Set Sph} (hC : IsClosed C) {V W : Region} (hV : IsComp (half \ C) V) (hW : IsComp (half \ C) W) {x : ℝ}
    (hx : realPt x ∉ C) (h1 : realPt x ∈ closure V) (h2 : realPt x ∈ closure W) : V = W := by
  have ho : IsOpen (pt ⁻¹' Cᶜ) := hC.isOpen_compl.preimage OnePoint.continuous_coe
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 ho (x : ℂ) hx
  set B : Set Sph := pt '' (Metric.ball (x : ℂ) r ∩ H) with hBd
  have hBp : IsPreconnected B := by
    refine IsPreconnected.image ?_ _ OnePoint.continuous_coe.continuousOn
    exact ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hBs : B ⊆ half \ C := by
    rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
    exact ⟨⟨z, hz', rfl⟩, hb hz⟩
  have hn : pt '' Metric.ball (x : ℂ) r ∈ 𝓝 (realPt x) :=
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds ⟨_, Metric.mem_ball_self hr, rfl⟩
  have meet : ∀ {V : Region}, IsComp (half \ C) V → realPt x ∈ closure V → (V ∩ B).Nonempty := fun {V} hV h => by
    obtain ⟨y, hy, hyV⟩ := mem_closure_iff_nhds.1 h _ hn
    obtain ⟨z, hz, rfl⟩ := hy
    obtain ⟨w, -, e⟩ := hV
    have h3 := (connectedComponentIn_subset _ _ (e ▸ hyV)).1
    exact ⟨pt z, hyV, z, ⟨hz, S13C0.pt_mem.1 h3⟩, rfl⟩
  have full : ∀ {V : Region}, IsComp (half \ C) V → realPt x ∈ closure V → ∀ y ∈ B, V = connectedComponentIn (half \ C) y := fun {V} hV h y hy => by
    obtain ⟨u, hu, huB⟩ := meet hV h
    obtain ⟨w, -, rfl⟩ := hV
    have h3 := connectedComponentIn_eq hu
    rw [h3]
    exact connectedComponentIn_eq (hBp.subset_connectedComponentIn huB hBs hy)
  obtain ⟨u, -, hu⟩ := meet hV h1
  exact (full hV h1 u hu).trans (full hW h2 u hu).symm

theorem trace_first {X : Curve} {t : ℝ} (ht : t ∈ unitInterval) : (X.part 0 t).trace ⊆ X.trace := by
  rw [N49_3Fin.trace_part X ht]
  rintro _ ⟨u, -, rfl⟩
  exact N9_8.run_mem_trace X u

/-- A pocket is a component off the chord up to its last time. -/
theorem pocket_comp {X : Curve} (hc : N5_3Fin.Good X) {q : Pocket} (hq : q.ofChord X) :
    IsComp (half \ (X.part 0 q.last).trace) (onSphere q.dom) := by
  have hI : q.last ∈ unitInterval := ⟨hq.1.trans hq.2.1.le, hq.2.2.1⟩
  have h := N30_1DiskFiber.isComp_compl_of_frontier_subset (F := halfᶜ ∪ (X.part 0 q.last).trace) (N6_6Region.dom_region hq)
    (disjoint_left.2 fun z hz hz' => ?_) ?_
  · rwa [compl_union, compl_compl, ← sdiff_eq] at h
  · have h1 : z ∈ half \ X.trace := N6_6Region.dom_in hq hz
    exact hz'.elim (fun h => h h1.1) fun h => h1.2 (trace_first hI h)
  · rw [(S12G.pocket_shape hc hq).front]
    refine union_subset ?_ fun z hz => Or.inl ?_
    · rintro _ ⟨u, hu, rfl⟩
      right
      rw [N49_3Fin.trace_part X hI]
      exact ⟨u, ⟨hq.1.trans hu.1, hu.2⟩, rfl⟩
    · exact S12G.shore_not_half (closure_mono hq.2.2.2.2.2.1 hz)

/-! ## The change of the target on the half-plane -/

theorem tm_half {e : ℝ} (he : e ≠ 0) : MapsTo (targetMap e) half half := by
  rintro _ ⟨z, hz, rfl⟩
  have h : targetMap e (pt z) = pt (e * z / (e + z)) := by
    show (if z = -(e : ℂ) then pole else _) = _
    refine ite_eq_right fun h => ?_
    have h1 : 0 < z.im := hz
    rw [h] at h1; simp at h1
  rw [h]; exact ⟨_, N62_5Fin.coord_mem he hz, rfl⟩

theorem inv_mv (x : Sph) : targetMap 1 (mv x) = x := N33_1Fin.targetMap_inv (e := 1) one_ne_zero x
theorem mv_inv (x : Sph) : mv (targetMap 1 x) = x := by
  have := N33_1Fin.targetMap_inv neg_one_ne x
  rwa [neg_neg] at this

def mvH : Sph ≃ₜ Sph where
  toFun := mv
  invFun := targetMap 1
  left_inv := inv_mv
  right_inv := mv_inv
  continuous_toFun := mv_cont
  continuous_invFun := N33_1Fin.continuous_targetMap one_ne_zero

theorem mv_half {z : Sph} : mv z ∈ half ↔ z ∈ half :=
  ⟨fun h => by rw [← inv_mv z]; exact tm_half one_ne_zero h, fun h => tm_half neg_one_ne h⟩

theorem mv_image : mv '' half = half :=
  Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact mv_half.2 hz) fun z hz => ⟨targetMap 1 z, tm_half one_ne_zero hz, mv_inv z⟩

theorem mv_comp {C : Set Sph} {U : Region} (h : IsComp (half \ C) U) : IsComp (half \ mv '' C) (mv '' U) := by
  obtain ⟨z, hz, rfl⟩ := h
  have e : mv '' (half \ C) = half \ mv '' C := by rw [image_sdiff mv_inj, mv_image]
  refine ⟨mv z, e ▸ mem_image_of_mem _ hz, ?_⟩
  rw [← e]
  exact mvH.image_connectedComponentIn hz

theorem mv_chart : ChordChart mv half (pt 0) (realPt (-1)) := by
  refine ⟨⟨⟨N1_2.isRegion_half, N1_2.isRegion_half, ⟨fun z hz => mv_half.2 hz, mv_inj.injOn, mv_image.ge⟩, mv_cont.continuousOn, fun z hz _ => ?_⟩,
    mv_cont.continuousOn⟩, mv_zero, mv_pole⟩
  exact (N33_1FinBd.mob_target neg_one_ne).hol z (S13C0.pt_mem.1 hz)

end CriticalFK.P431
