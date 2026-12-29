import CriticalFK.P468PlanCore
import IGBlueprint.Lib.N27_5FinRegion

/-! A component is never cut off strictly inside a loop tour, so at its birth the full path is
at the trunk point of the current clock value. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P764
open S44 P468
open S05 hiding D
open P212

/-- On an open tour the path draws a fresh simple arc attached at one point: it separates nothing. -/
theorem born_not_inTour {d : MarkedD} {ψ : HField} {g : Geometry} {C : Set ℂ} {S : ℝ≥0}
    (hd : P112.Marks d) (hgen : P106.Gen g) (hG : IsTour ψ g) (hdom : LoopDomains ψ)
    (hdis : DisjointRings ψ) (B : Born d g C S) : ¬ InTour g S := by
  rintro ⟨j, a, b, hj, haS, hSb⟩
  obtain ⟨n, hn, hh⟩ := hG.tours j a b hj
  obtain ⟨hloop, hpast, hrim⟩ := parent_tour hd hG hdis hj hn hh
  have hcont := P103.parentTrace_continuous d hgen.tame
  have hin : parentTrace d g '' Icc a b ⊆ IGBlueprint.D := by
    rw [hrim, ← (parent_loop_domain hd hdom hn.1).2.2.2]
    exact frontier_subset_closure.trans (parent_loop_domain hd hdom hn.1).2.2.1
  obtain ⟨u, hau, huS⟩ := exists_between haS
  obtain ⟨q, hSq, hqb⟩ := exists_between hSb
  set K := parentTrace d g '' Icc u S with hK
  have hKD : K ⊆ IGBlueprint.D :=
    (image_mono (Icc_subset_Icc hau.le hSb.le)).trans hin
  have hKc : IsCompact K := isCompact_Icc.image hcont
  let α : ℝ → ℂ := fun t => parentTrace d g t.toNNReal
  have hco : (a : ℝ) < u := hau
  have hKe : K = α '' Icc (u : ℝ) S := by
    rw [hK]
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ⟨ht.1, ht.2⟩, by simp [α]⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t.toNNReal, ⟨?_, ?_⟩, rfl⟩
      · exact NNReal.le_toNNReal_of_coe_le ht.1
      · exact Real.toNNReal_le_iff_le_coe.2 ht.2
  have hKcompl : IsPreconnected Kᶜ := by
    rw [hKe]
    refine IGBlueprint.Lib.N27_5Fin.compl_arc (p := a) (q := q) hco
      (show (u : ℝ) ≤ S from huS.le) (show (S : ℝ) < q from hSq)
      (hcont.comp continuous_real_toNNReal).continuousOn ?_
    intro s hs t ht he
    have hs0 : 0 ≤ s := a.coe_nonneg.trans hs.1
    have ht0 : 0 ≤ t := a.coe_nonneg.trans ht.1
    have hm : ∀ r : ℝ, r ∈ Icc (a : ℝ) q → r.toNNReal ∈ Ico a b := fun r hr =>
      ⟨NNReal.le_toNNReal_of_coe_le hr.1, (Real.toNNReal_le_iff_le_coe.2 hr.2).trans_lt hqb⟩
    have h := hloop.2.2 (hm s hs) (hm t ht) he
    rw [← Real.coe_toNNReal s hs0, ← Real.coe_toNNReal t ht0, h]
  have hint : IsPreconnected ((sphere (0 : ℂ) 1 ∪ parentTrace d g '' Icc 0 u) ∩ K) := by
    refine Set.Subsingleton.isPreconnected ?_
    have key : ∀ x ∈ (sphere (0 : ℂ) 1 ∪ parentTrace d g '' Icc 0 u) ∩ K,
        x = parentTrace d g u := by
      rintro x ⟨hx | ⟨t, ht, rfl⟩, hxK⟩
      · have h1 := mem_ball_zero_iff.1 (hKD hxK)
        have h2 := mem_sphere_zero_iff_norm.1 hx
        linarith
      · obtain ⟨r, hr, he⟩ := hxK
        rcases le_or_gt t a with hta | hta
        · exact (disjoint_left.1 hpast ⟨r, ⟨hau.trans_le hr.1, hr.2.trans_lt hSb⟩, rfl⟩
            ⟨t, ⟨zero_le, hta⟩, he.symm⟩).elim
        · have htr : r = t := hloop.2.2 ⟨hau.le.trans hr.1, hr.2.trans_lt hSb⟩
            ⟨hta.le, (ht.2.trans_lt huS).trans hSb⟩ he
          rw [le_antisymm ht.2 (htr ▸ hr.1)]
    exact fun x hx y hy => (key x hx).trans (key y hy).symm
  have hy : d.2 ∉ K := by
    intro h
    have h1 := mem_ball_zero_iff.1 (hKD h)
    rw [hd.2.1] at h1
    exact lt_irrefl _ h1
  have hCK := no_split hd hgen B huS hKc hKcompl subset_rfl hint hy
  exact (P112.comp_sub B.comp B.probe).2
    (image_mono (Icc_subset_Icc_left zero_le) (hCK B.probe))

/-- The full path at a birth is the trunk point of the clock. -/
theorem born_trunk {d : MarkedD} {ψ : HField} {g : Geometry} {C : Set ℂ} {S : ℝ≥0}
    (hd : P112.Marks d) (hgen : P106.Gen g) (hG : IsTour ψ g) (hdom : LoopDomains ψ)
    (hdis : DisjointRings ψ) (B : Born d g C S) : g.full S = trunkAt ψ (g.clock S) :=
  (hG.off S (born_not_inTour hd hgen hG hdom hdis B)).1.trans (hG.trunk _)

/-- The parent chart is injective on finite points of the closed half-plane against all its points. -/
theorem parentChart_inj {d : MarkedD} (hd : P112.Marks d) {z : ℂ} (hz : 0 ≤ z.im) {w : Sph}
    (hw : w ∈ closure half) (hwp : w ≠ pole) (he : pt (P114.Ma d z) = parentChart d w) :
    pt z = w := by
  obtain ⟨y, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hwp
  have hy : 0 ≤ y.im := MoT.S26TR2.im_nonneg hw
  have h1 := P100.parent_pt hd hy
  have h2 : P114.Ma d z = P114.Ma d y := OnePoint.coe_injective (he.trans h1)
  rw [P114.ma_inj hd hz hy h2]
  rfl

end CriticalFK.P764
