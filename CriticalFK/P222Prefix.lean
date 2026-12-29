import CriticalFK.P222Markers
import IGBlueprint.Lib.N1_1LiftCut

noncomputable section
open Set Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P222

theorem firstTime_run {c : Curve} (hc : c.Simple) {u : ℝ}
    (hu : u ∈ unitInterval) : c.firstTime {c.run u} = u := by
  unfold Curve.firstTime
  have hs : {t ∈ unitInterval | c.run t ∈ ({c.run u} : Set Sph)} = {u} := by
    ext t
    simp only [mem_setOf_eq, mem_singleton_iff]
    constructor
    · rintro ⟨ht, he⟩; exact hc ht hu he
    · rintro rfl; exact ⟨hu, rfl⟩
  rw [hs, csInf_pair]
  exact inf_eq_right.2 hu.2

theorem common_prefix_eq {c d : Curve} (hc : c.Simple) (hd : d.Simple)
    (hcd : S10.MeetsOnlyOnCommonPrefix c d) {r q : ℝ}
    (hr : r ∈ unitInterval) (hq : q ∈ unitInterval)
    (he : c.run r = d.run q) : c.part 0 r = d.part 0 q := by
  have h := hcd (c.run r) ⟨mem_image_of_mem _ hr, he ▸ mem_image_of_mem _ hq⟩
  unfold Curve.between Curve.start at h
  rw [firstTime_run hc ⟨le_rfl, zero_le_one⟩,
    firstTime_run hc hr, firstTime_run hd ⟨le_rfl, zero_le_one⟩,
    he, firstTime_run hd hq] at h
  exact h

theorem prefix_part (c : Curve) {r a b : ℝ} (hr : r ∈ unitInterval)
    (ha : a ∈ unitInterval) (hb : b ∈ unitInterval) :
    (c.part 0 r).part a b = c.part (r * a) (r * b) := by
  refine IGBlueprint.Lib.N1_2.ofFun_congr fun s hs => ?_
  have h : a + (b-a)*s ∈ unitInterval := by
    constructor
    · nlinarith [mul_nonneg hs.1 hb.1, mul_nonneg (sub_nonneg.mpr hs.2) ha.1]
    · nlinarith [mul_le_mul_of_nonneg_left hb.2 hs.1,
        mul_le_mul_of_nonneg_left ha.2 (sub_nonneg.mpr hs.2)]
  rw [IGBlueprint.Lib.N1_1.part_run c hr h]
  congr 1
  ring

/-- A directed marker on a shared prefix is traversed in the corresponding
strict time interval of either branch. -/
theorem transfer_marker {c d a : Curve} {r q s t : ℝ}
    (hr : r ∈ unitInterval) (hq : q ∈ unitInterval) (hr0 : 0 < r) (hq0 : 0 < q)
    (he : c.part 0 r = d.part 0 q) (hs : 0 ≤ s) (hsr : s < r) (hrt : r ≤ t)
    (hm : S11.Traverses d a (q * (s/r)) q) : S11.Traverses c a s t := by
  obtain ⟨u, v, hsu, huv, hvq, hpart⟩ := hm
  have hu0 : 0 ≤ u := (mul_nonneg hq.1 (div_nonneg hs hr.1)).trans hsu.le
  have hv0 : 0 ≤ v := hu0.trans huv.le
  have hu : u/q ∈ unitInterval :=
    ⟨div_nonneg hu0 hq.1, (div_le_one hq0).mpr (huv.trans hvq).le⟩
  have hv : v/q ∈ unitInterval :=
    ⟨div_nonneg hv0 hq.1, (div_le_one hq0).mpr hvq.le⟩
  refine ⟨r*(u/q), r*(v/q), ?_, mul_lt_mul_of_pos_left
    ((div_lt_div_iff_of_pos_right hq0).mpr huv) hr0, ?_, ?_⟩
  · have h : s/r < u/q := (lt_div_iff₀ hq0).mpr (by simpa [mul_comm] using hsu)
    have h' := mul_lt_mul_of_pos_left h hr0
    simpa [mul_div_cancel₀ _ hr0.ne', mul_comm, mul_left_comm, mul_assoc] using h'
  · exact (mul_lt_of_lt_one_right hr0 ((div_lt_one hq0).mpr hvq)).trans_le hrt
  · rw [← prefix_part c hr hu hv, he, prefix_part d hq hu hv,
      mul_div_cancel₀ _ hq0.ne', mul_div_cancel₀ _ hq0.ne', hpart]

/-- One common contact after the initial endpoint is enough to transfer a
finite list of markers from the carrier branch. -/
theorem markers_before_common_hit {A B : Set Sph} {c d : Curve}
    (hc : c.Simple) (hd : d.Simple) (hstart : c.start = d.start)
    (hcd : S10.MeetsOnlyOnCommonPrefix c d) {M : List Curve}
    (hM : ∀ s t, 0 ≤ s → s < t → t ≤ 1 →
      ((d.run s ∈ A ∧ d.run t ∈ B) ∨ (d.run t ∈ A ∧ d.run s ∈ B)) →
      ∃ a ∈ M, S11.Traverses d a s t)
    {s r t : ℝ} (hs : 0 ≤ s) (hsr : s < r) (hrt : r < t) (ht : t ≤ 1)
    (hsA : c.run s ∈ A) (hrB : c.run r ∈ B) (hhit : c.run r ∈ d.trace) :
    ∃ a ∈ M, S11.Traverses c a s t := by
  obtain ⟨q, hq, he⟩ := hhit
  have hr : r ∈ unitInterval := ⟨hs.trans hsr.le, hrt.le.trans ht⟩
  have hr0 : 0 < r := hs.trans_lt hsr
  have hq0 : 0 < q := by
    refine lt_of_le_of_ne hq.1 ?_
    intro h
    have hc0 : c.run r = c.run 0 := by
      rw [← he, ← h]
      exact hstart.symm
    exact hr0.ne' (hc hr ⟨le_rfl, zero_le_one⟩ hc0)
  have hp := common_prefix_eq hc hd hcd hr hq he.symm
  have hsrI : s/r ∈ unitInterval :=
    ⟨div_nonneg hs hr.1, (div_le_one hr0).mpr hsr.le⟩
  have hpos : 0 ≤ q*(s/r) := mul_nonneg hq.1 hsrI.1
  have hlt : q*(s/r) < q := mul_lt_of_lt_one_right hq0 ((div_lt_one hr0).mpr hsr)
  have hs' : d.run (q*(s/r)) = c.run s := by
    rw [← IGBlueprint.Lib.N1_1.part_run d hq hsrI, ← hp,
      IGBlueprint.Lib.N1_1.part_run c hr hsrI, mul_div_cancel₀ _ hr0.ne']
  obtain ⟨a, ha, hma⟩ := hM _ q hpos hlt hq.2 (Or.inl ⟨hs' ▸ hsA, he ▸ hrB⟩)
  exact ⟨a, ha, transfer_marker hr hq hr0 hq0 hp hs hsr hrt.le hma⟩

#print axioms common_prefix_eq
#print axioms transfer_marker
#print axioms markers_before_common_hit
end CriticalFK.P222
