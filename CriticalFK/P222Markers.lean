import CriticalFK.S11DefsMatching
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N17_2Window

/-! Finite interior markers on a fixed simple curve. No bound on the
number of boundary contacts is used. -/
noncomputable section
open Set Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P222

theorem interior_part {D : Set Sph} (hD : IsOpen D) {c : Curve}
    (hc : c.Simple) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1)
    (hi : ∃ r ∈ Ioo s t, c.run r ∈ D) :
    ∃ u v, s < u ∧ u < v ∧ v < t ∧ S11.IsInteriorMarker D (c.part u v) := by
  obtain ⟨r, hr, hrD⟩ := hi
  have hopen : IsOpen (Ioo s t ∩ c.run ⁻¹' D) :=
    isOpen_Ioo.inter (hD.preimage (IGBlueprint.Lib.N17_2Window.continuous_run c))
  obtain ⟨a, b, ⟨har, hrb⟩, hab⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hopen.mem_nhds ⟨hr, hrD⟩)
  obtain ⟨u, hau, hur⟩ := exists_between har
  obtain ⟨v, hrv, hvb⟩ := exists_between hrb
  have hu : s < u := (hab ⟨hau, hur.trans hrb⟩).1.1
  have hv : v < t := (hab ⟨har.trans hrv, hvb⟩).1.2
  have huv := hur.trans hrv
  have hu0 := hs.trans hu.le
  have hv1 := hv.le.trans ht
  refine ⟨u, v, hu, huv, hv, IGBlueprint.Lib.N4_5B.simple_part hc hu0 huv hv1, ?_, ?_⟩
  · change (c.part u v).trace.Nontrivial
    rw [IGBlueprint.Lib.N15_1.trace_part c hu0 huv.le hv1]
    refine ⟨c.run u, mem_image_of_mem _ (left_mem_Icc.mpr huv.le),
      c.run v, mem_image_of_mem _ (right_mem_Icc.mpr huv.le), ?_⟩
    intro he
    exact huv.ne (hc ⟨hu0, huv.le.trans hv1⟩ ⟨hu0.trans huv.le, hv1⟩ he)
  · rw [IGBlueprint.Lib.N15_1.trace_part c hu0 huv.le hv1]
    rintro _ ⟨w, hw, rfl⟩
    exact (hab ⟨hau.trans_le hw.1, hw.2.trans_lt hvb⟩).2

/-- Compact parameter families with no degenerate interval have a finite
marker cover, provided each interval contains an interior time. -/
theorem markers_of_compact_times {D : Set Sph} (hD : IsOpen D)
    {c : Curve} (hc : c.Simple) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (htimes : ∀ z ∈ K, 0 ≤ z.1 ∧ z.1 < z.2 ∧ z.2 ≤ 1)
    (hinterior : ∀ z ∈ K, ∃ r ∈ Ioo z.1 z.2, c.run r ∈ D) :
    ∃ A : List Curve, (∀ a ∈ A, S11.IsInteriorMarker D a) ∧
      ∀ z ∈ K, ∃ a ∈ A, S11.Traverses c a z.1 z.2 := by
  let J := {w : ℝ × ℝ // w.1 < w.2 ∧ S11.IsInteriorMarker D (c.part w.1 w.2)}
  let V : J → Set (ℝ × ℝ) := fun w => {z | z.1 < w.1.1 ∧ w.1.2 < z.2}
  have hV : ∀ w, IsOpen (V w) := fun w =>
    (isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt continuous_const continuous_snd)
  have hcover : K ⊆ ⋃ w, V w := by
    intro z hz
    obtain ⟨u, v, hu, huv, hv, hm⟩ := interior_part hD hc
      (htimes z hz).1 (htimes z hz).2.1 (htimes z hz).2.2 (hinterior z hz)
    exact mem_iUnion.mpr ⟨⟨(u,v), huv, hm⟩, hu, hv⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover V hV hcover
  refine ⟨F.toList.map (fun w => c.part w.1.1 w.1.2), ?_, ?_⟩
  · intro a ha
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp ha
    exact w.2.2
  · intro z hz
    obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.mp (hF hz)
    refine ⟨c.part w.1.1 w.1.2,
      List.mem_map.mpr ⟨w, Finset.mem_toList.mpr hw, rfl⟩,
      w.1.1, w.1.2, hzw.1, w.2.1, hzw.2, rfl⟩

/-- On one simple curve, all passages between two disjoint closed sets
have a single finite interior marker list. -/
theorem markers_on_one_curve {D A B : Set Sph} (hD : IsOpen D)
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    {c : Curve} (hc : c.Simple)
    (hinterior : ∀ s t, 0 ≤ s → s < t → t ≤ 1 →
      ∃ r ∈ Ioo s t, c.run r ∈ D) :
    ∃ M : List Curve, (∀ a ∈ M, S11.IsInteriorMarker D a) ∧
      ∀ s t, 0 ≤ s → s < t → t ≤ 1 →
        ((c.run s ∈ A ∧ c.run t ∈ B) ∨ (c.run t ∈ A ∧ c.run s ∈ B)) →
        ∃ a ∈ M, S11.Traverses c a s t := by
  let K : Set (ℝ × ℝ) :=
    (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩
    {z | z.1 ≤ z.2} ∩
    {z | (c.run z.1 ∈ A ∧ c.run z.2 ∈ B) ∨
      (c.run z.2 ∈ A ∧ c.run z.1 ∈ B)}
  have hf := IGBlueprint.Lib.N17_2Window.continuous_run c
  have hclosed : IsClosed {z : ℝ × ℝ |
      (c.run z.1 ∈ A ∧ c.run z.2 ∈ B) ∨
      (c.run z.2 ∈ A ∧ c.run z.1 ∈ B)} :=
    ((hA.preimage (hf.comp continuous_fst)).inter
      (hB.preimage (hf.comp continuous_snd))).union
    ((hA.preimage (hf.comp continuous_snd)).inter
      (hB.preimage (hf.comp continuous_fst)))
  have hK : IsCompact K :=
    ((isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le continuous_fst continuous_snd)).inter_right hclosed
  have ht : ∀ z ∈ K, 0 ≤ z.1 ∧ z.1 < z.2 ∧ z.2 ≤ 1 := by
    intro z hz
    refine ⟨hz.1.1.1.1, lt_of_le_of_ne hz.1.2 ?_, hz.1.1.2.2⟩
    intro he
    rcases hz.2 with h | h
    · exact Set.disjoint_left.mp hAB h.1 (he ▸ h.2)
    · exact Set.disjoint_left.mp hAB h.1 (he ▸ h.2)
  obtain ⟨M, hM, hcover⟩ := markers_of_compact_times hD hc hK ht
    (fun z hz => hinterior z.1 z.2 (ht z hz).1 (ht z hz).2.1 (ht z hz).2.2)
  refine ⟨M, hM, ?_⟩
  intro s t hs hst ht1 hab
  exact hcover (s,t) ⟨⟨⟨⟨hs, hst.le.trans ht1⟩,
    ⟨hs.trans hst.le, ht1⟩⟩, hst.le⟩, hab⟩

#print axioms interior_part
#print axioms markers_of_compact_times
#print axioms markers_on_one_curve

end CriticalFK.P222
