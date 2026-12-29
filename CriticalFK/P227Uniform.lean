import CriticalFK.P227UniformHit

/-! Lemma 6.12 for infinitely many fans (pp. 101–102): one finite list of directed
markers, chosen in the reference fan, for the passages of ALL fans with the same common
part. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Classical
namespace CriticalFK.P227
open P222

variable {U : Window} {x : Sph} {p : ℕ → Curve} {V A' : Set Sph}

/-- A connected piece of the open fan trace lies in one crosscut. -/
theorem piece_in (h : S11.GeometricFan U x p) {S : Set Sph} (hS : IsPreconnected S)
    (hST : ∀ z ∈ S, z ∈ onSphere U ∧ ∃ g ∈ S10.fanExcursions U p, z ∈ g.openTrace)
    {g : Curve} (hg : g ∈ S10.fanExcursions U p) {z : Sph} (hz : z ∈ S) (hzg : z ∈ g.openTrace) :
    S ⊆ g.openTrace := by
  have hcg := h.2.2.1.1 g hg
  have hcl : ∀ g : Curve, IsClosed g.trace := fun g =>
    (isCompact_Icc.image (continuous_run g)).isClosed
  have near : ∀ w ∈ g.openTrace, ∃ N, IsOpen N ∧ w ∈ N ∧
      ∀ y ∈ N, (∃ g ∈ S10.fanExcursions U p, y ∈ g.openTrace) → y ∈ g.openTrace := by
    intro w hw
    have hwU := hcg.2.1 hw
    obtain ⟨K, hK, hwK, hKU⟩ := exists_compact_subset (open_of_fan h) hwU
    obtain ⟨F, hF, hfin, hh⟩ := core_points h hK hKU
    let C : Set Sph := ⋃ g' ∈ {g' ∈ F | g'.trace ≠ g.trace}, g'.trace
    have hC : IsClosed C := (hfin.subset (sep_subset _ _)).isClosed_biUnion fun g' _ => hcl g'
    refine ⟨interior K ∩ Cᶜ, isOpen_interior.inter hC.isOpen_compl, ⟨hwK, fun hwC => ?_⟩, ?_⟩
    · obtain ⟨g', hg', hwg'⟩ := mem_iUnion₂.1 hwC
      have hg'F := hF hg'.1
      exact Set.disjoint_left.1 ((h.2.2.1.2.1 g' hg'F g hg).resolve_left hg'.2)
        (mem_open h hg'F hwg' hwU) hw
    · rintro y ⟨hyK, hyC⟩ hy
      have hyK' := interior_subset hyK
      obtain ⟨g', hg', hyg'⟩ := hh y hyK' hy
      have ht : g'.trace = g.trace := by
        by_contra hne
        exact hyC (mem_iUnion₂.2 ⟨g', ⟨hg', hne⟩, image_mono Ioo_subset_Icc_self hyg'⟩)
      exact mem_open h hg (ht ▸ image_mono Ioo_subset_Icc_self hyg') (hKU hyK')
  choose! N hNo hNm hN using near
  have hu : IsOpen (⋃ w ∈ g.openTrace, N w) := isOpen_biUnion hNo
  rcases isPreconnected_iff_subset_of_disjoint.1 hS _ _ hu (hcl g).isOpen_compl
    (fun y hy => by
      by_cases hyg : y ∈ g.trace
      · have := mem_open h hg hyg (hST y hy).1
        exact Or.inl (mem_iUnion₂.2 ⟨y, this, hNm y this⟩)
      · exact Or.inr hyg)
    (eq_empty_of_forall_notMem fun y ⟨hy, h1, h2⟩ => by
      obtain ⟨w, hw, hyw⟩ := mem_iUnion₂.1 h1
      exact h2 (image_mono Ioo_subset_Icc_self (hN w hw y hyw (hST y hy).2))) with h1 | h1
  · intro y hy
    obtain ⟨w, hw, hyw⟩ := mem_iUnion₂.1 (h1 hy)
    exact hN w hw y hyw (hST y hy).2
  · exact absurd (image_mono Ioo_subset_Icc_self hzg) (h1 hz)

/-- A time piece of a foreign passage inside U runs along one crosscut. -/
theorem along (h : S11.GeometricFan U x p) {c : Curve} (hc : Foreign U p V A' c) {g : Curve}
    (hg : g ∈ S10.fanExcursions U p) {T : Set ℝ} (hT : IsPreconnected T) (hTI : T ⊆ unitInterval)
    (hU : ∀ w ∈ T, c.run w ∈ onSphere U) {r : ℝ} (hr : r ∈ T) (hrg : c.run r ∈ g.openTrace) :
    c.run '' closure T ⊆ g.trace := by
  have h1 : c.run '' T ⊆ g.openTrace :=
    piece_in h (hT.image _ (continuous_run c).continuousOn)
      (by rintro _ ⟨w, hw, rfl⟩; exact ⟨hU w hw, hc.on w (hTI hw) (hU w hw)⟩) hg
      (mem_image_of_mem _ hr) hrg
  refine (image_closure_subset_closure_image (continuous_run c)).trans ?_
  exact closure_minimal (h1.trans (image_mono Ioo_subset_Icc_self))
    (isCompact_Icc.image (continuous_run g)).isClosed

/-- **One finite marker list for the passages of infinitely many fans.** -/
theorem uniform_markers (h : S11.GeometricFan U x p) (hV : IsOpen V) (hA' : IsClosed A')
    (hAV : A' ⊆ V) {A B : Set Sph} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) :
    ∃ M : List Curve, (∀ a ∈ M, S11.IsInteriorMarker (onSphere U) a) ∧
      ∀ c, Foreign U p V A' c → ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → c.run s ∈ A → c.run t ∈ B →
        ∃ a ∈ M, S11.Traverses c a s t := by
  have hO := open_of_fan h
  obtain ⟨f, hfA, hfB, -⟩ := exists_continuous_zero_one_of_isClosed hA hB hAB
  let C : ℝ → Set Sph := fun k => {y | f y = k}
  have hC : ∀ k, IsClosed (C k) := fun k => isClosed_eq f.continuous continuous_const
  have d0 : Disjoint A (C (1 / 3)) := Set.disjoint_left.2 fun y hy hc => by
    have h1 : f y = 0 := hfA hy
    have h2 : f y = 1 / 3 := hc
    norm_num [h1] at h2
  have d1 : Disjoint (C (1 / 3)) (C (2 / 3)) := Set.disjoint_left.2 fun y hy hc => by
    have h1 : f y = 1 / 3 := hy
    have h2 : f y = 2 / 3 := hc
    norm_num [h1] at h2
  have d2 : Disjoint (C (2 / 3)) B := Set.disjoint_left.2 fun y hc hy => by
    have h1 : f y = 1 := hfB hy
    have h2 : f y = 2 / 3 := hc
    norm_num [h1] at h2
  obtain ⟨F, hF, hfin, hhit⟩ := passages_met h hV hA' hAV (hC (1 / 3)) (hC (2 / 3)) d1
  have hgi : ∀ g ∈ S10.fanExcursions U p, ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 →
      ∃ r ∈ Ioo s t, g.run r ∈ onSphere U := fun g hg s t hs hst ht =>
    ⟨(s + t) / 2, ⟨by linarith, by linarith⟩, (h.2.2.1.1 g hg).2.1
      (mem_image_of_mem _ ⟨by linarith, by linarith⟩)⟩
  choose! M₁ hM₁ ht₁ using fun g (hg : g ∈ S10.fanExcursions U p) =>
    arc_markers hO hA (hC (1 / 3)) d0 (h.2.2.1.1 g hg).1 (hgi g hg)
  choose! M₂ hM₂ ht₂ using fun g (hg : g ∈ S10.fanExcursions U p) =>
    arc_markers hO (hC (2 / 3)) hB d2 (h.2.2.1.1 g hg).1 (hgi g hg)
  choose! M₃ hM₃ ht₃ using fun g (hg : g ∈ S10.fanExcursions U p) =>
    whole_marker hO (h.2.2.1.1 g hg)
  have mem : ∀ {g a}, g ∈ F → (a ∈ M₁ g ∨ a ∈ M₂ g ∨ a ∈ M₃ g) →
      a ∈ hfin.toFinset.toList.flatMap fun g => M₁ g ++ (M₂ g ++ M₃ g) := fun hg ha =>
    List.mem_flatMap.2 ⟨_, Finset.mem_toList.2 (hfin.mem_toFinset.2 hg), by simpa using ha⟩
  refine ⟨hfin.toFinset.toList.flatMap fun g => M₁ g ++ (M₂ g ++ M₃ g), ?_, ?_⟩
  · intro a ha
    obtain ⟨g, hg, hga⟩ := List.mem_flatMap.1 ha
    have hg' := hF (hfin.mem_toFinset.1 (Finset.mem_toList.1 hg))
    simp only [List.mem_append] at hga
    rcases hga with hga | hga | hga
    exacts [hM₁ g hg' a hga, hM₂ g hg' a hga, hM₃ g hg' a hga]
  intro c hc s t hs hst ht hsA htB
  have hcont : Continuous fun r => f (c.run r) := f.continuous.comp (continuous_run _)
  have hsf : f (c.run s) = 0 := hfA hsA
  have htf : f (c.run t) = 1 := hfB htB
  obtain ⟨q₁, hq₁, e₁⟩ := intermediate_value_Ioo hst.le hcont.continuousOn
    (show (1 / 3 : ℝ) ∈ Ioo _ _ by simp only [hsf, htf]; constructor <;> norm_num)
  have e₁' : f (c.run q₁) = 1 / 3 := e₁
  obtain ⟨q₂, hq₂, e₂⟩ := intermediate_value_Ioo hq₁.2.le hcont.continuousOn
    (show (2 / 3 : ℝ) ∈ Ioo _ _ by simp only [e₁', htf]; constructor <;> norm_num)
  have hq0 : 0 ≤ q₁ := hs.trans hq₁.1.le
  obtain ⟨r, hr, g, hg, hrg⟩ := hhit c hc q₁ q₂ hq0 hq₂.1 (hq₂.2.le.trans ht) (Or.inl ⟨e₁, e₂⟩)
  have hg' := hF hg
  have hrU := (h.2.2.1.1 g hg').2.1 hrg
  have hsr : s < r := hq₁.1.trans hr.1
  have hrt : r < t := hr.2.trans hq₂.2
  by_cases hL : ∀ w ∈ Ioc s r, c.run w ∈ onSphere U
  · have h1 := along h hc hg' isPreconnected_Ioc
      (fun w hw => ⟨hs.trans hw.1.le, hw.2.trans (hrt.le.trans ht)⟩) hL ⟨hsr, le_rfl⟩ hrg
    rw [closure_Ioc hsr.ne] at h1
    obtain ⟨a, ha, hat⟩ := ht₁ g hg' c s q₁ hc.simple hs hq₁.1 (hq₁.2.le.trans ht)
      ((image_mono (Icc_subset_Icc_right hr.1.le)).trans h1) hsA e₁
    exact ⟨a, mem hg (Or.inl ha), traverses_mono le_rfl hq₁.2.le hat⟩
  by_cases hR : ∀ w ∈ Ico r t, c.run w ∈ onSphere U
  · have h1 := along h hc hg' isPreconnected_Ico
      (fun w hw => ⟨hs.trans (hsr.le.trans hw.1), hw.2.le.trans ht⟩) hR ⟨le_rfl, hrt⟩ hrg
    rw [closure_Ico hrt.ne] at h1
    obtain ⟨a, ha, hat⟩ := ht₂ g hg' c q₂ t hc.simple (hq0.trans hq₂.1.le) hq₂.2 ht
      ((image_mono (Icc_subset_Icc_left hr.2.le)).trans h1) e₂ htB
    exact ⟨a, mem hg (Or.inr (Or.inl ha)), traverses_mono (hq₁.1.le.trans hq₂.1.le) le_rfl hat⟩
  push Not at hL hR
  obtain ⟨w₁, hw₁, hn₁⟩ := hL
  obtain ⟨w₂, hw₂, hn₂⟩ := hR
  have hcl : IsClosed (c.run ⁻¹' (onSphere U)ᶜ) := hO.isClosed_compl.preimage (continuous_run c)
  obtain ⟨u, ⟨hu, huU⟩, hmax⟩ := (isCompact_Icc.inter_right hcl :
    IsCompact (Icc w₁ r ∩ _)).exists_isGreatest ⟨w₁, ⟨le_rfl, hw₁.2⟩, hn₁⟩
  obtain ⟨v, ⟨hv, hvU⟩, hmin⟩ := (isCompact_Icc.inter_right hcl :
    IsCompact (Icc r w₂ ∩ _)).exists_isLeast ⟨w₂, ⟨hw₂.1, le_rfl⟩, hn₂⟩
  have hur : u < r := lt_of_le_of_ne hu.2 (by rintro rfl; exact huU hrU)
  have hrv : r < v := lt_of_le_of_ne hv.1 (by rintro rfl; exact hvU hrU)
  have hsu : s < u := hw₁.1.trans_le hu.1
  have hvt : v < t := hv.2.trans_lt hw₂.2
  have hin : ∀ w ∈ Ioo u v, c.run w ∈ onSphere U := by
    intro w hw
    by_contra hn
    rcases le_total w r with hwr | hwr
    · exact not_lt.2 (hmax ⟨⟨hu.1.trans hw.1.le, hwr⟩, hn⟩) hw.1
    · exact not_lt.2 (hmin ⟨⟨hwr, hw.2.le.trans hv.2⟩, hn⟩) hw.2
  have hu0 : 0 ≤ u := hs.trans hsu.le
  have hv1 : v ≤ 1 := hvt.le.trans ht
  have huv := hur.trans hrv
  have h1 := along h hc hg' isPreconnected_Ioo
    (fun w hw => ⟨hu0.trans hw.1.le, hw.2.le.trans hv1⟩) hin ⟨hur, hrv⟩ hrg
  rw [closure_Ioo huv.ne] at h1
  have fr : ∀ w ∈ unitInterval, c.run w ∉ onSphere U → c.run w ∈ frontier (onSphere U) :=
    fun w hw hn => by rw [hO.frontier_eq]; exact ⟨hc.inside (mem_image_of_mem _ hw), hn⟩
  obtain ⟨a, ha, hat⟩ := ht₃ g hg' c u v hc.simple hu0 huv hv1 h1
    (fr u ⟨hu0, huv.le.trans hv1⟩ huU) (fr v ⟨hu0.trans huv.le, hv1⟩ hvU)
  exact ⟨a, mem hg (Or.inr (Or.inr ha)), traverses_mono hsu.le hvt.le hat⟩

end CriticalFK.P227
#print axioms CriticalFK.P227.uniform_markers
