import CriticalFK.P1279Disk

/-! P1279: what passes from the disks to the sphere, on the views in one ball; the disks have it. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1279
open S10 P38 P203 P1065 P1167 P1205 Lib.N25_2

/-- What is passed to the sphere. -/
structure ViewFresh (χ : ℕ → Window → PlaneTest) (n : ℕ) (φ : PlaneTest) (P : Measure (View n)) :
    Prop where
  lim : ∀ᵐ z ∂P, ∃ l, Tendsto (fun k => vL n z (cutT (asTest (fieldBall n) φ) (χ k (inner z.2))))
    atTop (𝓝 l)
  first : Same (vRec χ n) P (vF χ n φ) fun z => clip (gB φ z.2)
  layer : Same (vRecL χ n) P (vF χ n φ) fun z => clip (gC φ z.2 (vLay n z))

theorem measurable_limB (n : ℕ) (φ : PlaneTest) : Measurable fun z : View n => clip (gB φ z.2) :=
  measurable_clip.comp ((measurable_gB φ).comp measurable_snd)

theorem measurable_limC (hF : S43.U6_1a) (n : ℕ) (φ : PlaneTest) :
    Measurable fun z : View n => clip (gC φ z.2 (vLay n z)) := by
  have h1 : Measurable fun z : View n => (z.2, vLay n z) :=
    measurable_snd.prodMk (measurable_vLay hF n)
  have h2 : Measurable fun q : S10.Wall × Layer => clip (gC φ q.1 q.2) :=
    measurable_clip.comp (measurable_gC φ)
  intro E hE
  exact h1 (h2 hE)

theorem measurableSet_lim {χ : ℕ → Window → PlaneTest} (hχ : IsCut χ) (n : ℕ) (φ : PlaneTest) :
    MeasurableSet {z : View n | ∃ l, Tendsto
      (fun k => vL n z (cutT (asTest (fieldBall n) φ) (χ k (inner z.2)))) atTop (𝓝 l)} := by
  have hO : Measurable fun z : View n => inner z.2 := measurable_inner.comp measurable_snd
  have h (k : ℕ) : Measurable fun z : View n =>
      vL n z (cutT (asTest (fieldBall n) φ) (χ k (inner z.2))) :=
    measurable_cutoffU hχ hO (measurable_vL n) (asTest (fieldBall n) φ) k
  exact measurableSet_exists_tendsto h

/-- A recorded event may be cut off. -/
theorem Same.cut {X : Type} {ℰ : MeasurableSpace X} [mX : MeasurableSpace X] {M : Measure X}
    {f g : X → ℂ} (h : Same ℰ M f g) {B : Set X} (hB : MeasurableSet[ℰ] B)
    (hB' : MeasurableSet[mX] B) : Same ℰ (M.restrict B) f g := fun E hm => by
  rw [Measure.restrict_restrict' hB']
  exact h _ (hm.inter hB)

/-- One slot. -/
theorem slot_fresh (hF : S43.U6_1a) {χ : ℕ → Window → PlaneTest} (hχ : IsCut χ) (hD : DiskFresh χ)
    {R n : ℕ} {B : Set S10.Wall} (hn : n ≤ R) (hB : MeasurableSet B) (hBn : B ⊆ seen n)
    {φ : PlaneTest} (hφ : tsupport φ ⊆ points (fieldBall n)) (e : Bool) (j : ℕ) :
    ViewFresh χ n φ ((slotM R B e j).map (slotV R n e j)) := by
  have hv := measurable_slotV hF hn e j
  have hVU := fieldBall_mono hn
  obtain ⟨hs, hb⟩ := slot_shows hF hn hB hBn e j
  have hφR : ⇑(asTest (fieldBall R) φ) = ⇑φ := Lib.N2_3.coe_asTest φ (hφ.trans hVU)
  have hP := P201.gff_prob (fieldBall_boundedDisk R).2 (diskBoundary false e)
  have hI : IsFresh χ
      (fun h => selectedWall (signedDiskSystem (fieldBall R) (diskBoundary false e) h) j)
      (fun h => normal (fieldBall R)
        (selectedWall (signedDiskSystem (fieldBall R) (diskBoundary false e) h) j) h)
      (fun h => wallCounting (signedDiskSystem (fieldBall R) (diskBoundary false e) h))
      ((gffLaw (fieldBall R) fun _ => diskBoundary false e).restrict
        {h | (signedDiskSystem (fieldBall R) (diskBoundary false e) h j).isSome}) :=
    hD (fieldBall R) (fieldBall_boundedDisk R) _ j
  have hm := measurableSet_slotB (R := R) hF hB e j
  refine ⟨?_, ?_, ?_⟩
  · refine (ae_map_iff hv.aemeasurable (measurableSet_lim hχ n φ)).2 ?_
    have h5 : ∀ᵐ h ∂slotM R B e j, _ := ae_restrict_of_ae (hI.lim (asTest (fieldBall R) φ))
    filter_upwards [hs, h5] with h ⟨h1, _, _, h4, _⟩ h5
    refine ⟨_, h5.congr fun k => ?_⟩
    rw [h1, h4, cut_restrict hVU, asTest_asTest hφ]
  · refine Same.map (vRec_le hχ n) hv (measurable_vF hχ n φ) (measurable_limB n φ) ?_
      (hs.rec_le hVU)
    refine Same.congr ?_ (hs.vF hVU χ hφ) (hs.gB hb φ)
    refine Same.cut (fun E hE => ?_) ?_ hm
    · have h1 := hI.first E hE (measure_lt_top _ _) (asTest (fieldBall R) φ)
      rw [hφR] at h1
      exact h1
    · exact (le_sup_left.trans le_sup_left : _ ≤ extRecord χ _ _ _) _ ⟨B, hB, rfl⟩
  · refine Same.map (vRecL_le hF hχ n) hv (measurable_vF hχ n φ) (measurable_limC hF n φ) ?_
      (hs.recL_le hVU)
    refine Same.congr ?_ (hs.vF hVU χ hφ) (hs.gC hVU hb φ)
    refine Same.cut (fun E hE => ?_) ?_ hm
    · have h1 := hI.layer E hE (measure_lt_top _ _) (asTest (fieldBall R) φ)
      rw [hφR] at h1
      exact h1
    · exact ((le_sup_left.trans le_sup_left).trans le_sup_left : _ ≤ layerRecord χ _ _ _) _
        ⟨B, hB, rfl⟩

/-- **The disks.** -/
theorem disk_fresh (hF : S43.U6_1a) {χ : ℕ → Window → PlaneTest} (hχ : IsCut χ) (hD : DiskFresh χ)
    {R n : ℕ} {B : Set S10.Wall} (hn : n ≤ R) (hB : MeasurableSet B) (hBn : B ⊆ seen n)
    [hfin : IsFiniteMeasure (dCamp R B)] {φ : PlaneTest}
    (hφ : tsupport φ ⊆ points (fieldBall n)) :
    ViewFresh χ n φ ((dCamp R B).map (viewOf n (dRho R n))) := by
  have hs (e : Bool) (j : ℕ) := slot_fresh hF hχ hD hn hB hBn hφ e j
  have hfm : IsFiniteMeasure ((dCamp R B).map (viewOf n (dRho R n))) := inferInstance
  have hi {f : View n → ℂ} (hf : Measurable f) (h1 : ∀ z, ‖f z‖ ≤ 1) :
      Integrable f ((dCamp R B).map (viewOf n (dRho R n))) :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ h1)
  have i1 := hi (measurable_vF hχ n φ) (norm_vF χ n φ)
  have i2 := hi (measurable_limB n φ) fun z => norm_clip _
  have i3 := hi (measurable_limC hF n φ) fun z => norm_clip _
  rw [dCamp_map hF hn hB] at i1 i2 i3 ⊢
  have hle (j : ℕ) := Measure.le_sum (fun j : ℕ =>
      (1 / 2 : ℝ≥0∞) • (slotM R B false j).map (slotV R n false j) +
      (1 / 2 : ℝ≥0∞) • (slotM R B true j).map (slotV R n true j)) j
  refine ⟨Measure.ae_sum_iff.2 fun j => ae_add_measure_iff.2
    ⟨Measure.ae_smul_measure (hs false j).lim _, Measure.ae_smul_measure (hs true j).lim _⟩,
    Same.sum (vRec_le hχ n) (fun j => ?_) i1 i2, Same.sum (vRecL_le hF hχ n) (fun j => ?_) i1 i3⟩
  · have k1 := integrable_add_measure.1 (i1.mono_measure (hle j))
    have k2 := integrable_add_measure.1 (i2.mono_measure (hle j))
    exact ((hs false j).first.smul _).add ((hs true j).first.smul _) k1.1 k1.2 k2.1 k2.2
  · have k1 := integrable_add_measure.1 (i1.mono_measure (hle j))
    have k2 := integrable_add_measure.1 (i3.mono_measure (hle j))
    exact ((hs false j).layer.smul _).add ((hs true j).layer.smul _) k1.1 k1.2 k2.1 k2.2

/-- **The limit.** -/
theorem viewFresh_limit (hF : S43.U6_1a) {χ : ℕ → Window → PlaneTest} (hχ : IsCut χ) {n : ℕ}
    {φ : PlaneTest} {P : ℕ → Measure (View n)} {M : Measure (View n)}
    [∀ R, IsFiniteMeasure (P R)] [IsFiniteMeasure M]
    (hlim : Tendsto (fun R => tv (P R) M) atTop (𝓝 0)) (h : ∀ᶠ R in atTop, ViewFresh χ n φ (P R)) :
    ViewFresh χ n φ M where
  lim := P1085.ae_of_tv P M hlim (h.mono fun _ hR => hR.lim)
  first := Same.limit (vRec_le hχ n) hlim (measurable_vF hχ n φ) (measurable_limB n φ)
    (norm_vF χ n φ) (fun _ => norm_clip _) (h.mono fun _ hR => hR.first)
  layer := Same.limit (vRecL_le hF hχ n) hlim (measurable_vF hχ n φ) (measurable_limC hF n φ)
    (norm_vF χ n φ) (fun _ => norm_clip _) (h.mono fun _ hR => hR.layer)

end CriticalFK.P1279
