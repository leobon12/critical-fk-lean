import CriticalFK.P1279Slot
import CriticalFK.P1279Rec

/-! P1279: freshness on one window of loops passes from the disks to the sphere. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1279
open S10 P38 P203 P1065 P1167 P1205 Lib.N25_2

/-- The view of a sphere sample. -/
abbrev sView (n : ℕ) : PalmSample → View n := viewOf n (localField (fieldBall n))

theorem measurable_sView (n : ℕ) : Measurable (sView n) :=
  measurable_viewOf (measurable_localField (fieldBall n))

theorem sphere_geo {Q : Measure WallSample} (hg : SphereGeometry false Q) :
    ∀ᵐ x ∂wallCampbell Q, x.2.Valid ∧ pole ∉ x.2.loop.trace ∧ ValidSystem false x.1.2 ∧
      ∀ W, Occurs x.1.2 W → pole ∉ W.loop.trace := by
  refine (P208.ae_wallCampbell_iff Q _).2 ?_
  filter_upwards [hg.valid, hg.avoids_pole] with x h1 h2 W hW
  exact ⟨(h1.1 W hW).1, h2 W hW, h1, h2⟩

section Window
variable (hF : S43.U6_1a) {Q : Measure WallSample} (hg : SphereGeometry false Q)
  (hl : LocalDiskLimit false Q) {B : Set S10.Wall} (hB : P1084.DiskWindow false B) {n : ℕ}
  (hBn : B ⊆ seen n)
include hF hg hl hB hBn

/-- The view of the sphere shows the normalized lift: the height is read in the limit. -/
theorem sphere_shows : Shows ((wallCampbell Q).restrict (Prod.snd ⁻¹' B)) (sView n) Prod.snd
    sphereLift fun x => x.1.2 := by
  obtain ⟨f1, f2, hlim⟩ := palm_limit hF hg hl hB hBn
  have hm : MeasurableSet {z : View n | ∃ k, Reads P1223.good n k (z.1.1, z.2)} := by
    have he : {z : View n | ∃ k, Reads P1223.good n k (z.1.1, z.2)} =
        ⋃ k, (fun z : View n => (z.1.1, z.2)) ⁻¹' {x | Reads P1223.good n k x} := by
      ext z; simp
    rw [he]
    exact MeasurableSet.iUnion fun k => (measurable_fst.fst.prodMk measurable_snd)
      (measurableSet_reads P1223.measurable_good n k)
  have hd : ∀ᶠ R in atTop, ∀ᵐ z ∂(dCamp R B).map (viewOf n (dRho R n)),
      ∃ k, Reads P1223.good n k (z.1.1, z.2) := by
    filter_upwards [eventually_ge_atTop n] with R hn
    have hs (e : Bool) (j : ℕ) : ∀ᵐ z ∂(slotM R B e j).map (slotV R n e j),
        ∃ k, Reads P1223.good n k (z.1.1, z.2) := by
      refine (ae_map_iff (measurable_slotV hF hn e j).aemeasurable hm).2 ?_
      have h1 : ∀ᵐ h ∂slotM R B e j, _ := ae_restrict_of_ae (ae_restrict_of_ae (disk_good hF hn e))
      have h2 : ∀ᵐ h ∂slotM R B e j, _ :=
        ae_restrict_of_ae (ae_restrict_mem (measurableSet_slotOn hF e j))
      have h3 : ∀ᵐ h ∂slotM R B e j, _ := ae_restrict_mem (measurableSet_slotB hF hB.measurable e j)
      filter_upwards [h1, h2, h3] with h a1 a2 a3
      exact a1 _ (occurs_selected a2) (hBn a3)
    rw [dCamp_map hF hn hB.measurable]
    exact Measure.ae_sum_iff.2 fun j => ae_add_measure_iff.2
      ⟨Measure.ae_smul_measure (hs false j) _, Measure.ae_smul_measure (hs true j) _⟩
  have h1 := ae_of_ae_map (measurable_sView n).aemeasurable (P1085.ae_of_tv _ _ hlim hd)
  filter_upwards [h1, ae_restrict_of_ae (sphere_geo hg),
    ae_restrict_mem (measurable_snd hB.measurable)] with x a1 ⟨b1, b2, b3, _⟩ c
  exact ⟨rfl, rfl, b3, normal_local le_top (boundedDisk_inner b1 b2) x.1.1.rep _ a1,
    inner_le_ball b1 b2 (hBn c)⟩

theorem sphere_view {χ : ℕ → Window → PlaneTest} (hχ : IsCut χ) (hD : DiskFresh χ)
    {φ : PlaneTest} (hφ : tsupport φ ⊆ points (fieldBall n)) :
    ViewFresh χ n φ (((wallCampbell Q).restrict (Prod.snd ⁻¹' B)).map (sView n)) := by
  obtain ⟨f1, f2, hlim⟩ := palm_limit hF hg hl hB hBn
  exact viewFresh_limit hF hχ hlim ((eventually_ge_atTop n).mono fun R hn =>
    disk_fresh hF hχ hD hn hB.measurable hBn hφ)

end Window

/-- **One window of loops.** -/
theorem window_fresh (hF : S43.U6_1a) {Q : Measure WallSample} (hg : SphereGeometry false Q)
    (hl : LocalDiskLimit false Q) {B : Set S10.Wall} (hB : P1084.DiskWindow false B)
    {χ : ℕ → Window → PlaneTest} (hχ : IsCut χ) (hD : DiskFresh χ) (φ : PlaneTest) :
    (∀ᵐ x ∂(wallCampbell Q).restrict (Prod.snd ⁻¹' B),
      Tendsto (fun k => sphereLift x (cutT φ (χ k (inner x.2)))) atTop
        (𝓝 (inn χ (inner x.2) φ (sphereLift x)))) ∧
    Same (outRec χ) ((wallCampbell Q).restrict (Prod.snd ⁻¹' B))
      (fun x => cis (inn χ (inner x.2) φ (sphereLift x))) (fun x => gB φ x.2) ∧
    Same (layRec χ) ((wallCampbell Q).restrict (Prod.snd ⁻¹' B))
      (fun x => cis (inn χ (inner x.2) φ (sphereLift x))) (fun x => gC φ x.2 (lay x)) := by
  obtain ⟨n₀, hn₀⟩ := hB.bounded
  obtain ⟨n₁, hn₁⟩ := test_support_in_fieldBall φ
  let N := max n₀ n₁
  have hBn {n : ℕ} (h : N ≤ n) : B ⊆ seen n := fun W hW =>
    seen_mono ((le_max_left _ _).trans h) (hn₀ W hW)
  have hφ {n : ℕ} (h : N ≤ n) : tsupport φ ⊆ points (fieldBall n) :=
    hn₁.trans (fieldBall_mono ((le_max_right _ _).trans h))
  obtain ⟨f1, -, -⟩ := palm_limit hF hg hl hB (hBn le_rfl)
  have hgeo := ae_restrict_of_ae (s := Prod.snd ⁻¹' B) (sphere_geo hg)
  have hb : ∀ᵐ x ∂(wallCampbell Q).restrict (Prod.snd ⁻¹' B),
      Bornology.IsBounded (points (inner x.2)) :=
    hgeo.mono fun x hx => (boundedDisk_inner hx.1 hx.2.1).2
  have hp := hgeo.mono fun x hx => hx.2.2.2
  have hs {n : ℕ} (h : N ≤ n) := sphere_shows hF hg hl hB (hBn h)
  have hv {n : ℕ} (h : N ≤ n) := sphere_view hF hg hl hB (hBn h) hχ hD (hφ h)
  have hφt : asTest ⊤ φ = φ := Lib.N2_3.asTest_self (U := ⊤) φ
  have hinn : Measurable fun x : PalmSample => inn χ (inner x.2) φ (sphereLift x) :=
    measurable_inn hχ (measurable_inner.comp measurable_snd) measurable_sphereLift φ
  have hlay := measurable_lay hF
  have i1 : Integrable (fun x : PalmSample => cis (inn χ (inner x.2) φ (sphereLift x)))
      ((wallCampbell Q).restrict (Prod.snd ⁻¹' B)) :=
    Integrable.of_bound (Lib.N27_1Fin.cis_cont.measurable.comp hinn).aestronglyMeasurable 1
      (ae_of_all _ fun x => (Lib.N27_1Fin.norm_cis_one _).le)
  have i2 : Integrable (fun x : PalmSample => gB φ x.2)
      ((wallCampbell Q).restrict (Prod.snd ⁻¹' B)) :=
    Integrable.of_bound ((measurable_gB φ).comp measurable_snd).aestronglyMeasurable 1
      (hb.mono fun x hx => norm_gB hx φ)
  have i3 : Integrable (fun x : PalmSample => gC φ x.2 (lay x))
      ((wallCampbell Q).restrict (Prod.snd ⁻¹' B)) :=
    Integrable.of_bound ((measurable_gC φ).comp (measurable_snd.prodMk hlay)).aestronglyMeasurable 1
      (hb.mono fun x hx => norm_gC hx _ φ)
  have eF {n : ℕ} (h : N ≤ n) := (hs h).vF le_top χ (hφ h)
  simp only [hφt] at eF
  refine ⟨?_, ?_, ?_⟩
  · have h1 := ae_of_ae_map (measurable_sView N).aemeasurable (hv le_rfl).lim
    filter_upwards [h1, hs le_rfl] with x ⟨l, hx⟩ ⟨a1, _, _, a4, _⟩
    refine tendsto_nhds_limUnder ⟨l, hx.congr fun k => ?_⟩
    rw [a1, a4, cut_restrict le_top, asTest_asTest (hφ le_rfl), hφt]
  · refine ((Same.iSup (n₀ := N) (fun n => (ballRec_le n).trans (outRec_le hχ)) ballRec_mono i1 i2
      fun n h => ?_).ev).mono (outRec_ev hp)
    have h1 := Same.of_map (vRec_le hχ n) (measurable_sView n) (measurable_vF hχ n φ)
      (measurable_limB n φ) (hv h).first
    exact ((h1.congr (eF h).symm ((hs h).gB hb φ).symm).ev).mono (ballRec_ev (hs h))
  · refine ((Same.iSup (n₀ := N) (fun n => (ballRecL_le n).trans (layRec_le hF hχ)) ballRecL_mono
      i1 i3 fun n h => ?_).ev).mono (layRec_ev hp)
    have h1 := Same.of_map (vRecL_le hF hχ n) (measurable_sView n) (measurable_vF hχ n φ)
      (measurable_limC hF n φ) (hv h).layer
    exact ((h1.congr (eF h).symm ((hs h).gC le_top hb φ).symm).ev).mono (ballRecL_ev (hs h))

end CriticalFK.P1279
