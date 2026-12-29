import CriticalFK.P1166DiskInterior
import CriticalFK.P1166Signed
import CriticalFK.P1166Local

/-! Assembly: the replaced disk identity tends to the sphere identity on the
side of the pole, which holds by rerooting. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open IGBlueprint.Lib.SphereTopology
open scoped Classical ENNReal
namespace CriticalFK.P1166
open S10 P203 P1084

attribute [local irreducible] loopChar

variable {p : Bool} {Q : Measure WallSample}

/-- Moebius invariance of the unmarked law, for `z ↦ 1 / (z - q)`. -/
theorem unmarked_toPole (hM : S43.WholePlaneMobius) (hg : SphereGeometry p Q) (q : ℂ) :
    (Q.map fun x => unmarked x.2).map (ST3.mapCollection (toPole q)) =
      Q.map fun x => unmarked x.2 := by
  obtain ⟨ν, hν, he⟩ := hg.cle
  rw [he]
  have h := hM ν hν 0 1 1 (-q) (by norm_num) (toPole q) fun w hw => by
    have hwq : w - q ≠ 0 := by
      have h1 : (1 : ℂ) * w + -q = w - q := by ring
      rwa [h1] at hw
    have h2 := toPole_apply_pt q w
    rw [invert_pt_of_ne hwq] at h2
    refine h2.trans (congrArg OnePoint.some ?_)
    rw [inv_eq_one_div]
    congr 1 <;> ring
  exact congrArg Subtype.val h

/-- The exterior side of one window. -/
theorem outer_tendsto (hF : S43.U6_1a) (hg : SphereGeometry p Q) (hl : LocalDiskLimit p Q)
    (h2 : DiskCharacter p) (hp : DiskPassage p Q) (hu : UniformLabels p Q)
    (hq : ∀ q : ℂ, UnsignedIdentity Q (pt q)) {B : Set S10.Wall} (hB : DiskWindow p B)
    {s : Side} {χ : PlaneTest} (hs : SideSupport B s χ) (hpole : ∀ W ∈ B, pole ∈ W.side s)
    {a : S10.Wall → ℂ} (ha : Measurable a) (ha1 : ∀ W, ‖a W‖ ≤ 1) :
    Tendsto (fun R => (∫ x in Prod.snd ⁻¹' B, a x.2 * cis (diskEval R χ x) ∂diskPalm p R) -
      ∫ x in Prod.snd ⁻¹' B, a x.2 * sideCharacter s χ x.2 ∂diskPalm p R) atTop (𝓝 0) := by
  have hBm : ∀ {X : Type} [MeasurableSpace X],
      MeasurableSet (Prod.snd ⁻¹' B : Set (X × S10.Wall)) :=
    hB.measurable.preimage measurable_snd
  let b : S10.Wall → ℂ := fun W => a W * levelPhase s χ W
  have hb : Measurable b := ha.mul (measurable_levelPhase s χ)
  have hb1 (W) : ‖b W‖ ≤ 1 := by
    rw [norm_mul, norm_levelPhase, mul_one]
    exact ha1 W
  let c : S10.Wall → ℂ := fun W => b W * cut (zeroChar s χ W)
  have hc : Measurable c := hb.mul (measurable_cut.comp (measurable_zeroChar s χ))
  have hc1 (W) : ‖c W‖ ≤ 1 := by
    exact norm_weight_mul (hb1 _) (norm_cut _)
  have hlim := (loopChar_passage hp loopLocality hB χ hb hb1).sub (wall_passage hp hB hc hc1)
  have hi1 := integrable_window hF hg hl hB (measurable_palmObs χ hb) fun x =>
    norm_weight_mul (hb1 _) (norm_loopChar χ _ _)
  have hi2 : IntegrableOn (fun x : PalmSample => c x.2) (Prod.snd ⁻¹' B) (wallCampbell Q) :=
    integrable_window hF hg hl hB (hc.comp measurable_snd) fun x => hc1 _
  have hz : (∫ x in Prod.snd ⁻¹' B, b x.2 * (loopChar χ (unmarked x.1.2) x.2.loop : ℂ)
      ∂wallCampbell Q) - ∫ x in Prod.snd ⁻¹' B, c x.2 ∂wallCampbell Q = 0 := by
    rw [← signed_outer hg.valid hu hq hB.measurable (sphereWindow_finite hF hg hl hB) hs hpole
      hb hb1]
    refine (integral_sub hi1 hi2).symm.trans (integral_congr_ae ?_)
    filter_upwards [ae_restrict_of_ae (ae_wallCampbell_valid hg.valid), ae_restrict_mem hBm]
      with x hx hxB
    dsimp only [c, Function.comp_apply]
    rw [cut_eq (norm_zeroChar hx (hs _ hxB)), mul_sub]
  rw [hz] at hlim
  obtain ⟨m, hm⟩ := eventually_support χ
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop m] with R hR
  have hfin := diskPalm_finite hF hB R
  rw [h2 R B hB.measurable hfin s χ (hm R hR) hs a ha ha1]
  congr 1
  symm
  calc _ = ∫ x in Prod.snd ⁻¹' B, b x.2 * zeroChar s χ x.2 ∂diskPalm p R := by
        simp_rw [sideCharacter_eq, ← mul_assoc]; rfl
    _ = ∫ x in Prod.snd ⁻¹' B, b x.2 * zeroChar s χ x.2 ∂diskCampbell p R :=
        integral_marginal hF p R hB.measurable (hb.mul (measurable_zeroChar s χ))
    _ = _ := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae (ae_diskCampbell_valid hF p R),
          ae_restrict_mem hBm] with x hx hxB
        dsimp only [c]
        rw [cut_eq (norm_zeroChar hx (hs _ hxB))]

theorem jointCharacter_eq (φ ψ : PlaneTest) (W : S10.Wall) :
    jointCharacter φ ψ W = sideCharacter .left φ W * sideCharacter .right ψ W := by
  unfold jointCharacter sideCharacter charGaussian
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem ae_diskPalm {R : ℕ} {P : DiskPalmSample R → Prop} {B : Set S10.Wall}
    (h : ∀ c, ∀ᵐ x ∂(diskPalmPhase R c).restrict (Prod.snd ⁻¹' B), P x) :
    ∀ᵐ x ∂(diskPalm p R).restrict (Prod.snd ⁻¹' B), P x := by
  rw [diskPalm, Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
    ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure (h _) _, Measure.ae_smul_measure (h _) _⟩

/-- Norm bounds of the side characters on a window, for the disk Palm measure. -/
theorem ae_norm_side (hF : S43.U6_1a) {B : Set S10.Wall} (hB : MeasurableSet B) {s : Side}
    {χ : PlaneTest} (hs : SideSupport B s χ) (R : ℕ) :
    ∀ᵐ x ∂(diskPalm p R).restrict (Prod.snd ⁻¹' B), ‖sideCharacter s χ x.2‖ ≤ 1 := by
  have h : ∀ᵐ x ∂diskPalm p R, x.2 ∈ {W | W ∈ B → ‖sideCharacter s χ W‖ ≤ 1} := by
    refine ae_diskPalm_of hF p R
      (hB.imp (measurableSet_le (measurable_sideCharacter s χ).norm measurable_const)) ?_
    filter_upwards [ae_diskCampbell_valid hF p R] with x hx hxB
    exact P1165.norm_sideCharacter_le hx s (hs _ hxB)
  filter_upwards [ae_restrict_of_ae h, ae_restrict_mem (hB.preimage measurable_snd)] with x hx hxB
  exact hx hxB

/-- One part of the window: the pole is in side `s`, the other side is replaced. -/
theorem part_tendsto (hF : S43.U6_1a) (hg : SphereGeometry p Q) (hl : LocalDiskLimit p Q)
    (h2 : DiskCharacter p) (hp : DiskPassage p Q) (hu : UniformLabels p Q)
    (hq : ∀ q : ℂ, UnsignedIdentity Q (pt q)) {B : Set S10.Wall} (hB : DiskWindow p B)
    {φ ψ : PlaneTest} (hs : Supports B φ ψ) (s : Side) (hpole : ∀ W ∈ B, pole ∈ W.side s) :
    Tendsto (fun R => innerDefect p R B φ ψ) atTop (𝓝 0) := by
  have hBm : ∀ {X : Type} [MeasurableSpace X],
      MeasurableSet (Prod.snd ⁻¹' B : Set (X × S10.Wall)) :=
    hB.measurable.preimage measurable_snd
  have hsl : SideSupport B .left φ := fun W hW => (hs W hW).1
  have hsr : SideSupport B .right ψ := fun W hW => (hs W hW).2
  cases s
  · refine (outer_tendsto hF hg hl h2 hp hu hq hB hsl hpole
      (a := fun W => cut (sideCharacter .right ψ W))
      (measurable_cut.comp (measurable_sideCharacter _ _)) (fun W => norm_cut _)).congr fun R => ?_
    unfold innerDefect
    congr 1 <;>
    · refine integral_congr_ae ?_
      filter_upwards [ae_norm_side (p := p) hF hB.measurable hsr R, ae_restrict_mem hBm] with x hx hxB
      have h1 : pole ∈ x.2.side .left := hpole _ hxB
      simp only [cut_eq hx, diskInner, ite_eq_left h1, jointCharacter_eq]
      ring
  · refine (outer_tendsto hF hg hl h2 hp hu hq hB hsr hpole
      (a := fun W => cut (sideCharacter .left φ W))
      (measurable_cut.comp (measurable_sideCharacter _ _)) (fun W => norm_cut _)).congr fun R => ?_
    unfold innerDefect
    congr 1 <;>
    · refine integral_congr_ae ?_
      filter_upwards [ae_norm_side (p := p) hF hB.measurable hsl R, ae_restrict_mem hBm] with x hx hxB
      have h1 : pole ∉ x.2.side .left := (hpole _ hxB).2
      simp only [cut_eq hx, diskInner, ite_eq_right h1, jointCharacter_eq]

/-- **The disk defect of the bounded-side replacement tends to zero.** -/
theorem innerDefect_tendsto (hF : S43.U6_1a) (hM : S43.WholePlaneMobius)
    (hg : SphereGeometry p Q) (hl : LocalDiskLimit p Q) (hcc : CountingControl p Q)
    (h2 : DiskCharacter p) (hp : DiskPassage p Q) (hu : UniformLabels p Q)
    {B : Set S10.Wall} (hB : DiskWindow p B) {φ ψ : PlaneTest} (hs : Supports B φ ψ) :
    Tendsto (fun R => innerDefect p R B φ ψ) atTop (𝓝 0) := by
  have hq : ∀ q : ℂ, UnsignedIdentity Q (pt q) := fun q =>
    unsignedIdentity_reroot hg.valid (unmarked_toPole hM hg q)
      (unsignedIdentity_pole hF hg hl hcc h2 (diskInterior hF p) hp loopLocality)
  let L : Set S10.Wall := {W | pole ∈ W.side .left}
  have hL : MeasurableSet L := measurableSet_pole_left
  have hBL : MeasurableSet (B \ L) := MeasurableSet.inter hB.measurable hL.compl
  have hw1 : DiskWindow p (B ∩ L) := hB.mono (hB.measurable.inter hL) inter_subset_left
  have hw2 : DiskWindow p (B \ L) := hB.mono hBL sdiff_subset
  have ht1 := part_tendsto hF hg hl h2 hp hu hq hw1 (φ := φ) (ψ := ψ)
    (fun W hW => hs W hW.1) .left fun W hW => hW.2
  have ht2 := part_tendsto hF hg hl h2 hp hu hq hw2 (φ := φ) (ψ := ψ)
    (fun W hW => hs W hW.1) .right fun W hW => by
      obtain ⟨n, hn⟩ := hB.bounded
      refine ⟨fun h => ?_, hW.2⟩
      obtain ⟨z, _, hz⟩ := hn W hW.1 h
      exact OnePoint.coe_ne_infty z hz
  have h := ht1.add ht2
  rw [add_zero] at h
  refine h.congr fun R => ?_
  have hS1 : MeasurableSet (Prod.snd ⁻¹' (B \ L) : Set (DiskPalmSample R)) :=
    hBL.preimage measurable_snd
  have hfin := diskPalm_finite hF hB R
  have : IsFiniteMeasure ((diskPalm p R).restrict (Prod.snd ⁻¹' B)) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hi1 : IntegrableOn (diskInner R φ ψ) (Prod.snd ⁻¹' B) (diskPalm p R) :=
    Integrable.of_bound (measurable_diskInner R φ ψ).aestronglyMeasurable 1
      (ae_diskPalm fun c => P1165.ae_norm_diskInner hF R c hB.measurable hs)
  have hi2 : IntegrableOn (fun x : DiskPalmSample R => jointCharacter φ ψ x.2) (Prod.snd ⁻¹' B)
      (diskPalm p R) := by
    have hm : Measurable fun x : DiskPalmSample R => jointCharacter φ ψ x.2 := by
      simp_rw [jointCharacter_eq]
      exact ((measurable_sideCharacter _ _).comp measurable_snd).mul
        ((measurable_sideCharacter _ _).comp measurable_snd)
    refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
    filter_upwards [ae_norm_side (p := p) hF hB.measurable (s := .left) (χ := φ)
        (fun W hW => (hs W hW).1) R,
      ae_norm_side (p := p) hF hB.measurable (s := .right) (χ := ψ)
        (fun W hW => (hs W hW).2) R] with x h1 h2
    rw [jointCharacter_eq]
    exact norm_weight_mul h1 h2
  have hsplit (f : DiskPalmSample R → ℂ) (hf : IntegrableOn f (Prod.snd ⁻¹' B) (diskPalm p R)) :
      ∫ x in Prod.snd ⁻¹' B, f x ∂diskPalm p R =
        (∫ x in Prod.snd ⁻¹' (B ∩ L), f x ∂diskPalm p R) +
          ∫ x in Prod.snd ⁻¹' (B \ L), f x ∂diskPalm p R := by
    rw [← setIntegral_union (Disjoint.preimage _ (disjoint_sdiff_inter.symm)) hS1
      (hf.mono_set (preimage_mono inter_subset_left)) (hf.mono_set (preimage_mono sdiff_subset)),
      ← preimage_union, inter_union_sdiff]
  unfold innerDefect
  rw [hsplit _ hi1, hsplit _ hi2]
  ring

end CriticalFK.P1166
