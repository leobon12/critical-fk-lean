import CriticalFK.P714Child
import CriticalFK.P714Test
import CriticalFK.P493Plan

/-! Gap 4 of the plan of P493: the full flags of an unpicked child carry its limit area. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P714
open S48 P493 P492
variable {Ω : Type} [MeasurableSpace Ω]

/-- The piece of a limit jump exists in the finite disks. -/
theorem level_piece {T : TreeSpace Ω} {ω : Ω} {L : LevelData} (hL : Level T ω L) {i : ℕ}
    {c : S05.PinchDisk S05.D} (hc : T.piece ω i = some c) :
    ∀ᶠ n in atTop, ∃ P, (L.pieces n)[L.step i n]? = some P := by
  filter_upwards [hL.steps hc] with n hn
  have hlen := run_length (hL.2.1 n).2.2.1
  exact ⟨_, List.getElem?_eq_getElem (by omega)⟩

theorem child_filling {L : LevelData} {i n : ℕ} {P : Piece (L.x n).1}
    (h : (L.pieces n)[L.step i n]? = some P) : (L.child i n).1 = P.filling := by
  simp [LevelData.child, kid, h]

/-- The test at corresponding points of an unpicked child and of its parent. -/
theorem flags_test (hCap : CapSphere) {T : TreeSpace Ω} {ω : Ω} {L : LevelData} {j : ℕ}
    (hL : Level T ω L) {F : ChildFrames L} (hctl : planChildControl T ω L j F)
    {H : ∀ n, Frame (L.x n).1}
    (ha : ChildAgree T ω L (fun n => (H n).cap) F (fun n u => plane ((H n).place u)))
    {i : ℕ} (hi : (T.piece ω i).isSome) (hij : i ≠ j) {f g : ST3.Sphere → ℝ}
    (hf : Continuous f) (hgc : Continuous g)
    (hg : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, g (OnePoint.some z) = f (OnePoint.some (T.map ω i z)))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ P (h : (L.pieces n)[L.step i n]? = some P) (hp : 0 < P.filling.1)
      (hP : DartEmbedding P) (a : CrossDart P.filling) (p : ST1.Triangle),
      |f ((H n).place (spot (H n).cap (diskFlag (H n) (pieceCross hP a)) p)) -
        g ((F n _ P h hp).place (spot (F n _ P h hp).cap (diskFlag (F n _ P h hp) a) p))| ≤
        2 * η := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hi
  have hgeo := hL.2.2.2.1.2.2.2.2.2.2.2.2.2.1 i c hc
  have hmap := piece_closed_image_subset hgeo
  obtain ⟨δ, hδ, h1⟩ := plane_test hf hη
  obtain ⟨δ', hδ', h2⟩ := sphere_test hgc hη
  have hkids := hctl.1.2 i hi δ' hδ'
  simp only [ite_eq_right hij] at hkids
  filter_upwards [ha i hi δ hδ, hkids] with n hn hk P h hp hP a p
  let t := diskFlag (F n _ P h hp) a
  let t' := diskFlag (H n) (pieceCross hP a)
  have hd := (hn P h hp).1 t t' (sameFlag (H n) hP (F n _ P h hp) a) (samePoint t t' p)
  rw [samePoint_involutive] at hd
  have hsmall : dist ((F n _ P h hp).place (spot (F n _ P h hp).cap t (samePoint t t' p)))
      ((F n _ P h hp).place (spot (F n _ P h hp).cap t p)) < δ' := by
    rcases (hk P h hp).2.1 t with hq | hq
    · exact hq _ _ (diskFlag_mem hCap _ a _) (diskFlag_mem hCap _ a _)
    · exact (InsideOne.empty hq).elim
  exact point_compare hmap hg h1 h2 (diskFlag_mem hCap _ _ _) (diskFlag_mem hCap _ a _) hd hsmall

theorem Gap4_of : Gap4 := by
  intro hCap hcore Ω _ T ω L j hL F hctl H hagree i hi hij
  have hacc : WholeAccounting := hcore.1
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hi
  let y := T.disk (T.shift i ω)
  let s := S07.jumpSize (T.path ω) i
  have hsc : c.perimeter = s := piece_jumpSize hL.2.2.2.1 hc
  have hs : 0 < s := hsc ▸ piece_perimeter_pos hL.2.2.2.1 hc
  have hreg : RegularDisk y := hL.2.2.2.2.1 i
  have hfinA : IsFiniteMeasure y.area := by unfold LoopDisk.area; infer_instance
  refine ⟨fun n => planCoreAt_finite _ _ _, ?_, fun f hf _ => ?_⟩
  · unfold planPieceArea
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  obtain ⟨g, hgc, hg⟩ := pull_test (T.shut ω i) hf
  rw [integral_pieceArea T ω i hreg hf hgc hg]
  let ν : Measure ST3.Sphere := y.area.map OnePoint.some
  change Tendsto _ _ (𝓝 (s ^ 2 * ∫ x, g x ∂ν))
  obtain ⟨C, hC⟩ := (isCompact_univ (X := ST3.Sphere)).exists_bound_of_continuousOn hgc.continuousOn
  have hC' (x : ST3.Sphere) : |g x| ≤ C := hC x trivial
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC' OnePoint.infty)
  let p : ℕ → ℕ := fun n => (L.child i n).1.1
  let r : ℕ → ℝ := fun n => areaUnit (L.size n) / areaUnit (p n)
  let R : ℕ → ℝ := fun n => (p n : ℝ) * areaUnit (p n)
  have hratio : Tendsto (fun n => (p n : ℝ) / L.size n) atTop (𝓝 s) := hsc ▸ level_child_ratio hL hc
  have hptop : Tendsto p atTop atTop := positive_ratio_diverges hL.1 hratio hs
  have hr : Tendsto r atTop (𝓝 (s ^ 2)) := P493.areaUnit_ratio hL.1 hratio hs
  have hR : Tendsto R atTop (𝓝 0) := ring_area_tendsto.comp hptop
  have hA : Tendsto (fun n => finiteArea (L.child i n)) atTop (𝓝 y.totalArea) := (hctl.2 i hi hij).1
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let K : ℝ := s ^ 2 * (2 * y.totalArea + 1) + 1
  have hK : 0 < K := by have := hreg.2.2.2.1; positivity
  let η : ℝ := ε / K
  have hη : 0 < η := div_pos hε hK
  let E : ℕ → ℝ := fun n => r n * (finiteArea (L.child i n) * (2 * η) + (C * R n + η)) +
    |r n - s ^ 2| * |∫ x, g x ∂ν|
  have hE : Tendsto E atTop (𝓝 (s ^ 2 * (y.totalArea * (2 * η) + (C * 0 + η)) +
      |s ^ 2 - s ^ 2| * |∫ x, g x ∂ν|)) :=
    (hr.mul ((hA.mul_const _).add ((hR.const_mul C).add_const η))).add
      (((hr.sub_const _).abs).mul_const _)
  have hlt : s ^ 2 * (y.totalArea * (2 * η) + (C * 0 + η)) +
      |s ^ 2 - s ^ 2| * |∫ x, g x ∂ν| < ε := by
    have h1 : K * η = ε := mul_div_cancel₀ _ hK.ne'
    have h2 : s ^ 2 * (y.totalArea * (2 * η) + (C * 0 + η)) + |s ^ 2 - s ^ 2| * |∫ x, g x ∂ν| =
        K * η - η := by
      rw [sub_self, abs_zero]; dsimp only [K]; ring
    rw [h2, h1]; linarith
  obtain ⟨δ, hδ, hweak⟩ := weak_tolerance ν hgc hC' hη
  filter_upwards [level_piece hL hc, hptop.eventually_gt_atTop 1,
    flags_test hCap hL hctl hagree hi hij hf hgc hg hη, (hctl.2 i hi hij).2 δ hδ,
    Metric.tendsto_nhds.1 hA (δ / 2) (half_pos hδ), hR.eventually_lt_const (half_pos hδ),
    hE.eventually_lt_const hlt] with n hP hp1 hflag hnear hmass hring hEn
  obtain ⟨P, hP⟩ := hP
  have hfill : (L.child i n).1 = P.filling := child_filling hP
  have hpP : p n = P.filling.1 := congrArg Sigma.fst hfill
  have hfa : finiteArea (L.child i n) = S03.diskVolume P.filling.2 * areaUnit P.filling.1 := by
    unfold finiteArea; rw [hfill]
  have hpos : 0 < P.filling.1 := by omega
  have hu : 0 < areaUnit P.filling.1 := P493.areaUnit_pos (by omega)
  have hemb : DartEmbedding P := (run_dartEmbedding (hL.2.1 n).2.2.1 (whole_dartEmbedding _) P
    (List.mem_of_getElem? hP)).1
  let G := F n _ P hP hpos
  have hcmp := core_compare (H n) hemb G hf hgc hu (hflag P hP hpos hemb)
  rw [Real.dist_eq, hfa] at hmass
  have hRn : R n = P.filling.1 * areaUnit P.filling.1 := by dsimp only [R]; rw [hpP]
  rw [hRn] at hring
  have hch := child_test hacc G hgc hC0 hC' hweak (hnear P hP hpos) hmass hring
  have hrn : r n = areaUnit (L.x n).1.1 / areaUnit P.filling.1 := by
    dsimp only [r]; rw [hpP]; rfl
  have hr0 : 0 ≤ r n := div_nonneg (unit_nonneg _) (unit_nonneg _)
  have hcoreAt : planCoreAt (H n) (L.pieces n) (L.step i n) = planCore (H n) P := by
    simp only [planCoreAt, hP, Option.elim_some]
  rw [hcoreAt, Real.dist_eq]
  refine lt_of_le_of_lt ?_ hEn
  set A := ∫ x, f x ∂planCore (H n) P
  set B := ∫ x, g x ∂planCore G (wholePiece P.filling)
  set b := ∫ x, g x ∂ν
  rw [← hrn] at hcmp
  have hmul : (S03.diskVolume P.filling.2 : ℝ) * areaUnit (L.x n).1.1 =
      r n * finiteArea (L.child i n) := by
    rw [hrn, hfa]; field_simp
  rw [hmul] at hcmp
  rw [← hRn] at hch
  have h3 : |r n * B - r n * b| ≤ r n * (C * R n + η) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hr0]
    exact mul_le_mul_of_nonneg_left hch hr0
  have h4 : |r n * b - s ^ 2 * b| = |r n - s ^ 2| * |b| := by rw [← sub_mul, abs_mul]
  calc |A - s ^ 2 * b| ≤ |A - r n * B| + (|r n * B - r n * b| + |r n * b - s ^ 2 * b|) :=
        (abs_sub_le _ (r n * B) _).trans (add_le_add_right (abs_sub_le _ _ _) _)
    _ ≤ r n * finiteArea (L.child i n) * (2 * η) + (r n * (C * R n + η) + |r n - s ^ 2| * |b|) := by
        rw [h4]; exact add_le_add hcmp (add_le_add_left h3 _)
    _ = E n := by dsimp only [E]; ring

#print axioms Gap4_of
end CriticalFK.P714
