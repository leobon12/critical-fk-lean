import CriticalFK.P1139Disk
import CriticalFK.P1019Lattice

/-! P1139: almost every disk sample has the facts `Good`, hence the local facts, and these pass to the
sphere. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open IGBlueprint hiding Wall
open scoped Classical ENNReal
namespace CriticalFK.P1139
open S10 P202 P209 P38 P203

theorem lat_of_steps {U : Window} {m : ℤ} {k : Fld U}
    (hh : ∀ s, ActiveNode U (integerHeight m) k s →
      RootLabelSteps (nodeState U (integerHeight m) k s).1 (nodeState U (integerHeight m) k s).2
        (restrictField (nodeState U (integerHeight m) k s).1 k)) (i : ℕ) (s : List ℕ)
    (ha : ActiveNode U (integerHeight m) k (i :: s)) : ∃ m' e : ℤ, (e = 1 ∨ e = -1) ∧
    (nodeState U (integerHeight m) k s).2 = integerHeight m' ∧
    (nodeState U (integerHeight m) k (i :: s)).2 = integerHeight m' + (2 * (e : ℝ)) * heightGap := by
  obtain ⟨j, hj⟩ := P203.node_height_lattice hh s ha.1
  have hi := hh s ha.1 i ha.2
  change (nodeState U (integerHeight m) k (i :: s)).2 = (nodeState U (integerHeight m) k s).2 - 2 * heightGap ∨
    (nodeState U (integerHeight m) k (i :: s)).2 = (nodeState U (integerHeight m) k s).2 + 2 * heightGap at hi
  rcases hi with hi | hi
  · exact ⟨_, -1, Or.inr rfl, hj, by rw [hi, hj]; push_cast; ring⟩
  · exact ⟨_, 1, Or.inl rfl, hj, by rw [hi, hj]; push_cast; ring⟩

theorem ae_good (hF : S43.U6_1a) {U : Window} (hU : S43.BoundedDisk U) (p e : Bool) :
    ∀ᵐ k ∂gffLaw U (fun _ => diskBoundary p e), Good p U (diskBoundary p e) k := by
  filter_upwards [ae_signedDiskSystem_valid_phase hF hU p e, ae_signedDiskSystem_avoids_pole hF hU _,
    ae_childClosureInside hF.1 hU _, s43_ae_sibling_boundaries hF hU _, s43_ae_node_jordanTrace hF hU _,
    s43_ae_nestingGeometry hF hU _, s43_ae_node_boundaryHeight hF hU _,
    ae_all_node_properties_null hF.1 (null_rootRegular hF.1) (fun _ hV b => ae_rootRegular hF.1 hV b) hU _,
    ae_node_labelSteps hF.1 hU _] with k h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, fun s i j hi hj hij => (h4 s hi.1).2 i j hi hj hij, fun s => (h5 s).reader_spec.2,
    h6, h7, h8, lat_of_steps h9⟩

/-- An almost sure property of both phases of a disk holds for the mixed sample. -/
theorem ae_mixed (hF : S43.U6_1a) (p : Bool) (R : ℕ) {Φ : Fld (fieldBall R) × WallSystem → Prop}
    (h : ∀ e, ∀ᵐ k ∂gffLaw (fieldBall R) (fun _ => diskBoundary p e),
      Φ (k, signedDiskSystem (fieldBall R) (diskBoundary p e) k)) : ∀ᵐ x ∂mixedDiskSamples p R, Φ x := by
  have he (e : Bool) : ∀ᵐ x ∂(gffLaw (fieldBall R) (fun _ => diskBoundary p e)).map
      (signedDiskSample (fieldBall R) (diskBoundary p e)), Φ x :=
    (signedDiskSample_embedding hF (fieldBall_boundedDisk R).2 _).ae_map_iff.2 (h e)
  exact ae_add_measure_iff.2 ⟨Measure.ae_smul_measure (he false) _, Measure.ae_smul_measure (he true) _⟩

theorem locW_occ {n : ℕ} {S S' : WallSystem} (h : locW n S = locW n S') {W : Wall} (hW : Occurs S W)
    (hs : W.loop.trace ⊆ S43.disk ((n : ℝ) + 1)) : Occurs S' W := (h.le (show W ∈ locW n S from ⟨hW, hs⟩)).1

theorem child_congr {n : ℕ} {S S' : WallSystem} (h : locW n S = locW n S') {P W : Wall} {t : Side}
    (hP : P.side t ⊆ S43.disk ((n : ℝ) + 1)) (hW : DirectChild S P t W) : DirectChild S' P t W := by
  refine ⟨locW_occ h hW.1 (hW.2.1.trans hP), hW.2.1, ?_⟩
  rintro ⟨V, hV, h1, h2, h3⟩
  exact hW.2.2 ⟨V, locW_occ h.symm hV (h2.trans hP), h1, h2, h3⟩

theorem hol_congr {p : Bool} {n : ℕ} {S S' : WallSystem} (hS : ValidSystem p S) (h : locW n S = locW n S')
    {P : Wall} (hPo : Occurs S P) {t : Side} (hP : P.side t ⊆ S43.disk ((n : ℝ) + 1)) :
    hol S P t ⊆ hol S' P t := by
  rintro z ⟨W, v, hW, hz⟩
  exact ⟨W, v, ⟨locW_occ h hW.1 ((inn_trace hS hPo hW).trans hP), hW.2⟩, hz⟩

/-- The bounded side of a wall in a disk lies in the disk. -/
theorem inner_sub_disk {W : Wall} (hW : W.Valid) {n : ℕ} (hn : W.loop.trace ⊆ S43.disk ((n : ℝ) + 1)) {t : Side}
    (ht : pole ∉ W.side t) : W.side t ⊆ S43.disk ((n : ℝ) + 1) := by
  intro z hz
  cases z using OnePoint.rec with
  | infty => exact (ht hz).elim
  | coe w =>
    refine mem_image_of_mem _ ?_
    have h1 : w ∈ points (sideWindow W t) := by rw [points_sideWindow hW]; exact hz
    have h2 : w ∈ points (fieldBall n) := inner_le_ball hW hn ht h1
    rwa [points_fieldBall] at h2

theorem LocalFacts.congr {p : Bool} {n : ℕ} {S S' : WallSystem} (hS : ValidSystem p S) (h : locW n S = locW n S')
    {J : LocalAuxiliaryField (fieldBall n)} (hJ : LocalFacts n J S) : LocalFacts n J S' := by
  obtain ⟨k, hk, κ, h1, h2⟩ := hJ
  refine ⟨k, hk, κ, fun W hW t ht => ?_, fun P hP W hW t u ht hu hPW => ?_⟩
  · have hW' : W ∈ locW n S := h.ge hW
    have hs := inner_sub_disk (valid_of hS hW'.1) hW'.2 ht
    obtain ⟨h3, h4⟩ := h1 W hW' t ht
    refine ⟨measure_mono_null (preimage_mono (sdiff_subset_sdiff_right (hol_congr hS h hW'.1 hs))) h3, h4⟩
  · have hP' : P ∈ locW n S := h.ge hP
    exact h2 P hP' W (h.ge hW) t u ht hu
      (child_congr h.symm (inner_sub_disk (valid_of hS hP'.1) hP'.2 ht) hPW)

theorem sphere_localFacts (hF : S43.U6_1a) {p : Bool} {Q : Measure WallSample} (hg : SphereGeometry p Q)
    (hl : LocalDiskLimit p Q) : ∀ᵐ x ∂Q, ∀ n, LocalFacts n (localField (fieldBall n) x.1) x.2 := by
  refine ae_all_iff.2 fun n => ?_
  have h1 := transfer hF hg hl n (LocalFacts n) (by
    filter_upwards [eventually_ge_atTop n] with R hR
    refine ae_mixed hF p R (Φ := fun x =>
      LocalFacts n (reduceField commonPeriod (restrictField (fieldBall n) x.1)) x.2) fun e => ?_
    filter_upwards [ae_good hF (fieldBall_boundedDisk R) p e] with k G
    exact localFacts_of_good G (fieldBall_mono hR))
  filter_upwards [h1] with x hx
  obtain ⟨S, hS, he, hΦ⟩ := hx
  exact hΦ.congr hS he

end CriticalFK.P1139
