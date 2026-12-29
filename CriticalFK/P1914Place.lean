import CriticalFK.P1914Move
import CriticalFK.P1874Defs
import CriticalFK.P1747Shell

/-! P1914: the place y = (z,a), seen from the prototype and back. `patch` is the image of ball 10 5, `core` the image of
closedBall 10 (9/2). The near read of a surface is one Borel function (`nearOf`) of its profiles in the core moved by the
inverse map, and the read at the place is the same function of its profiles in the core (`near_reading`, `place_reading`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1914
open I01 P705 P1874 S10 S15 MoT.S03S2
open P1602 (pull_comp shift_nil local_top)
open P348 (comp_comp)

/-! ### Fields -/

abbrev go (z a : ℂ) (w : ℂ) : ℂ := z + a * w

/-- The image of ball 10 5. -/
def patch (z a : ℂ) : Window := ⟨Metric.ball (z + a * 10) (5 * ‖a‖), Metric.isOpen_ball⟩

theorem go_dist (z a w v : ℂ) : dist (z + a * w) (z + a * v) = ‖a‖ * dist w v := by
  rw [dist_eq_norm, dist_eq_norm, ← norm_mul]; congr 1; ring

theorem back_go {z a : ℂ} (ha : a ≠ 0) (w : ℂ) : -z / a + a⁻¹ * (z + a * w) = w := by field_simp; ring

theorem go_back {z a : ℂ} (ha : a ≠ 0) (w : ℂ) : z + a * (-z / a + a⁻¹ * w) = w := by field_simp; ring

theorem go_patch {z a : ℂ} (ha : a ≠ 0) (w : ℂ) : z + a * w ∈ Metric.ball (z + a * 10) (5 * ‖a‖) ↔ w ∈ Metric.ball 10 5 := by
  have := norm_pos_iff.2 ha
  rw [Metric.mem_ball, Metric.mem_ball, go_dist, mul_comm]
  exact mul_lt_mul_iff_left₀ this

theorem go_conf {z a : ℂ} (ha : a ≠ 0) : MoT.Conf (go z a) near (patch z a) :=
  ⟨by unfold go; fun_prop, fun _ _ _ _ h => mul_left_cancel₀ ha (add_left_cancel h), fun w hw => (go_patch ha w).2 hw⟩

theorem near_ne : (points near).Nonempty := ⟨10, Metric.mem_ball_self (by norm_num)⟩

/-- The fields around the prototype, in the chart z + a w, read from the pair on the patch. -/
def toNear (z a : ℂ) (p : LocalPair (patch z a)) : LocalPair near :=
  (shift (MoT.S03F1.comp near (go z a) p.1) (2 * Real.log ‖a‖ + 0), scalarPullback (patch z a) near (go z a) p.2)

theorem toNear_measurable {z a : ℂ} (ha : a ≠ 0) : Measurable (toNear z a) :=
  (Lib.N25_2.measurable_shiftMap.comp (((MoT.S03F1.measurable_comp (go_conf ha)).comp measurable_fst).prodMk
    measurable_const)).prodMk ((P348.measurable_pull near_ne (go_conf ha)).comp measurable_snd)

theorem toNear_local {z a : ℂ} (ha : a ≠ 0) (F : PlaneField × AuxiliaryField) :
    toNear z a (S16.localFields (patch z a) F) = S16.localFields near (zoomFields z a 0 F) := by
  have hf : MoT.Conf (go z a) ⊤ ⊤ := affine_conf ⊤ z ha
  have hi : MoT.Conf (id : ℂ → ℂ) near ⊤ := ⟨differentiableOn_id, injOn_id _, fun _ _ => trivial⟩
  have hid : ∀ h : PlaneField, MoT.S03F1.comp near id h = restrictField near h := fun h =>
    Lib.N21_2.pullAdd_id_restrict le_top h
  refine Prod.ext ?_ ?_
  · change shift (MoT.S03F1.comp near (go z a) (restrictField (patch z a) F.1)) _ =
      restrictField near (shift (MoT.S03F1.comp ⊤ (go z a) F.1) (2 * Real.log ‖a‖ + 0))
    rw [comp_rest (go_conf ha) le_top, ← hid, P53.comp_shift hi, comp_comp hf hi]
    rfl
  · change scalarPullback (patch z a) near (go z a) (localField (patch z a) F.2) =
      localField near (scalarPullback ⊤ ⊤ (go z a) (localField ⊤ F.2))
    rw [← P348.pull_local near_ne (go_conf ha)]
    have h2 : ∀ J : AuxiliaryField, scalarPullback ⊤ near id (localField ⊤ J) = localField near J := fun J => by
      change scalarPullback ⊤ near id (reduceField commonPeriod (restrictField ⊤ J.rep)) =
        reduceField commonPeriod (restrictField near J.rep)
      rw [P348.pull_red near_ne hi, hid]
      congr 1
      exact Lib.N21_2.restrictField_trans le_top le_top _
    rw [← h2, local_top (scalarPullback ⊤ ⊤ (go z a) (localField ⊤ F.2)), pull_comp (V := ⊤) ⟨(0:ℂ), trivial⟩ near_ne hf hi]
    rfl

/-- Zoomed there and back. -/
theorem zoom_back {z a : ℂ} (ha : a ≠ 0) (F : PlaneField × AuxiliaryField) :
    zoomFields z a 0 (zoomFields (-z / a) a⁻¹ 0 F) = F := by
  have hf : MoT.Conf (go z a) ⊤ ⊤ := affine_conf ⊤ z ha
  have hg : MoT.Conf (go (-z / a) a⁻¹) ⊤ ⊤ := affine_conf ⊤ _ (inv_ne_zero ha)
  have he : go (-z / a) a⁻¹ ∘ go z a = id := funext fun w => back_go ha w
  have hid : ∀ h : PlaneField, MoT.S03F1.comp ⊤ id h = h := fun h =>
    (Lib.N21_2.pullAdd_id_restrict le_top h).trans (P701.restrict_top h)
  have hi : MoT.Conf (id : ℂ → ℂ) ⊤ ⊤ := ⟨differentiableOn_id, injOn_id _, fun _ h => h⟩
  have hne : (points (⊤ : Window)).Nonempty := ⟨(0:ℂ), trivial⟩
  refine Prod.ext ?_ ?_
  · change shift (MoT.S03F1.comp ⊤ (go z a) (shift (MoT.S03F1.comp ⊤ (go (-z / a) a⁻¹) F.1) (2 * Real.log ‖a⁻¹‖ + 0)))
      (2 * Real.log ‖a‖ + 0) = F.1
    rw [P53.comp_shift hf, comp_comp hg hf, he, hid]
    refine fext fun φ => ?_
    rw [P50.shift_apply, P50.shift_apply, norm_inv, Real.log_inv]
    ring
  · change scalarPullback ⊤ ⊤ (go z a) (localField ⊤ (scalarPullback ⊤ ⊤ (go (-z / a) a⁻¹) (localField ⊤ F.2))) = F.2
    rw [local_top (scalarPullback ⊤ ⊤ (go (-z / a) a⁻¹) (localField ⊤ F.2)), local_top, pull_comp hne hne hg hf, he]
    obtain ⟨h, hh⟩ := Quot.exists_rep F.2
    rw [← hh]
    change scalarPullback ⊤ ⊤ id (reduceField commonPeriod h) = reduceField commonPeriod h
    rw [P348.pull_red hne hi, hid]

/-! ### Compact sets -/

/-- The image of closedBall 10 (9/2). -/
def core (z a : ℂ) : Set ℂ := go z a '' Metric.closedBall 10 (9/2)

theorem core_compact (z a : ℂ) : IsCompact (core z a) := (isCompact_closedBall _ _).image (by unfold go; fun_prop)

theorem core_patch {z a : ℂ} (ha : a ≠ 0) : core z a ⊆ Metric.ball (z + a * 10) (5 * ‖a‖) := by
  rintro _ ⟨w, hw, rfl⟩
  exact (go_patch ha w).2 (Metric.closedBall_subset_ball (by norm_num) hw)

theorem core_patches {z a : ℂ} (ha : a ≠ 0) : IsPatches (fun _ : Fin 1 => core z a) fun _ => patch z a := by
  refine ⟨fun _ => ⟨core_compact z a, core_patch ha, (Metric.closedBall (z + a * 10) (5 * ‖a‖))ᶜ,
    Metric.isClosed_closedBall.isOpen_compl, ?_, ?_⟩, fun i j h => absurd (Subsingleton.elim i j) h⟩
  · refine ⟨z + a * 20, fun h => ?_⟩
    rw [Metric.mem_closedBall, go_dist, dist_eq_norm] at h
    have h1 : ‖(20:ℂ) - 10‖ = 10 := by norm_num
    rw [h1] at h
    linarith [norm_pos_iff.2 ha]
  · exact Set.disjoint_left.2 fun w h1 h2 => h1 (Metric.ball_subset_closedBall h2)

/-- The inverse map on the patch is free, if the place is. -/
theorem back_free {z a : ℂ} (ha : a ≠ 0) (h : FreeDisk z a 10 5) :
    FreeDisk (-z / a) a⁻¹ (z + a * 10) (5 * ‖a‖) := by
  have hn := norm_pos_iff.2 ha
  have e : (fun w : ℂ => z + a * w) '' Metric.closedBall 10 5 = Metric.closedBall (z + a * 10) (5 * ‖a‖) := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [Metric.mem_closedBall] at hw ⊢
      rw [go_dist, mul_comm]; gcongr
    · intro hv
      refine ⟨-z / a + a⁻¹ * v, ?_, go_back ha v⟩
      rw [← go_back ha v, Metric.mem_closedBall, go_dist, mul_comm] at hv
      exact le_of_mul_le_mul_right hv hn
  refine ⟨e ▸ h.2, ?_⟩
  rw [← e, image_image]
  simp only [back_go ha, image_id']
  exact h.1

/-! ### Readers -/

abbrev K4 : Set ℂ := Metric.closedBall 10 4

/-- The profiles at the place. -/
def placeTests (z a : ℂ) : PassageProfiles → PassageProfiles := moveRead z a K4

/-- The profiles at the place, from the values of the tests in the core. -/
def nearOf (z a : ℂ) (v : LocalProfiles) : PassageProfiles :=
  (fun q => ⨆ (q' : ℕ) (_ : TestInto z a (testCode (supportCoordinate K4 q)) (testCode q')) (_ : testSupport q' ⊆ core z a), (v q').1.1,
   fun q => ⨆ (q' : ℕ) (_ : TestInto z a (testCode (supportCoordinate K4 q)) (testCode q')) (_ : testSupport q' ⊆ core z a), (v q').1.2)

theorem nearOf_measurable (z a : ℂ) : Measurable (nearOf z a) :=
  (Measurable.of_eval fun _ => Measurable.iSup fun q' => Measurable.iSup fun _ => Measurable.iSup fun _ =>
    (measurable_pi_apply q').fst.fst).prodMk
  (Measurable.of_eval fun _ => Measurable.iSup fun q' => Measurable.iSup fun _ => Measurable.iSup fun _ =>
    (measurable_pi_apply q').fst.snd)

theorem placeTests_measurable (z a : ℂ) : Measurable (placeTests z a) := by
  have h (q : ℕ) : Measurable fun p : ℕ → ℝ≥0∞ => movedTest z a p q :=
    Measurable.iSup fun q' => Measurable.iSup fun _ => measurable_pi_apply q'
  exact (Measurable.of_eval fun _ => (h _).comp measurable_fst).prodMk (Measurable.of_eval fun _ => (h _).comp measurable_snd)

theorem core_near {z a : ℂ} (ha : a ≠ 0) {v : ℕ → ℝ≥0∞} (hv : Anti v) (q : ℕ) :
    movedTest z a v (supportCoordinate K4 q) =
      ⨆ (q' : ℕ) (_ : TestInto z a (testCode (supportCoordinate K4 q)) (testCode q')) (_ : testSupport q' ⊆ core z a), v q' := by
  have hO : IsOpen (go z a '' Metric.ball 10 (9/2)) := by
    have e : go z a '' Metric.ball 10 (9/2) = go (-z / a) a⁻¹ ⁻¹' Metric.ball 10 (9/2) := by
      ext v
      refine ⟨?_, fun h => ⟨_, h, go_back ha v⟩⟩
      rintro ⟨w, hw, rfl⟩
      change -z / a + a⁻¹ * (z + a * w) ∈ Metric.ball 10 (9/2)
      rwa [back_go ha]
    rw [e]; exact Metric.isOpen_ball.preimage (by unfold go; fun_prop)
  exact moved_near ha hv (support_coordinate K4 q) Metric.isBounded_closedBall hO
    (fun w hw => ⟨w, Metric.closedBall_subset_ball (by norm_num) hw, rfl⟩) (core_compact z a).isClosed
    (image_mono Metric.ball_subset_closedBall)

section Readings
variable {Ω : Type} [MeasurableSpace Ω]

/-- The read at the place, from the profiles in the core. -/
theorem place_reading {z a : ℂ} (ha : a ≠ 0) (y : RawSurfaceData Ω) (T : CostUnits) (ω : Ω) :
    nearOf z a (restrictProfiles (core z a) (surfaceProfiles .marks y T ω) 0) = placeTests z a (surfacePassage .marks y T ω) := by
  obtain ⟨h1, h2⟩ := surface_regular .marks y T ω
  refine Prod.ext (funext fun q => ?_) (funext fun q => ?_)
  · refine Eq.trans ?_ (core_near ha h1.anti q).symm
    refine iSup_congr fun q' => iSup_congr fun _ => iSup_congr fun h => ?_
    rw [restrictProfiles, supportCoordinate_exact _ q' h]; rfl
  · refine Eq.trans ?_ (core_near ha h2.anti q).symm
    refine iSup_congr fun q' => iSup_congr fun _ => iSup_congr fun h => ?_
    rw [restrictProfiles, supportCoordinate_exact _ q' h]; rfl

/-- The near read, from the profiles which are moved into the core by the inverse map. -/
theorem near_reading {z a : ℂ} (ha : a ≠ 0) (y : RawSurfaceData Ω) (T : CostUnits) (ω : Ω) :
    nearOf z a (movedProfiles (-z / a) a⁻¹ (core z a) (surfaceProfiles .marks y T ω) 0) =
      readTests K4 (surfacePassage .marks y T ω) := by
  obtain ⟨h1, h2⟩ := surface_regular .marks y T ω
  refine Prod.ext (funext fun q => ?_) (funext fun q => ?_)
  · refine Eq.trans ?_ ((core_near (z := z) ha (moved_anti (-z / a) a⁻¹ _) q).symm.trans (there_back ha h1 _))
    refine iSup_congr fun q' => iSup_congr fun _ => iSup_congr fun h => ?_
    rw [movedProfiles, supportCoordinate_exact _ q' h]
    simp only [movedTest, Prod.fst_iSup]; rfl
  · refine Eq.trans ?_ ((core_near (z := z) ha (moved_anti (-z / a) a⁻¹ _) q).symm.trans (there_back ha h2 _))
    refine iSup_congr fun q' => iSup_congr fun _ => iSup_congr fun h => ?_
    rw [movedProfiles, supportCoordinate_exact _ q' h]
    simp only [movedTest, Prod.fst_iSup, Prod.snd_iSup]; rfl

end Readings
end CriticalFK.P1914
