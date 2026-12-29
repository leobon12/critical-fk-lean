import CriticalFK.P1310Local
import CriticalFK.P1069Final
import CriticalFK.P1182Parents
import CriticalFK.P1197
import CriticalFK.P1139Good

/-! P1310: the selected walls inside a ball are read from the local field, by one function; the walls
of a large disk are given by the same function, off a measurable event of small probability. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open IGBlueprint hiding Wall
open scoped Classical ENNReal
namespace CriticalFK.P1310
open S10 P38 P203 P801 P1139

/-- The walls inside the ball `n`, as physical walls. -/
abbrev Same (n : ℕ) (S T : WallSystem) : Prop :=
  SameContainedWalls (S43.disk ((n : ℝ) + 1)) S T

theorem same_symm {n : ℕ} {S T : WallSystem} (h : Same n S T) : Same n T S :=
  ⟨fun W hW hs => (h.2 W hW hs).imp fun _ hV => ⟨hV.1, P208.sameWall_symm hV.2⟩,
    fun W hW hs => (h.1 W hW hs).imp fun _ hV => ⟨hV.1, P208.sameWall_symm hV.2⟩⟩

theorem same_of_system {n : ℕ} {S T R : WallSystem} (h : SameSystem S T) (h' : Same n T R) :
    Same n S R := by
  constructor
  · intro W hW hs
    obtain ⟨V, hV, e⟩ := h.1 W hW
    obtain ⟨X, hX, e'⟩ := h'.1 V hV (by rw [← e.1]; exact hs)
    exact ⟨X, hX, P208.sameWall_trans e e'⟩
  · intro X hX hs
    obtain ⟨V, hV, e'⟩ := h'.2 X hX hs
    obtain ⟨W, hW, e⟩ := h.2 V hV
    exact ⟨W, hW, P208.sameWall_trans e e'⟩

theorem same_of_loc {n : ℕ} {S S' R : WallSystem} (h : locW n S = locW n S') (h' : Same n S R) :
    Same n S' R := by
  constructor
  · intro W hW hs
    exact h'.1 W (locW_occ h.symm hW hs) hs
  · intro X hX hs
    obtain ⟨W, hW, e⟩ := h'.2 X hX hs
    exact ⟨W, locW_occ h hW (by rw [e.1]; exact hs), e⟩

theorem disk_eq (n : ℕ) : S43.disk ((n : ℝ) + 1) = onSphere (fieldBall n) := by
  unfold onSphere
  rw [points_fieldBall]
  rfl

/-- **The reader.** One function of the local field gives the selected walls inside the ball. -/
theorem exists_reader (hb : S10.U6_1b) (hh : S10.U6_1h) (n : ℕ) (p : Bool) :
    ∃ F : LocalAuxiliaryField (fieldBall n) → AuxiliaryField, Measurable F ∧
      ∀ᵐ J ∂auxiliaryLaw, Same n (walls p J) (walls p (F (localField (fieldBall n) J))) := by
  let U := fieldBall n
  have := P206.auxiliary_standardBorel
  have := P208.localAuxiliary_standardBorel U
  have : Nonempty AuxiliaryField := ⟨Quot.mk _ 0⟩
  have hK : IsExteriorKernel U (exteriorKernel U) :=
    Classical.epsilon_spec (P200.Aux.exists_exteriorKernel U)
  have : IsMarkovKernel (exteriorKernel U) := hK.1
  have h1 := P1069.contained_of hb hh U p
  have h2 := P1069.ae_pair_swap U (R := fun J J' => ∀ W, Occurs (walls p J) W →
    W.loop.trace ⊆ onSphere U → P1069.Occ p J' W) h1
  have h3 : ∀ᵐ x ∂(auxiliaryLaw.map (localField U)).compProd
      ((exteriorKernel U).prod (exteriorKernel U)), Same n (walls p x.2.1) (walls p x.2.2) := by
    filter_upwards [h1, h2] with x h3 h4
    rw [Same, disk_eq]
    refine ⟨h3, fun V hV hVU => ?_⟩
    obtain ⟨W, hW, hs⟩ := h4 V hV hVU
    exact ⟨W, hW, P208.sameWall_symm hs⟩
  obtain ⟨F, hF, h4⟩ := P208.measurable_representative_of_conditional_pairs
    (auxiliaryLaw.map (localField U)) (exteriorKernel U)
    (fun _ J J' => Same n (walls p J) (walls p J')) h3
  rw [← hK.2] at h4
  exact ⟨F, hF, ae_of_ae_map
    ((P203.measurable_localField U).prodMk measurable_id).aemeasurable h4⟩

/-- **From the sphere to the disks.** An almost sure property of the local field and the walls inside
a ball holds for a disk of large radius off a measurable event of small probability. -/
theorem disk_error (hF : S43.U6_1a) {p : Bool} {Q : Measure WallSample} [IsProbabilityMeasure Q]
    (hv : ∀ᵐ x ∂Q, ValidSystem p x.2) (hl : LocalDiskLimit p Q) (n : ℕ)
    (Φ : LocalAuxiliaryField (fieldBall n) → WallSystem → Prop)
    (hc : ∀ j S S', locW n S = locW n S' → Φ j S → Φ j S')
    (hΦ : ∀ᵐ x ∂Q, Φ (localField (fieldBall n) x.1) x.2) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∃ B : Set (Fld (fieldBall R)), MeasurableSet B ∧
      gffLaw (fieldBall R) (fun _ => diskBoundary p false) B ≤ ε ∧
      ∀ h ∉ B, ValidSystem p (signedDiskSystem (fieldBall R) (diskBoundary p false) h) →
        Φ (reduceField commonPeriod (restrictField (fieldBall n) h))
          (signedDiskSystem (fieldBall R) (diskBoundary p false) h) := by
  have := P206.auxiliary_standardBorel
  have := P206.wall_standardBorel
  have := P208.localAuxiliary_standardBorel (fieldBall n)
  have : Nonempty WallSample := ⟨(Quot.mk _ 0, fun _ => none)⟩
  let O := S43.disk ((n : ℝ) + 1)
  let C : LocalAuxiliaryField (fieldBall n) × Measure S10.Wall →
      LocalAuxiliaryField (fieldBall n) × P1064.WallCode := fun y => (y.1, P1064.countCode y.2)
  have hC : Measurable C := measurable_fst.prodMk (P1064.measurable_countCode.comp measurable_snd)
  let Ψ : LocalAuxiliaryField (fieldBall n) × P1064.WallCode → Prop := fun y =>
    ∀ S, ValidSystem p S → P1064.countCode (localWallCounting O S) = y.2 → Φ y.1 S
  have hloc : ∀ {S S' : WallSystem}, ValidSystem p S → ValidSystem p S' →
      P1064.countCode (localWallCounting O S) = P1064.countCode (localWallCounting O S') →
      locW n S = locW n S' := fun {S S'} hS hS' he => Set.ext fun W =>
    ⟨fun hW => ⟨P1064.occurs_of_code hS hS' he W hW.2 hW.1, hW.2⟩,
      fun hW => ⟨P1064.occurs_of_code hS' hS he.symm W hW.2 hW.1, hW.2⟩⟩
  have hQ : ∀ᵐ y ∂(Q.map (sphereLocalReadout n)).map C, Ψ y := by
    rw [Measure.map_map hC (measurable_sphereLocalReadout n)]
    refine ThickPoints.Ha.ae_map_of_ae (hC.comp (measurable_sphereLocalReadout n)) ?_
    filter_upwards [hv, hΦ] with x h1 h2 S hS he
    exact hc _ _ _ (hloc h1 hS he.symm) h2
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hQ)
  have (R : ℕ) : IsFiniteMeasure (mixedDiskLocalLaw p R n) := mixedDiskLocalLaw_finite hF p R n
  have hlim := Lib.N25_2.tendsto_tv_map hC (hl n)
  have h1 := (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_measure_real_of_tv _ _ hlim hNm)
  simp only [Function.comp_def, ENNReal.ofReal_toReal (measure_ne_top _ _), hN0, ENNReal.toReal_zero,
    ENNReal.ofReal_zero] at h1
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  filter_upwards [h1.eventually_le_const hε2, eventually_ge_atTop n] with R hR hn
  have hS := measurable_signedDiskSample hF (fieldBall_boundedDisk R).2 (diskBoundary p false)
  have hD := hC.comp (measurable_diskLocalReadout hn)
  refine ⟨(C ∘ diskLocalReadout R n ∘
    signedDiskSample (fieldBall R) (diskBoundary p false)) ⁻¹' N, (hD.comp hS) hNm, ?_, ?_⟩
  · rw [mixedDiskLocalLaw, Measure.map_map hC (measurable_diskLocalReadout hn),
      Measure.map_apply hD hNm] at hR
    have h2 : (1 / 2 : ℝ≥0∞) * gffLaw (fieldBall R) (fun _ => diskBoundary p false)
        ((C ∘ diskLocalReadout R n ∘
          signedDiskSample (fieldBall R) (diskBoundary p false)) ⁻¹' N) ≤ ε / 2 := by
      refine le_trans ?_ hR
      rw [mixedDiskSamples, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
        Measure.map_apply hS (hD hNm)]
      exact le_self_add
    have h3 := mul_le_mul_right h2 2
    rw [ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top, ← mul_assoc,
      ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul] at h3
    exact h3
  · intro h hh hvh
    by_contra hn'
    exact hh (hN fun hΨ => hn' (hΨ _ hvh rfl))

/-- On the sphere the side means are the boundary heights of the common lift. -/
theorem ae_rep_height (hF : S43.U6_1a) (hb : S10.U6_1b) (hh : S10.U6_1h) (hg : UniversalGibbs)
    (p : Bool) : ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls p J) W → ∀ t, pole ∉ W.side t →
      BoundaryHeight (sideWindow W t) (realSideMean J.rep W t)
        (restrictField (sideWindow W t) J.rep) := by
  have := P206.auxiliary_standardBorel
  have := P206.wall_standardBorel
  have hQ := (hb p).1
  have : IsProbabilityMeasure (preliminaryLaw p) := hQ.1
  have hv : ∀ᵐ x ∂wallCampbell (preliminaryLaw p), x.2.Valid := by
    refine (P208.ae_wallCampbell_iff _ _).2 ?_
    filter_upwards [hQ.2.2.1] with x hx W hW
    exact (hx.1.1 W hW).1
  have hp : ∀ᵐ x ∂wallCampbell (preliminaryLaw p), pole ∉ x.2.loop.trace := by
    refine (P208.ae_wallCampbell_iff _ fun x => pole ∉ x.2.loop.trace).2 ?_
    filter_upwards [P1182.ae_poleNested hF hQ (hg p _ hQ)] with x hx using hx.1
  have hB (t : Side) := (P208.ae_wallCampbell_iff _ _).1
    (lift_boundaryHeight hv (P202.aem_pair hb p) hQ.2.2.2.2.2.2.2.1 hQ.2.2.2.2.2.2.2.2.2 hp t)
  have hL := (P208.ae_wallCampbell_iff _ _).1 hQ.2.2.2.2.2.2.1
  rw [← hQ.2.1]
  refine Lib.N22_1.ae_map_pred_source_sigmaFinite measurable_fst ?_
  filter_upwards [(hh p).1.2.1, hB .left, hB .right, hL, hQ.2.2.1] with x hs hl hr hL hx V hV t ht
  obtain ⟨W, hW, he⟩ := hs.2 V hV
  have hmean : realSideMean x.1.rep V t = realSideMean x.1.rep W t := by
    simp only [realSideMean, P208.sameWall_actualLevel he]
  rw [← P208.sameWall_side he t] at ht
  rw [← sameWall_window he t, hmean]
  refine rep_height (hx.1.1 W hW).1 (hL W hW) ?_
  cases t
  exacts [hl W hW ht, hr W hW ht]

end CriticalFK.P1310
