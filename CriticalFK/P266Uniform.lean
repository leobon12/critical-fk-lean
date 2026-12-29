import CriticalFK.P266Flags
import CriticalFK.F01
import CriticalFK.P49NormalizationTopology
import CriticalFK.ST4Finite
import CriticalFK.P191AreaMarks

/-! P266: the conformal structure of ST1 on the flag surface is the one of F01; existence, uniqueness
and continuity (in the marks) of the normalized uniformization. The homeomorphism `S` with the sphere
is a parameter here. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P266
open ST1
open F01 (SidePairing edge corner IsInterior omega triangleCoord)

variable {n : ℕ+} {σ : Rotation n}

/-! Coordinates of a flag. -/

def turnA (b : Bool) : ℂ := if b then omega else 1

theorem turnA_norm (b : Bool) : ‖turnA b‖ = 1 := by
  cases b
  · exact norm_one
  · exact F01.norm_omega

theorem omega_eq : omega = 1 / 2 + (Real.sqrt 3 / 2 : ℝ) * Complex.I := by unfold omega; push_cast; ring

theorem coord_toF (t : ST1.Flag n) (p : ST1.Triangle) :
    triangleCoord (toF t.2 p) = turnA t.2 * orientedCoordinate t p := by
  obtain ⟨d, b⟩ := t
  have h1 : triangleCoordinate p = (p.val.1 : ℂ) + (p.val.2 : ℂ) * omega := by
    unfold triangleCoordinate; rw [omega_eq]
  cases b
  · change (p.val.1 : ℂ) + (p.val.2 : ℂ) * omega = 1 * triangleCoordinate p
    rw [h1, one_mul]
  · change (p.val.2 : ℂ) + (p.val.1 : ℂ) * omega = omega * (starRingEnd ℂ) (triangleCoordinate p)
    have h2 : omega * (starRingEnd ℂ) omega = 1 := by
      have := Complex.mul_conj omega
      rw [Complex.normSq_eq_norm_sq, F01.norm_omega] at this
      simpa using this
    rw [h1]
    simp only [map_add, map_mul, Complex.conj_ofReal]
    linear_combination -(p.val.2 : ℂ) * h2

theorem interior_iff (b : Bool) (p : ST1.Triangle) :
    IsInterior (toF b p) ↔ ∀ i, 0 < barycentric p i := by
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  cases b
  · change (0 < p.val.1 ∧ 0 < p.val.2 ∧ p.val.1 + p.val.2 < 1) ↔
      (0 < 1 - p.val.1 - p.val.2 ∧ 0 < p.val.1 ∧ 0 < p.val.2)
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
  · change (0 < p.val.2 ∧ 0 < p.val.1 ∧ p.val.2 + p.val.1 < 1) ↔
      (0 < 1 - p.val.1 - p.val.2 ∧ 0 < p.val.1 ∧ 0 < p.val.2)
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The interior chart of F01, as a flat chart of ST1. -/
def interiorFlat (σ : Rotation n) (t : ST1.Flag n) : FlatChart σ where
  chart := (flagIso σ).transOpenPartialHomeomorph ((pairing σ).interiorChart (idx t))
  regular := by
    intro x hx hc
    refine ((pairing σ).interiorChart_flat (idx t)).1 (flagIso σ x) hx ?_
    rw [vertices_eq]; exact ⟨x, hc, rfl⟩
  flat := by
    intro u p hx hp
    change (pairing σ).face (idx u) (toF u.2 p) ∈ ((pairing σ).interiorChart (idx t)).source at hx
    have hin := (interior_iff u.2 p).mpr hp
    rw [(pairing σ).interiorChart_source] at hx
    obtain ⟨⟨r, hr⟩, hr'⟩ := hx
    have h1 : (pairing σ).face (idx u) (toF u.2 p) = (pairing σ).face (idx t) r := hr'.symm
    have h2 : u = t := idx.injective (((pairing σ).face_eq_iff_of_interior hin).mp h1).1
    subst h2
    refine ⟨turnA u.2, 0, turnA_norm _, {q | IsInterior (toF u.2 q)},
      F01.isOpen_interior.preimage (toF_continuous u.2), hin, fun q hq => ⟨?_, ?_⟩⟩
    · exact (pairing σ).face_mem_interiorChart (idx u) hq
    · change (pairing σ).interiorChart (idx u) ((pairing σ).face (idx u) (toF u.2 q)) = _
      rw [(pairing σ).interiorChart_apply (idx u) hq, coord_toF, add_zero]

variable (S : (pairing σ).Space ≃ₜ IGBlueprint.Sph)

include S in
theorem conformal_holomorphic (c : ConformalChart σ) :
    (pairing σ).IsHolomorphicChart ((flagIso σ).symm.transOpenPartialHomeomorph c.chart) := by
  intro e he z hz hzc
  refine (pairing σ).holomorphic_flat_of_facewise S
    (U := ((flagIso σ).symm.transOpenPartialHomeomorph c.chart).source)
    (OpenPartialHomeomorph.open_source _) (OpenPartialHomeomorph.continuousOn _) ?_ e he z hz hzc
  intro i p hp hx
  obtain ⟨t, rfl⟩ := idx.surjective i
  have h1 := c.compatible (interiorFlat σ t)
  have hsrc := (pairing σ).face_mem_interiorChart (idx t) hp
  have h2 : triangleCoord p ∈ (interiorFlat σ t).chart.target ∩ (interiorFlat σ t).chart.symm ⁻¹' c.chart.source := by
    rw [← (pairing σ).interiorChart_apply (idx t) hp]
    refine ⟨((pairing σ).interiorChart (idx t)).map_source hsrc, ?_⟩
    change (flagIso σ).symm (((pairing σ).interiorChart (idx t)).symm _) ∈ c.chart.source
    rw [((pairing σ).interiorChart (idx t)).left_inv hsrc]
    exact hx
  exact h1.differentiableAt (((interiorFlat σ t).chart.continuousOn_symm.isOpen_inter_preimage
    (interiorFlat σ t).chart.open_target c.chart.open_source).mem_nhds h2)

include S in
theorem flat_holomorphic (c : FlatChart σ) :
    (pairing σ).IsHolomorphicChart ((flagIso σ).symm.transOpenPartialHomeomorph c.chart) := by
  intro e he z hz hzc
  refine (pairing σ).holomorphic_flat_of_facewise S
    (U := ((flagIso σ).symm.transOpenPartialHomeomorph c.chart).source)
    (OpenPartialHomeomorph.open_source _) (OpenPartialHomeomorph.continuousOn _) ?_ e he z hz hzc
  intro i p hp hx
  obtain ⟨t, rfl⟩ := idx.surjective i
  have back : ∀ q, (flagIso σ).symm ((pairing σ).face (idx t) q) = flagInclusion σ t (ofF t.2 q) := by
    intro q
    rw [Homeomorph.symm_apply_eq, flagIso_apply, toF_ofF]
  have hx' : flagInclusion σ t (ofF t.2 p) ∈ c.chart.source := by rw [← back]; exact hx
  obtain ⟨a, b, -, U, hU, hpU, hq⟩ := c.flat t (ofF t.2 p) hx' ((interior_iff t.2 _).mp (by rwa [toF_ofF]))
  have hA : turnA t.2 ≠ 0 := by rw [← norm_ne_zero_iff, turnA_norm]; exact one_ne_zero
  apply (pairing σ).differentiable_face_chart_of_formula (idx t) hp _ (fun z => a * ((turnA t.2)⁻¹ * z) + b)
  · fun_prop
  · filter_upwards [(hU.preimage (ofF_continuous t.2)).mem_nhds hpU] with q hqU
    change c.chart ((flagIso σ).symm ((pairing σ).face (idx t) q)) = _
    rw [back, (hq _ hqU).2]
    have := coord_toF t (ofF t.2 q)
    rw [toF_ofF] at this
    rw [this, inv_mul_cancel_left₀ hA]

/-- Every holomorphic chart of F01 is a conformal chart of ST1. -/
def holomorphicConformal (d : OpenPartialHomeomorph (pairing σ).Space ℂ)
    (hd : (pairing σ).IsHolomorphicChart d) : ConformalChart σ where
  chart := (flagIso σ).transOpenPartialHomeomorph d
  compatible := fun c => (pairing σ).holomorphicChart_compatible S _ d (flat_holomorphic S c) hd

/-! Spherical coordinates. -/

theorem coordinate_true (q : ST1.Sphere) : sphereCoordinate true q = (sphereValue q)⁻¹ := by
  induction q using OnePoint.rec with
  | infty => change (0 : ℂ) = (0 : ℂ)⁻¹; simp
  | coe w => rfl

theorem coordinate_true' (q : ST1.Sphere) : sphereCoordinate true q = IGBlueprint.value (IGBlueprint.invert q) := by
  induction q using OnePoint.rec with
  | infty => rfl
  | coe w =>
    change w⁻¹ = IGBlueprint.value (if w = 0 then IGBlueprint.pole else IGBlueprint.pt w⁻¹)
    split_ifs with h
    · rw [h, inv_zero]; rfl
    · rfl

theorem sphereCoordinate_differentiable {F : ℂ → ST1.Sphere} {z : ℂ}
    (h : DifferentiableAt ℂ (fun w => QLE.StatementC.coordNear (F z) (F w)) z) (b : Bool)
    (hb : F z ∈ sphereChartDomain b) : DifferentiableAt ℂ (sphereCoordinate b ∘ F) z := by
  by_cases hz : F z = IGBlueprint.pole
  · cases b
    · exact (hb hz).elim
    · simp only [QLE.StatementC.coordNear, ite_eq_left hz] at h
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      exact coordinate_true' (F w)
  · simp only [QLE.StatementC.coordNear, ite_eq_right hz] at h
    cases b
    · exact h
    · have h0 : sphereValue (F z) ≠ 0 := by
        intro h0
        apply hb
        have := MoT.S16C7.pt_value hz
        change F z = sphereZero
        rw [← this]
        change IGBlueprint.pt (sphereValue (F z)) = _
        rw [h0]; rfl
      refine (h.inv h0).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      exact coordinate_true (F w)

theorem conformal_of_atlas (f : (pairing σ).Space ≃ₜ IGBlueprint.Sph)
    (hf : ((pairing σ).complexAtlas S).IsUniformization f) :
    IsConformalUniformization σ ((flagIso σ).trans f) := by
  refine ⟨⟨(flagIso σ).trans f, rfl⟩, fun c => ⟨?_, fun b z hz hb => ?_⟩⟩
  · exact ((flagIso σ).trans f).continuous.comp_continuousOn c.chart.continuousOn_symm
  · exact sphereCoordinate_differentiable
      (hf _ (conformal_holomorphic S c) z hz) b hb

include S in
theorem uniformization_of_conformal (f : FlagSphere σ ≃ₜ ST1.Sphere) (hf : IsConformalUniformization σ f) :
    (pairing σ).IsUniformization ((flagIso σ).symm.trans f) := by
  intro e he z hz
  let c := holomorphicConformal S e (he.holomorphic (pairing σ) S)
  have h := (hf.2 c).2
  have key : ∀ w, ((flagIso σ).symm.trans f) (e.symm w) = (f ∘ c.chart.symm) w := fun _ => rfl
  by_cases hp : (f ∘ c.chart.symm) z = IGBlueprint.pole
  · have h1 := h true z hz (by
      change (f ∘ c.chart.symm) z ≠ sphereZero
      rw [hp]; exact OnePoint.infty_ne_coe _)
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    simp only [key, QLE.StatementC.coordNear, ite_eq_left hp]
    exact (coordinate_true' _).symm
  · have h1 := h false z hz hp
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    simp only [key, QLE.StatementC.coordNear, ite_eq_right hp]
    rfl

/-! Moebius maps in the two libraries. -/

theorem mobius_symm {M : ST2.Sphere ≃ₜ ST2.Sphere} (hM : QLE.StatementC.IsMobius M) : ST2.IsMobius M.symm := by
  obtain ⟨g, hg⟩ := hM
  have h1 : ∀ p, M.symm p = g⁻¹ • p := by
    intro p
    rw [Homeomorph.symm_apply_eq, hg, smul_inv_smul]
  refine ⟨g⁻¹ 0 0, g⁻¹ 0 1, g⁻¹ 1 0, g⁻¹ 1 1, ?_, fun p => ?_⟩
  · rw [← Matrix.det_fin_two]; exact (g⁻¹).det_ne_zero
  · rw [h1]
    induction p using OnePoint.rec with
    | infty => exact OnePoint.smul_infty_eq_ite _
    | coe z => exact OnePoint.smul_some_eq_ite

theorem normalizing_symm_mobius {p : Fin 3 → ST2.Sphere} (hp : ST2.DistinctMarks p) :
    QLE.StatementC.IsMobius (ST2.normalizingMap p).symm := by
  obtain ⟨M, hM, h0, h1, h2⟩ := F01.exists_normalizing_mobius (p 0) (p 1) (p 2)
    (fun h => (by decide : (0 : Fin 3) ≠ 1) (hp h)) (fun h => (by decide : (0 : Fin 3) ≠ 2) (hp h))
    (fun h => (by decide : (1 : Fin 3) ≠ 2) (hp h))
  have h3 : M.symm = ST2.normalizingMap p := by
    apply ST2.normalizingMap_unique hp _ (mobius_symm hM)
    intro i
    rw [Homeomorph.symm_apply_eq]
    fin_cases i
    · exact h0.symm
    · exact h1.symm
    · exact h2.symm
  rw [← h3]; exact hM

theorem target_standard (i : Fin 3) : ST2.standardMarks i = targetMark i := by fin_cases i <;> rfl

/-! The normalized uniformization. -/

theorem exists_atlas_uniformization : ∃ f, ((pairing σ).complexAtlas S).IsUniformization f :=
  ((pairing σ).complexAtlas S).exists_uniformization S

/-- The uniformization with marks `x`, from one fixed uniformization `f`. -/
def normed (f : (pairing σ).Space ≃ₜ IGBlueprint.Sph) (x : MarkTriple σ) : FlagSphere σ ≃ₜ ST1.Sphere :=
  (flagIso σ).trans (f.trans (ST2.normalizingMap fun i => f (flagIso σ (x.val i))).symm)

theorem distinct_images (f : (pairing σ).Space ≃ₜ IGBlueprint.Sph) (x : MarkTriple σ) :
    ST2.DistinctMarks fun i => f (flagIso σ (x.val i)) :=
  f.injective.comp ((flagIso σ).injective.comp x.2)

theorem normed_spec {f : (pairing σ).Space ≃ₜ IGBlueprint.Sph}
    (hf : ((pairing σ).complexAtlas S).IsUniformization f) (x : MarkTriple σ) :
    IsNormalized σ x (normed f x) := by
  have hd := distinct_images f x
  refine ⟨conformal_of_atlas S _ ?_, fun i => ?_⟩
  · intro e he z hz
    exact F01.differentiable_coordNear_postcomp
      (f.continuous.continuousAt.comp (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hz)))
      (hf e he z hz) _ (normalizing_symm_mobius hd)
  · change (ST2.normalizingMap _).symm (f (flagIso σ (x.val i))) = _
    rw [Homeomorph.symm_apply_eq, ← target_standard]
    exact ((ST2.normalizingMap_spec hd).2 i).symm

include S in
theorem normalized_unique (x : MarkTriple σ) {φ ψ : FlagSphere σ → ST1.Sphere}
    (hφ : IsNormalized σ x φ) (hψ : IsNormalized σ x ψ) : φ = ψ := by
  obtain ⟨⟨⟨f, rfl⟩, hf⟩, hf'⟩ := hφ
  obtain ⟨⟨⟨g, rfl⟩, hg⟩, hg'⟩ := hψ
  have h := F01.normalized_uniformization_unique (pairing σ) _ _
    (uniformization_of_conformal S f ⟨⟨f, rfl⟩, hf⟩) (uniformization_of_conformal S g ⟨⟨g, rfl⟩, hg⟩)
    (flagIso σ (x.val 0)) (flagIso σ (x.val 1)) (flagIso σ (x.val 2))
    (by change f ((flagIso σ).symm _) = _; rw [Homeomorph.symm_apply_apply]; exact hf' 0)
    (by change f ((flagIso σ).symm _) = _; rw [Homeomorph.symm_apply_apply]; exact hf' 1)
    (by change f ((flagIso σ).symm _) = _; rw [Homeomorph.symm_apply_apply]; exact hf' 2)
    (by change g ((flagIso σ).symm _) = _; rw [Homeomorph.symm_apply_apply]; exact hg' 0)
    (by change g ((flagIso σ).symm _) = _; rw [Homeomorph.symm_apply_apply]; exact hg' 1)
    (by change g ((flagIso σ).symm _) = _; rw [Homeomorph.symm_apply_apply]; exact hg' 2)
  funext y
  have := congrArg (fun F : (pairing σ).Space ≃ₜ IGBlueprint.Sph => F (flagIso σ y)) h
  change f ((flagIso σ).symm (flagIso σ y)) = g ((flagIso σ).symm (flagIso σ y)) at this
  rwa [Homeomorph.symm_apply_apply] at this

theorem normed_continuous (f : (pairing σ).Space ≃ₜ IGBlueprint.Sph) :
    Continuous fun y : MarkTriple σ × FlagSphere σ => normed f y.1 y.2 := by
  have h1 : Continuous fun y : MarkTriple σ × FlagSphere σ =>
      ((⟨fun i => f (flagIso σ (y.1.val i)), distinct_images f y.1⟩, f (flagIso σ y.2)) :
        P49.DistinctTriple × ST2.Sphere) := by
    refine Continuous.prodMk (Continuous.subtype_mk (continuous_pi fun i => ?_) _) ?_
    · exact f.continuous.comp ((flagIso σ).continuous.comp ((continuous_apply i).comp
        (continuous_subtype_val.comp continuous_fst)))
    · exact f.continuous.comp ((flagIso σ).continuous.comp continuous_snd)
  exact P49.continuous_normalizingMap_inverse_eval.comp h1

end CriticalFK.P266
