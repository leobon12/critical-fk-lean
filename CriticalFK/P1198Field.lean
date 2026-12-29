import CriticalFK.P1064Plan

/-! P1198: the field transport by a generator. A chart f of the side g '' V
gives the chart g⁻¹ ∘ f of V, and late sleeves of the two charts correspond. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open IGBlueprint.Lib.SphereRiemann (HoloAt)
open scoped Classical
namespace CriticalFK.P1198
open S10 P801 P203 P1018 P1064 P205

/-- The generator in the plane coordinate. -/
def fwd : Generator → ℂ → ℂ
  | .affine a b _ => fun w => a * w + b
  | .inversion => fun w => w⁻¹

theorem fwd_back (g : Generator) (z : ℂ) : fwd g (g.backCoord z) = z := by
  cases g with
  | affine a b ha => simp [fwd, Generator.backCoord, ha]
  | inversion => exact inv_inv z

theorem back_fwd (g : Generator) (z : ℂ) : g.backCoord (fwd g z) = z := by
  cases g with
  | affine a b ha => simp [fwd, Generator.backCoord, ha]
  | inversion => exact inv_inv z

theorem back_injective (g : Generator) : Function.Injective g.backCoord :=
  Function.LeftInverse.injective (fwd_back g)

theorem back_diff (g : Generator) {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ g.backCoord z := by
  cases g with
  | affine a b ha => exact (differentiableAt_id.sub_const b).const_mul a⁻¹
  | inversion => exact differentiableAt_inv hz

theorem fwd_diff (g : Generator) {z : ℂ} (hz : z ≠ 0) : DifferentiableAt ℂ (fwd g) z := by
  cases g with
  | affine a b ha => exact (differentiableAt_id.const_mul a).add_const b
  | inversion => exact differentiableAt_inv hz

theorem homeo_pt (g : Generator) {w : ℂ} (hw : w ≠ 0) : g.homeo (pt w) = pt (fwd g w) := by
  cases g with
  | affine a b ha => rfl
  | inversion => exact Lib.SphereTopology.invert_pt_of_ne hw

theorem symm_pt (g : Generator) {z : ℂ} (hz : z ≠ 0) :
    g.homeo.symm (pt z) = pt (g.backCoord z) := by
  cases g with
  | affine a b ha =>
    rw [Homeomorph.symm_apply_eq]
    exact congrArg pt (fwd_back (.affine a b ha) z).symm
  | inversion => exact Lib.SphereTopology.invert_pt_of_ne hz

theorem holo_homeo (g : Generator) (z : ℂ) (h : g.homeo (pt z) ≠ pole) :
    HoloAt g.homeo z := by
  cases g with
  | affine a b ha => exact (differentiableAt_id.const_mul a).add_const b
  | inversion =>
    have hz : z ≠ 0 := fun h0 => h (by rw [h0]; exact Lib.SphereTopology.invert_pt_zero)
    refine (differentiableAt_inv hz).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    exact congrArg value (Lib.SphereTopology.invert_pt_of_ne hw)

theorem holo_symm (g : Generator) (z : ℂ) (h : g.homeo.symm (pt z) ≠ pole) :
    HoloAt g.homeo.symm z := by
  cases g with
  | affine a b ha =>
    have he : (value ∘ (Generator.affine a b ha).homeo.symm ∘ pt) =
        fun z => a⁻¹ * (z - b) := by
      funext w
      have h1 : (Generator.affine a b ha).homeo.symm (pt w) = pt (a⁻¹ * (w - b)) := by
        rw [Homeomorph.symm_apply_eq]
        exact congrArg pt (fwd_back (.affine a b ha) w).symm
      exact congrArg value h1
    show DifferentiableAt ℂ _ z
    rw [he]
    exact (differentiableAt_id.sub_const b).const_mul a⁻¹
  | inversion => exact holo_homeo .inversion z h

theorem ext_push (g : Generator) {f : SphereMap} {V : Region} (hf : Extended f disc V) :
    Extended (g.homeo ∘ f) disc (g.homeo '' V) :=
  Lib.N23_1.extended_postcompose hf (holo_homeo g)

theorem ext_back (g : Generator) {f : SphereMap} {V : Region}
    (hf : Extended f disc (g.homeo '' V)) : Extended (g.homeo.symm ∘ f) disc V := by
  have h := Lib.N23_1.extended_postcompose hf (holo_symm g)
  rwa [image_image, show (fun x => g.homeo.symm (g.homeo x)) = id from
    funext fun x => g.homeo.symm_apply_apply x, image_id] at h

theorem jordan_push (g : Generator) {V : Region} (hV : JordanDisk V) :
    JordanDisk (g.homeo '' V) := by
  obtain ⟨f, hf, hi⟩ := hV
  exact ⟨_, ext_push g hf, g.homeo.injective.comp_injOn hi⟩

theorem back_diffOn (g : Generator) : DifferentiableOn ℂ g.backCoord (points deletedPlane) := by
  rw [Lib.N35_1.points_deletedPlane]
  exact fun z hz => (back_diff g hz).differentiableWithinAt

/-- What a lift of the transported field reads: the push `P` of a test, and one
period multiple. -/
def Reads (g : Generator) (h k : PlaneField) (d : ℝ) : Prop :=
  ∃ P : Test deletedPlane → Test (⊤ : Window),
    (∀ φ, tsupport (P φ : ℂ → ℝ) ⊆ g.backCoord '' points deletedPlane) ∧
    (∀ φ, ∀ z ∈ points deletedPlane,
      P φ (g.backCoord z) * ‖deriv g.backCoord z‖ ^ 2 = φ z) ∧
    ∀ φ : Test deletedPlane, k (asTest ⊤ φ) = h (P φ) + d * mass φ

theorem exists_reads (g : Generator) {J : AuxiliaryField} {h k : PlaneField}
    (hh : IsRealLift J h) (hk : ChartLift (chartTransport g J) k) :
    ∃ m : ℤ, Reads g h k ((m : ℝ) * commonPeriod) := by
  have hd := back_diffOn g
  have hi : InjOn g.backCoord (points deletedPlane) := (back_injective g).injOn
  have hm : MapsTo g.backCoord (points deletedPlane) (points (⊤ : Window)) := fun _ _ => trivial
  obtain ⟨P, hs, happ, hint, hval⟩ :=
    Lib.N4_6FieldCompose.pullAdd_rule hd hi hm (continuousOn_const (c := (0 : ℝ)))
  have hr : reduceField commonPeriod J.rep = reduceField commonPeriod h :=
    (Lib.N21_2.reduce_rep commonPeriod_pos J).trans hh.symm
  obtain ⟨i, hi'⟩ := Lib.N21_2.reduce_eq_iff.mp hr.symm
  have hk' : reduceField commonPeriod (pullAdd deletedPlane g.backCoord (fun _ => 0) J.rep) =
      reduceField commonPeriod (restrictField deletedPlane k) := hk.symm
  obtain ⟨j, hj⟩ := Lib.N21_2Fin.reduce_eq_iff.mp hk'
  refine ⟨i + j, P, hs, hval, fun φ => ?_⟩
  have hmass : mass (P φ) = mass φ := by
    simpa only [one_mul, mass] using hint (fun _ => 1) φ
  rw [← Lib.N2_3R.restrictField_apply le_top, hj, Lib.N25_2Pin.shift_apply, happ, hi',
    Lib.N25_2Pin.shift_apply, hmass]
  simp only [zero_mul, integral_zero, add_zero]
  push_cast
  ring

/-- Two coordinates of the same point of the disk, with their derivatives. -/
theorem coord_back (g : Generator) {f : SphereMap} {V : Region}
    (hf : Extended f disc (g.homeo '' V)) {z : ℂ} (hz : z ≠ 0) (hV : pt z ∈ g.homeo '' V) :
    coord (g.homeo.symm ∘ f) (g.backCoord z) = coord f z ∧
      deriv (coord f) z =
        deriv (coord (g.homeo.symm ∘ f)) (g.backCoord z) * deriv g.backCoord z := by
  have hF := ext_back g hf
  have key : ∀ y : ℂ, y ≠ 0 → pt y ∈ g.homeo '' V →
      coord (g.homeo.symm ∘ f) (g.backCoord y) = coord f y := by
    intro y hy hyV
    obtain ⟨h1, h2⟩ := coord_spec hf hyV
    refine coord_eq hF h1 ?_
    rw [Function.comp_apply, h2, symm_pt g hy]
  have hmem : g.backCoord z ∈ flat V := by
    show pt _ ∈ V
    rw [← symm_pt g hz]
    obtain ⟨x, hx, he⟩ := hV
    rwa [← he, g.homeo.symm_apply_apply]
  refine ⟨key z hz hV, ?_⟩
  have hev : coord f =ᶠ[𝓝 z] coord (g.homeo.symm ∘ f) ∘ g.backCoord := by
    filter_upwards [isOpen_ne.mem_nhds hz, (flat_open hf.1.2.1.1).mem_nhds hV] with y hy hyV
    exact (key y hy hyV).symm
  rw [hev.deriv_eq]
  exact deriv_comp z ((coord_diff hF).differentiableAt
    ((flat_open hF.1.2.1.1).mem_nhds hmem)) (back_diff g hz)

/-- Late sleeves of the chart on g '' V are pushed to the sleeves on V. -/
theorem sleeve_push (g : Generator) {f : SphereMap} {V : Region}
    (hf : Extended f disc (g.homeo '' V))
    (hV : frontier (g.homeo '' V) ⊆ onSphere deletedPlane)
    {P : Test deletedPlane → Test (⊤ : Window)}
    (hs : ∀ φ, tsupport (P φ : ℂ → ℝ) ⊆ g.backCoord '' points deletedPlane)
    (hval : ∀ φ, ∀ z ∈ points deletedPlane,
      P φ (g.backCoord z) * ‖deriv g.backCoord z‖ ^ 2 = φ z)
    (θ : ℝ) {ψ : ℝ → ℝ} (hψ : AngularTest ψ) :
    ∀ᶠ n in atTop, ∃ φ : Test deletedPlane,
      asTest ⊤ φ = transportedSleeve ⊤ f θ n ψ ∧
      P φ = transportedSleeve ⊤ (g.homeo.symm ∘ f) θ n ψ := by
  have hF := ext_back g hf
  have hi : InjOn g.backCoord (points deletedPlane) := (back_injective g).injOn
  let O : Window := ⟨g.backCoord '' points deletedPlane,
    SmallGammaGeodesics.CC.isOpen_image_conf deletedPlane.isOpen (back_diffOn g) hi⟩
  have hO : frontier V ⊆ onSphere O := by
    intro x hx
    have h1 : g.homeo x ∈ frontier (g.homeo '' V) := by
      rw [← g.homeo.image_frontier]; exact mem_image_of_mem _ hx
    obtain ⟨z, hz, he⟩ := hV h1
    refine ⟨g.backCoord z, ⟨z, hz, rfl⟩, ?_⟩
    have hz0 : z ≠ 0 := by rwa [Lib.N35_1.points_deletedPlane] at hz
    rw [← symm_pt g hz0, he, g.homeo.symm_apply_apply]
  filter_upwards [P1085.transportedSleeve_formula hf θ hψ,
    P1085.transportedSleeve_formula hF θ hψ,
    P206.transported_support_neighborhood hf deletedPlane hV θ hψ,
    P206.transported_support_neighborhood hF O hO θ hψ] with n h1 h2 h3 h4
  let σ := transportedSleeve ⊤ f θ n ψ
  let φ : Test deletedPlane := ⟨σ, σ.contDiff, σ.hasCompactSupport, h3⟩
  refine ⟨φ, ?_, ?_⟩
  · ext z
    exact Lib.N4_7Inv.asTest_apply_of _ σ.contDiff σ.hasCompactSupport (fun _ _ => mem_univ _) z
  ext w
  by_cases hw : w ∈ g.backCoord '' points deletedPlane
  · obtain ⟨z, hz, rfl⟩ := hw
    have hz0 : z ≠ 0 := by rwa [Lib.N35_1.points_deletedPlane] at hz
    have hne : ‖deriv g.backCoord z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2
      (QuantumZipper.CA.deriv_ne_zero_of_injOn deletedPlane.isOpen (back_diffOn g) hi hz))
    apply mul_right_cancel₀ hne
    rw [hval φ z hz]
    change (transportedSleeve ⊤ f θ n ψ) z = _
    rw [h1, h2]
    dsimp only
    rw [image_disc hf, image_disc hF]
    have hiff : pt (g.backCoord z) ∈ V ↔ pt z ∈ g.homeo '' V := by
      rw [← symm_pt g hz0, g.homeo.image_eq_preimage_symm]; rfl
    by_cases hzV : pt z ∈ g.homeo '' V
    · obtain ⟨e1, e2⟩ := coord_back g hf hz0 hzV
      rw [ite_eq_left hzV, ite_eq_left (hiff.2 hzV), e1, e2, norm_mul]
      ring
    · rw [ite_eq_right hzV, ite_eq_right fun h => hzV (hiff.1 h), zero_mul]
  · rw [image_eq_zero_of_notMem_tsupport fun h => hw (hs φ h),
      image_eq_zero_of_notMem_tsupport fun h => hw (h4 h)]

/-- The constant trace is carried by the generator, up to the period multiple. -/
theorem fullTrace_push (g : Generator) {h k : PlaneField} {d c : ℝ} (hr : Reads g h k d)
    {V : Region} (hV : frontier (g.homeo '' V) ⊆ onSphere deletedPlane)
    (hc : FullTrace h V c) : FullTrace k (g.homeo '' V) (c + d) := by
  obtain ⟨P, hs, hval, happ⟩ := hr
  intro f hf hfi θ ψ hψ
  have h1 := (hc _ (ext_back g hf) (g.homeo.symm.injective.comp_injOn hfi) θ ψ hψ).add_const
    (d * ∫ t, ψ t)
  rw [← add_mul] at h1
  refine h1.congr' ?_
  filter_upwards [sleeve_push g hf hV hs hval θ hψ, mass_sleeve hf θ hψ] with n ⟨φ, e1, e2⟩ hm
  have hm' : mass φ = ∫ t, ψ t := by
    rw [← hm, ← e1]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    exact (Lib.N4_7.asTest_apply (le_top : deletedPlane ≤ ⊤) φ z).symm
  rw [← e1, happ, e2, hm']

end CriticalFK.P1198
