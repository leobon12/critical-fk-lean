import CriticalFK.P1315Flags
import CriticalFK.P1315Sphere

/-! P1315: the map between two families of flags with the same incidences is conformal or anticonformal
near every covered point which is not a corner. -/
noncomputable section
open Set Topology Filter
open scoped Classical
namespace CriticalFK.P1315
open ST1 P266
open F01 (IsInterior triangleCoord omega)
open IGBlueprint (pt pole)

variable {n m : ℕ+} {σ : Rotation n} {σ' : Rotation m}

/-- The abstract surface with its uniformization. -/
def surf (u : FlagSphere σ ≃ₜ ST1.Sphere) : (pairing σ).Space ≃ₜ IGBlueprint.Sph := (flagIso σ).symm.trans u

theorem val_differentiable (u : FlagSphere σ ≃ₜ ST1.Sphere) (hu : IsConformalUniformization σ u)
    (e : OpenPartialHomeomorph (pairing σ).Space ℂ) (he : (pairing σ).IsFlatChart e) {z : ℂ}
    (hz : z ∈ e.target) (hp : surf u (e.symm z) ≠ pole) :
    DifferentiableAt ℂ (fun w => P30.val (surf u (e.symm w))) z := by
  have h := uniformization_of_conformal (surf u) u hu e he z hz
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  change _ = QLE.StatementC.coordNear (surf u (e.symm z)) _
  unfold QLE.StatementC.coordNear
  rw [ite_eq_right hp]; rfl

/-- The coordinate of a flat chart is holomorphic in the uniformizing coordinate. -/
theorem flat_back (u : FlagSphere σ ≃ₜ ST1.Sphere) (hu : IsConformalUniformization σ u)
    (e : OpenPartialHomeomorph (pairing σ).Space ℂ) (he : (pairing σ).IsFlatChart e) {z : ℂ}
    (hz : (surf u).symm (pt z) ∈ e.source) :
    DifferentiableAt ℂ (fun w => e ((surf u).symm (pt w))) z := by
  set k : ℂ → ℂ := fun w => e ((surf u).symm (pt w)) with hk
  have hback : ∀ w, (surf u).symm (pt w) ∈ e.source → e.symm (k w) = (surf u).symm (pt w) :=
    fun w hw => e.left_inv hw
  have hc : Continuous fun w : ℂ => (surf u).symm (pt w) :=
    (surf u).symm.continuous.comp P30.isOpenEmbedding_pt.continuous
  have hkc : ContinuousAt k z := ContinuousAt.comp (f := fun w : ℂ => (surf u).symm (pt w)) (g := e) (x := z)
    (e.continuousAt hz) hc.continuousAt
  let U : Set ℂ := e.target ∩ e.symm ⁻¹' ((surf u) ⁻¹' {pole}ᶜ)
  have hU : IsOpen U := e.continuousOn_symm.isOpen_inter_preimage e.open_target
    (isOpen_compl_singleton.preimage (surf u).continuous)
  let f : ℂ → ℂ := fun w => P30.val (surf u (e.symm w))
  have hf : DifferentiableOn ℂ f U := fun w hw =>
    (val_differentiable u hu e he hw.1 hw.2).differentiableWithinAt
  have hi : InjOn f U := fun a ha b hb h => by
    have h1 := (surf u).injective (val_injOn ha.2 hb.2 h)
    rw [← e.right_inv ha.1, h1, e.right_inv hb.1]
  have hzU : k z ∈ U := by
    refine ⟨e.map_source hz, ?_⟩
    change surf u (e.symm (k z)) ≠ pole
    rw [hback z hz, Homeomorph.apply_symm_apply]; exact OnePoint.coe_ne_infty z
  have hd := (hf.differentiableAt (hU.mem_nhds hzU)).hasDerivAt
  refine (hd.of_local_left_inverse hkc (QuantumZipper.CA.deriv_ne_zero_of_injOn hU hf hi hzU) ?_).differentiableAt
  filter_upwards [hc.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hz)] with w hw
  change P30.val (surf u (e.symm (k w))) = w
  rw [hback w hw, Homeomorph.apply_symm_apply]; rfl

theorem coord_flipT (q : F01.Triangle) :
    triangleCoord (flipT q) = omega * (starRingEnd ℂ) (triangleCoord q) := by
  have h2 : omega * (starRingEnd ℂ) omega = 1 := by
    have := Complex.mul_conj omega
    rw [Complex.normSq_eq_norm_sq, F01.norm_omega] at this
    simpa using this
  change (q.val.2 : ℂ) + (q.val.1 : ℂ) * omega = omega * (starRingEnd ℂ) ((q.val.1 : ℂ) + (q.val.2 : ℂ) * omega)
  simp only [map_add, map_mul, Complex.conj_ofReal]
  linear_combination -(q.val.2 : ℂ) * h2

/-- Near an interior point every coordinate is the coordinate of an interior point. -/
theorem interior_near {q : F01.Triangle} (hq : IsInterior q) :
    ∀ᶠ w in 𝓝 (triangleCoord q), ∃ r : F01.Triangle, IsInterior r ∧ triangleCoord r = w := by
  filter_upwards [F01.interiorCoord_openEmbedding.isOpen_range.mem_nhds ⟨⟨q, hq⟩, rfl⟩] with w hw
  obtain ⟨r, rfl⟩ := hw
  exact ⟨r.1, r.2, rfl⟩

theorem interior_symm (t : ST1.Flag n) {r : F01.Triangle} (hr : IsInterior r) :
    ((pairing σ).interiorChart (idx t)).symm (triangleCoord r) = (pairing σ).face (idx t) r := by
  rw [← (pairing σ).interiorChart_apply (idx t) hr]
  exact ((pairing σ).interiorChart (idx t)).left_inv ((pairing σ).face_mem_interiorChart (idx t) hr)

theorem symm_face (t : ST1.Flag n) (r : F01.Triangle) :
    (flagIso σ).symm ((pairing σ).face (idx t) r) = flagInclusion σ t (ofF t.2 r) := by
  rw [Homeomorph.symm_apply_eq, flagIso_apply, toF_ofF]

theorem toF_flip {a b : Bool} (h : a ≠ b) (r : F01.Triangle) : toF a (ofF b r) = flipT r := by
  cases a <;> cases b <;> first | exact absurd rfl h | rfl

/-- In one flag: the second uniformization read through the first flag. -/
theorem face_diff (u' : FlagSphere σ' ≃ₜ ST1.Sphere) (hu' : IsConformalUniformization σ' u')
    (t' : ST1.Flag m) {q : F01.Triangle} (hq : IsInterior q)
    (hp : u' (flagInclusion σ' t' (ofF t'.2 q)) ≠ pole) :
    DifferentiableAt ℂ (fun w => P30.val (surf u' (((pairing σ').interiorChart (idx t')).symm w)))
      (triangleCoord q) := by
  refine val_differentiable u' hu' _ ((pairing σ').interiorChart_flat (idx t')) ?_ ?_
  · rw [← (pairing σ').interiorChart_apply (idx t') hq]
    exact ((pairing σ').interiorChart (idx t')).map_source ((pairing σ').face_mem_interiorChart _ hq)
  · rw [interior_symm t' hq]
    change u' ((flagIso σ').symm _) ≠ pole
    rwa [symm_face]

theorem flip_interior {q : F01.Triangle} (h : IsInterior q) : IsInterior (flipT q) :=
  ⟨h.2.1, h.1, by have := h.2.2; change q.val.2 + q.val.1 < 1; linarith⟩

section Move
variable {J : Type} [Finite J] {τ : J → ST1.Flag n} {τ' : J → ST1.Flag m}

omit [Finite J] in
theorem facewise (h : Keeps σ σ' τ τ') (u' : FlagSphere σ' ≃ₜ ST1.Sphere)
    (hu' : IsConformalUniformization σ' u') (j : J) {q : F01.Triangle} (hq : IsInterior q)
    (hp : u' (move σ' τ τ' ((flagIso σ).symm ((pairing σ).face (idx (τ j)) q))) ≠ pole) :
    ((τ j).2 = (τ' j).2 → DifferentiableAt ℂ (fun w => P30.val (u' (move σ' τ τ' ((flagIso σ).symm
      (((pairing σ).interiorChart (idx (τ j))).symm w))))) (triangleCoord q)) ∧
    ((τ j).2 ≠ (τ' j).2 → DifferentiableAt ℂ (fun w => (starRingEnd ℂ) (P30.val (u' (move σ' τ τ'
      ((flagIso σ).symm (((pairing σ).interiorChart (idx (τ j))).symm w)))))) (triangleCoord q)) := by
  rw [symm_face, move_apply h] at hp
  have hval : ∀ r : F01.Triangle, IsInterior r → move σ' τ τ' ((flagIso σ).symm
      (((pairing σ).interiorChart (idx (τ j))).symm (triangleCoord r))) =
      flagInclusion σ' (τ' j) (ofF (τ j).2 r) := fun r hr => by
    rw [interior_symm (τ j) hr, symm_face, move_apply h]
  constructor
  · intro hb
    refine (face_diff u' hu' (τ' j) hq (by rwa [← hb])).congr_of_eventuallyEq ?_
    filter_upwards [interior_near hq] with w hw
    obtain ⟨r, hr, rfl⟩ := hw
    rw [hval r hr, interior_symm (τ' j) hr]
    change _ = P30.val (u' ((flagIso σ').symm _))
    rw [symm_face, hb]
  · intro hb
    have hfl : ∀ r : F01.Triangle, ofF (τ' j).2 (flipT r) = ofF (τ j).2 r := fun r => by
      rw [← toF_flip (Ne.symm hb) r, ofF_toF]
    have h1 := face_diff u' hu' (τ' j) (flip_interior hq) (by rwa [hfl])
    rw [coord_flipT] at h1
    have h2 : DifferentiableAt ℂ (fun w => P30.val (surf u' (((pairing σ').interiorChart
        (idx (τ' j))).symm (omega * w)))) ((starRingEnd ℂ) (triangleCoord q)) :=
      DifferentiableAt.comp (g := fun w => P30.val (surf u' (((pairing σ').interiorChart
        (idx (τ' j))).symm w))) (f := fun w : ℂ => omega * w) _ h1 (by fun_prop)
    have h3 := h2.conj_conj
    rw [Complex.conj_conj] at h3
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [interior_near hq] with w hw
    obtain ⟨r, hr, rfl⟩ := hw
    rw [hval r hr]
    change _ = (starRingEnd ℂ) (P30.val (surf u' (((pairing σ').interiorChart
        (idx (τ' j))).symm (omega * (starRingEnd ℂ) (triangleCoord r)))))
    rw [← coord_flipT, interior_symm (τ' j) (flip_interior hr)]
    change _ = (starRingEnd ℂ) (P30.val (u' ((flagIso σ').symm _)))
    rw [symm_face, hfl]

theorem local_conf (h : Keeps σ σ' τ τ') (h' : Keeps σ' σ τ' τ)
    (u : FlagSphere σ ≃ₜ ST1.Sphere) (hu : IsConformalUniformization σ u)
    (u' : FlagSphere σ' ≃ₜ ST1.Sphere) (hu' : IsConformalUniformization σ' u')
    {O : Set (FlagSphere σ)} (hO : IsOpen O)
    (hcov : ∀ t : ST1.Flag n, (range (flagInclusion σ t) ∩ O).Nonempty → ∃ j, τ j = t)
    {z : ℂ} (hz : u.symm (pt z) ∈ O) (hcone : u.symm (pt z) ∉ conePoints σ)
    (hpole : u' (move σ' τ τ' (u.symm (pt z))) ≠ pole) :
    ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧
      (DifferentiableOn ℂ (fun w => P30.val (u' (move σ' τ τ' (u.symm (pt w))))) V ∨
        DifferentiableOn ℂ (fun w => starRingEnd ℂ (P30.val (u' (move σ' τ τ' (u.symm (pt w)))))) V) := by
  set x := u.symm (pt z) with hx
  have hOr : O ⊆ region σ τ := fun y hy => by
    obtain ⟨t, p, rfl⟩ := exists_flag y
    obtain ⟨j, rfl⟩ := hcov t ⟨_, ⟨p, rfl⟩, hy⟩
    exact mem_iUnion.2 ⟨j, p, rfl⟩
  have hmc := (move_continuousOn h).mono hOr
  -- the part near `x` which meets only the flags at `x`
  let U : Set (FlagSphere σ) := (O ∩ (move σ' τ τ') ⁻¹' (u' ⁻¹' {pole}ᶜ)) ∩
    (⋃ t : {t : ST1.Flag n // x ∉ range (flagInclusion σ t)}, range (flagInclusion σ t.1))ᶜ
  have hU : IsOpen U := (hmc.isOpen_inter_preimage hO (isOpen_compl_singleton.preimage u'.continuous)).inter
    (isClosed_iUnion_of_finite (s := fun t : {t : ST1.Flag n // x ∉ range (flagInclusion σ t)} =>
      range (flagInclusion σ t.1)) fun t => range_closed t.1).isOpen_compl
  have hxU : x ∈ U := ⟨⟨hz, hpole⟩, by
    rw [mem_compl_iff, mem_iUnion]; rintro ⟨t, ht⟩; exact t.2 ht⟩
  obtain ⟨t0, p0, h0⟩ := exists_flag x
  obtain ⟨j0, rfl⟩ := hcov t0 ⟨_, ⟨p0, rfl⟩, h0 ▸ hz⟩
  have hreg := regular_of_notMem (h0 ▸ hcone)
  have hflags : ∀ t p, flagInclusion σ t p ∈ U → ∃ j, τ j = t ∧
      ((τ j).2 = (τ' j).2 ↔ (τ j0).2 = (τ' j0).2) := by
    intro t p ht
    obtain ⟨j, rfl⟩ := hcov t ⟨_, ⟨p, rfl⟩, ht.1.1⟩
    refine ⟨j, rfl, ?_⟩
    have h1 : x ∈ range (flagInclusion σ (τ j)) := by
      by_contra hn
      exact ht.2 (mem_iUnion.2 ⟨⟨_, hn⟩, p, rfl⟩)
    obtain ⟨p1, h1⟩ := h1
    have h2 := incl_snd (h1.trans h0.symm)
    subst h2
    exact parity h h' hreg (h1.trans h0.symm)
  -- in the flat charts
  let S := surf u
  let V' : Set (pairing σ).Space := (flagIso σ).symm ⁻¹' U
  have hV' : IsOpen V' := hU.preimage (flagIso σ).symm.continuous
  have hcont : ContinuousOn (fun y => P30.val (u' (move σ' τ τ' ((flagIso σ).symm y)))) V' := by
    intro y hy
    have a1 : ContinuousAt (move σ' τ τ') ((flagIso σ).symm y) := hmc.continuousAt (hO.mem_nhds hy.1.1)
    have a2 : ContinuousAt P30.val (u' (move σ' τ τ' ((flagIso σ).symm y))) := P30.continuousAt_val hy.1.2
    have a3 : ContinuousAt (fun y => move σ' τ τ' ((flagIso σ).symm y)) y :=
      ContinuousAt.comp (f := (flagIso σ).symm) a1 (flagIso σ).symm.continuous.continuousAt
    have a4 : ContinuousAt (fun y => u' (move σ' τ τ' ((flagIso σ).symm y))) y :=
      u'.continuous.continuousAt.comp a3
    exact (ContinuousAt.comp (f := fun y => u' (move σ' τ τ' ((flagIso σ).symm y))) a2 a4).continuousWithinAt
  have hnv : flagIso σ x ∉ (pairing σ).vertices := by
    rw [vertices_eq]; rintro ⟨y, hy, he⟩; exact hcone ((flagIso σ).injective he ▸ hy)
  obtain ⟨e, he, hxe⟩ := F01.exists_flatChart (pairing σ) ⟨S⟩ _ hnv
  let W : Set ℂ := (fun w => S.symm (pt w)) ⁻¹' (e.source ∩ V')
  have hW : IsOpen W := (e.open_source.inter hV').preimage
    (S.symm.continuous.comp P30.isOpenEmbedding_pt.continuous)
  have hzW : z ∈ W := ⟨hxe, by
    change (flagIso σ).symm (flagIso σ x) ∈ U; rwa [Homeomorph.symm_apply_apply]⟩
  have finish : ∀ F : ST1.Sphere → ℂ, ContinuousOn (fun y => F (u' (move σ' τ τ' ((flagIso σ).symm y)))) V' →
      (∀ (i : Fin (cnt n)) (p : F01.Triangle), IsInterior p → (pairing σ).face i p ∈ V' →
        DifferentiableAt ℂ (fun w => F (u' (move σ' τ τ' ((flagIso σ).symm
          (((pairing σ).interiorChart i).symm w))))) (triangleCoord p)) →
      DifferentiableOn ℂ (fun w => F (u' (move σ' τ τ' (u.symm (pt w))))) W := by
    intro F hF hd w hw
    have h1 := (pairing σ).holomorphic_flat_of_facewise S hV' hF hd e he (e (S.symm (pt w)))
      (e.map_source hw.1) (by rw [e.left_inv hw.1]; exact hw.2)
    have h2 := flat_back u hu e he hw.1
    have h3 := DifferentiableAt.comp (f := fun w => e (S.symm (pt w))) w h1 h2
    refine (h3.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hW.mem_nhds hw] with v hv
    change _ = F (u' (move σ' τ τ' ((flagIso σ).symm (e.symm (e (S.symm (pt v)))))))
    rw [e.left_inv hv.1]
    change _ = F (u' (move σ' τ τ' ((flagIso σ).symm (flagIso σ (u.symm (pt v))))))
    rw [Homeomorph.symm_apply_apply]
  have hdata : ∀ (i : Fin (cnt n)) (p : F01.Triangle), (pairing σ).face i p ∈ V' → ∃ j, idx (τ j) = i ∧
      ((τ j).2 = (τ' j).2 ↔ (τ j0).2 = (τ' j0).2) ∧
      u' (move σ' τ τ' ((flagIso σ).symm ((pairing σ).face (idx (τ j)) p))) ≠ pole := by
    intro i p hp
    obtain ⟨t, rfl⟩ := idx.surjective i
    have hp' : flagInclusion σ t (ofF t.2 p) ∈ U := by rw [← symm_face]; exact hp
    obtain ⟨j, rfl, hj⟩ := hflags t _ hp'
    exact ⟨j, rfl, hj, hp.1.2⟩
  refine ⟨W, hW, hzW, ?_⟩
  by_cases hb : (τ j0).2 = (τ' j0).2
  · refine Or.inl (finish P30.val hcont fun i p hp hi => ?_)
    obtain ⟨j, rfl, hj, hne⟩ := hdata i p hi
    exact (facewise h u' hu' j hp hne).1 (hj.2 hb)
  · refine Or.inr (finish (fun y => starRingEnd ℂ (P30.val y))
      (Complex.continuous_conj.comp_continuousOn hcont) fun i p hp hi => ?_)
    obtain ⟨j, rfl, hj, hne⟩ := hdata i p hi
    exact (facewise h u' hu' j hp hne).2 fun h => hb (hj.1 h)

/-- **The chart between two flag surfaces with the same retained flags.** -/
theorem move_chart (h : Keeps σ σ' τ τ') (h' : Keeps σ' σ τ' τ)
    (u : FlagSphere σ ≃ₜ ST1.Sphere) (hu : IsConformalUniformization σ u)
    (u' : FlagSphere σ' ≃ₜ ST1.Sphere) (hu' : IsConformalUniformization σ' u')
    {O : Set (FlagSphere σ)} (hO : IsOpen O)
    (hcov : ∀ t : ST1.Flag n, (range (flagInclusion σ t) ∩ O).Nonempty → ∃ j, τ j = t) :
    ∃ c : P30.ConfChart S15.roundArea S15.roundArea (u.symm ⁻¹' O)
      ((fun y => u' (move σ' τ τ' (u.symm y))) '' (u.symm ⁻¹' O)),
      ∀ y ∈ u.symm ⁻¹' O, c.g y = u' (move σ' τ τ' (u.symm y)) := by
  have hOr : O ⊆ region σ τ := fun y hy => by
    obtain ⟨t, p, rfl⟩ := exists_flag y
    obtain ⟨j, rfl⟩ := hcov t ⟨_, ⟨p, rfl⟩, hy⟩
    exact mem_iUnion.2 ⟨j, p, rfl⟩
  refine conf_chart (hO.preimage u.symm.continuous) ?_ ?_ (D := u '' conePoints σ)
    (conePoints_countable.image u) ?_
  · exact u'.continuous.comp_continuousOn
      ((move_continuousOn h).comp u.symm.continuous.continuousOn fun y hy => hOr hy)
  · intro a ha b hb e
    have h1 := congrArg (move σ τ' τ) (u'.injective e)
    rw [move_move h h' (hOr ha), move_move h h' (hOr hb)] at h1
    exact u.symm.injective h1
  · intro z hz hD hp
    exact local_conf h h' u hu u' hu' hO hcov hz
      (fun hc => hD ⟨_, hc, u.apply_symm_apply _⟩) hp

end Move
end CriticalFK.P1315
