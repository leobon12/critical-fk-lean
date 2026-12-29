import CriticalFK.P472Exact

/-! P472, part 47: the physical data give exact contacts and simple rims. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal
namespace CriticalFK.P472
open S07
open P144 (RadiusBounds flp plc model)
open P149 (regularCarrier boundaryPiece boundaryImage regularImage)

variable {v : CornerPath} {β : Side → ℝ → ℂ} {T : ℝ≥0 → ℂ} {F : ℕ → ℂ → ℂ} {U : ℕ → Set ℂ} {ℓ : ℕ → ℝ → ℂ} {R : ℕ → ℝ}

section
variable (P : Phys v β T F U ℓ) (h : RadiusBounds v R) {H : ℂ ≃ₜ ℂ} {K : ℕ → ℂ ≃ₜ ℂ} (M : Homs P.reg h β ℓ H K)
include M

theorem occ_skel (u : Occurrence v) : (OnePoint.some (plc P.reg h u) : AuxiliarySphere) ∈ auxiliarySkeleton v (model P.reg h) := by
  refine Or.inr ⟨_, ?_, rfl⟩
  rcases P144.occ_cases P.reg h u with hu | ⟨t, hu, e⟩ | ⟨hu, e⟩ | ⟨n, t, κ, hn, hκ, hx, e⟩
  · left; left; rw [hu.2]; simp
  · left; right; rw [e]; exact ⟨t, ⟨zero_le, ((P142.lt_life P.reg).1 hu.1).le⟩, rfl⟩
  · left; left
    rw [mem_compl_iff, mem_ball_zero_iff, e, P144.norm_flp, Complex.norm_exp_ofReal_mul_I]; exact lt_irrefl _
  · right
    have h1 := P144.rim_inside hn hκ hx
    refine mem_iUnion.2 ⟨n, ?_⟩
    rw [disk_eq P.reg h hn, mem_closedBall, dist_eq_norm]
    exact (rim_on P.reg h hn (u := u.val.2) ⟨h1.1.le, h1.2.1.le⟩).le

/-- The carrier map on a boundary piece has totally disconnected fibres. -/
theorem piece_fibre (n : ℕ) (y : AuxiliarySphere) :
    IsTotallyDisconnected {b : boundaryPiece v (model P.reg h) n | Gm P h H K (OnePoint.some b.val) = y} := by
  have sub : ∀ {X : Type} [TopologicalSpace X] {s : Set X}, s.Subsingleton → IsTotallyDisconnected s :=
    fun hs t ht _ => hs.anti ht
  match n with
  | 0 =>
    refine sub fun b hb c hc => Subtype.ext (H.injective ?_)
    have h1 : ∀ b : boundaryPiece v (model P.reg h) 0, carr P.reg h T F H (fun n => K n) b.val = H b.val := fun b =>
      carr_out P h M (mem_sphere_zero_iff_norm.1 b.2).ge
    rw [← h1, ← h1]
    exact OnePoint.coe_injective (hb.trans hc.symm)
  | 1 =>
    refine sub fun b hb c hc => ?_
    obtain ⟨_, s, hs, rfl⟩ := b
    obtain ⟨_, t, ht, rfl⟩ := c
    have h1 : carr P.reg h T F H (fun n => K n) (diameterPoint v s) = carr P.reg h T F H (fun n => K n) (diameterPoint v t) :=
      OnePoint.coe_injective (hb.trans hc.symm)
    rw [carr_diam P h M hs.2, carr_diam P h M ht.2] at h1
    exact Subtype.ext (congrArg (diameterPoint v) (P.inj hs ht h1))
  | m + 2 =>
    by_cases hj : ∃ j, jumpEnumeration v m = some j
    · obtain ⟨j, hj⟩ := hj
      have hcl := (P149.tangentDisk_isCompact v (model P.reg h) m).isClosed
      have hmem : ∀ b : boundaryPiece v (model P.reg h) (m + 2), b.val ∈ tangentDisk v (model P.reg h) m := fun b => hcl.frontier_subset b.2
      induction y using OnePoint.rec with
      | infty =>
        refine sub fun b hb _ _ => absurd hb (OnePoint.coe_ne_infty _)
      | coe p =>
        have hC := P.cht m j hj
        have hN : Noncollapsed (F m) := ⟨hC.cont, hC.diff, hC.bij.injOn⟩
        have h1 := P149.noncollapsed_fiber_totallyDisconnected hN p
        refine isTotallyDisconnected_of_image (f := fun b : boundaryPiece v (model P.reg h) (m + 2) => K m (dc P.reg h m b.val))
          ((K m).continuous.comp ((dc_cont P.reg h m).comp continuous_subtype_val)).continuousOn
          (fun b c e => Subtype.ext (dc_inj P.reg h hj ((K m).injective e))) ?_
        intro t ht hc
        refine h1 t (ht.trans ?_) hc
        rintro _ ⟨b, hb, rfl⟩
        refine ⟨mem_closedBall_zero_iff.2 ((M.kn m j hj _).trans_le ((dc_mem P.reg h hj _).2 (hmem b))), ?_⟩
        have h2 : carr P.reg h T F H (fun n => K n) b.val = p := OnePoint.coe_injective hb
        rwa [carr_disk P h M (hmem b)] at h2
    · refine sub fun b _ _ _ => absurd ?_ hj
      exact disk_some ((P149.tangentDisk_isCompact v (model P.reg h) m).isClosed.frontier_subset b.2)

/-- **The physical homeomorphism.** -/
theorem exists_homeo : ∃ E : AuxiliaryQuotient v (model P.reg h) ≃ₜ AuxiliarySphere,
    ∀ u : Occurrence v, E (auxiliaryProjection v (model P.reg h) ((model P.reg h).occurrence u)) = OnePoint.some (β u.val.1 u.val.2) := by
  have hC := P144.model_tangent P.reg h
  have hS := P144.primeSide P.reg h P.pol
  have hM := P144.moore P.reg h P.pol
  obtain ⟨e⟩ := P144.quotient_sphere_of_moore hM
  letI : T2Space (AuxiliaryQuotient v (model P.reg h)) := e.symm.t2Space
  have o1 := P144.inj_outer P.reg h P.pol
  have o2 := P144.inj_diameter P.reg h P.pol
  have o3 := P144.inj_rim P.reg h P.pol
  obtain ⟨f, ⟨hf, hfg⟩, -⟩ := P149.descend_skeleton hC hM e (fun x => Gm P h H K x.val) (gm_cont P h M).domRestrict
    fun x y hr => gm_const P h M x.2 y.2 hr
  have hfg' : ∀ x ∈ auxiliarySkeleton v (model P.reg h), f (auxiliaryProjection v (model P.reg h) x) = Gm P h H K x := fun x hx => hfg ⟨x, hx⟩
  have hreg : ∀ x ∈ regularImage v (model P.reg h), P37.SingletonRegularAt f x := by
    rintro _ ⟨x, hx, rfl⟩
    have gen : ∀ {W V : Set AuxiliarySphere}, x ∈ W → W ⊆ regularCarrier v (model P.reg h) → IsOpen W → IsOpen V → (E : W ≃ₜ V) →
        (∀ x : W, (E x).val = Gm P h H K x.val) → P37.SingletonRegularAt f (auxiliaryProjection v (model P.reg h) x) :=
      fun {W V} hxW hW hWo hV E hE => P149.singletonRegularAt_of_carrier isQuotientMap_quotient_mk' (P149.auxiliarySkeleton_surjects hM)
        (hW.trans (reg_skel P h M)) hWo hV (fun y hy => P149.regular_source_fiber hS (hW hy)) E hfg' hE
        (fun y hy z hz k => gm_global P h M (hW hy) hz k) hxW
    by_cases k : x ∈ ((OnePoint.some '' closedBall (0 : ℂ) 1)ᶜ : Set (OnePoint ℂ))
    · refine gen k ?_ out_open (H.onePointCongr.isOpenMap _ out_open) (H.onePointCongr.image _) fun y => (gm_out P h M y.2).symm
      intro y hy
      induction y using OnePoint.rec with
      | infty => exact Or.inl (Or.inl rfl)
      | coe z => exact Or.inl (Or.inr ⟨z, fun hz => hy ⟨z, hz, rfl⟩, rfl⟩)
    · have hx' : ∃ n, x ∈ (OnePoint.some '' interior (tangentDisk v (model P.reg h) n) : Set (OnePoint ℂ)) := by
        rcases hx with (hx | ⟨z, hz, rfl⟩) | hx
        · exact absurd (by rw [show x = OnePoint.infty from hx]; simp) k
        · refine absurd ?_ k
          rintro ⟨w, hw, e'⟩
          rw [OnePoint.coe_injective e'] at hw; exact hz hw
        · exact mem_iUnion.1 hx
      obtain ⟨n, hn⟩ := hx'
      have hO := gm_open P h M (n := n)
      exact gen hn (fun x hx => Or.inr (mem_iUnion.2 ⟨n, hx⟩)) (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_interior) hO.isOpen_range
        hO.isEmbedding.toHomeomorph fun y => rfl
  have hzero : ∀ y n, IsTotallyDisconnected (boundaryImage v (model P.reg h) n ∩ f ⁻¹' {y}) := fun y n => by
    have hinj : InjOn (auxiliaryProjection v (model P.reg h) ∘ OnePoint.some) (boundaryPiece v (model P.reg h) n) := by
      match n with
      | 0 => exact o1
      | 1 =>
        rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ k
        exact congrArg (diameterPoint v) (o2 hs ht k)
      | m + 2 => exact o3 m
    have hskel : ∀ b ∈ boundaryPiece v (model P.reg h) n, (OnePoint.some b : AuxiliarySphere) ∈ auxiliarySkeleton v (model P.reg h) := by
      intro b hb
      match n with
      | 0 =>
        refine Or.inr ⟨b, Or.inl (Or.inl ?_), rfl⟩
        rw [mem_compl_iff, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hb]; exact lt_irrefl _
      | 1 => exact Or.inr ⟨b, Or.inl (Or.inr hb), rfl⟩
      | m + 2 => exact Or.inr ⟨b, Or.inr (mem_iUnion.2 ⟨m, (P149.tangentDisk_isCompact v _ m).isClosed.frontier_subset hb⟩), rfl⟩
    have : CompactSpace (boundaryPiece v (model P.reg h) n) := isCompact_iff_compactSpace.1 (P149.boundaryPiece_isCompact v _ n)
    let ι : boundaryPiece v (model P.reg h) n → AuxiliaryQuotient v (model P.reg h) := fun b => auxiliaryProjection v (model P.reg h) (OnePoint.some b.val)
    have hι : Continuous ι := (P149.auxiliaryProjection_continuous v _).comp (OnePoint.continuous_coe.comp continuous_subtype_val)
    have hE : IsEmbedding ι := (hι.isClosedEmbedding fun b c k => Subtype.ext (hinj b.2 c.2 k)).isEmbedding
    have e' : boundaryImage v (model P.reg h) n ∩ f ⁻¹' {y} = ι '' {b | Gm P h H K (OnePoint.some b.val) = y} := by
      ext q
      constructor
      · rintro ⟨⟨_, ⟨b, hb, rfl⟩, rfl⟩, k⟩
        exact ⟨⟨b, hb⟩, (hfg' _ (hskel b hb)).symm.trans k, rfl⟩
      · rintro ⟨b, k, rfl⟩
        exact ⟨⟨_, ⟨b.val, b.2, rfl⟩, rfl⟩, (hfg' _ (hskel b.val b.2)).trans k⟩
    rw [e']
    exact hE.isTotallyDisconnected_image.2 (piece_fibre P h M n y)
  obtain ⟨E, hE⟩ := P149.physical_homeomorphism_of_regular_data hM e f hf (P149.regularImage_dense hC hM e o1 o2 o3) hreg hzero
  refine ⟨E, fun u => ?_⟩
  rw [hE]
  exact (hfg' _ (occ_skel P h M u)).trans (gm_occ P h M u)

end

/-- **Exact contacts.** -/
theorem Phys.exact (P : Phys v β T F U ℓ) (u w : Occurrence v) : β u.val.1 u.val.2 = β w.val.1 w.val.2 ↔ Contact v u w := by
  refine ⟨fun e => ?_, P.link u w⟩
  obtain ⟨R, h⟩ := P144.exists_radii P.reg
  obtain ⟨H, K, M⟩ := P.homs h
  obtain ⟨E, hE⟩ := exists_homeo P h M
  exact P144.projection_contact P.reg h P.pol (E.injective ((hE u).trans ((congrArg OnePoint.some e).trans (hE w).symm)))

/-- **Every rim is simple.** -/
theorem Phys.simple (P : Phys v β T F U ℓ) {n : ℕ} {t : ℝ≥0} {a : Side} (hn : jumpEnumeration v n = some (t, a)) :
    InjOn (β a) (Ico (contourBefore v a t) (contourAfter v a t)) := by
  obtain ⟨R, h⟩ := P144.exists_radii P.reg
  have ht := (P144.jump_time P.reg hn).2
  intro u hu w hw e
  have hu' := Ico_subset_Icc_self hu
  have hw' := Ico_subset_Icc_self hw
  have h1 : Contact v (oap P.reg ht hu') (oap P.reg ht hw') := (P.exact _ _).1 e
  have h2 : auxiliaryProjection v (model P.reg h) (OnePoint.some (plc P.reg h (oap P.reg ht hu'))) =
      auxiliaryProjection v (model P.reg h) (OnePoint.some (plc P.reg h (oap P.reg ht hw'))) :=
    Quotient.sound (((P144.primeSide P.reg h P.pol).2.2.2.1 _ _).2 h1)
  have on : ∀ {x : ℝ} (hx : x ∈ Icc (contourBefore v a t) (contourAfter v a t)),
      plc P.reg h (oap P.reg ht hx) ∈ frontier (tangentDisk v (model P.reg h) n) := fun {x} hx => by
    rw [disk_eq P.reg h hn, frontier_closedBall _ (half_pos (h n _ hn).1).ne', mem_sphere_iff_norm]
    exact rim_on P.reg h hn hx
  have h3 : pl P.reg h a u = pl P.reg h a w := P144.inj_rim P.reg h P.pol n (on hu') (on hw') h2
  rcases (rim_eq P.reg h ht hu' hw').1 h3 with k | ⟨k1 | k1, k2 | k2⟩
  · exact k
  · rw [k1, k2]
  · exact absurd k2 hw.2.ne
  · exact absurd k1 hu.2.ne
  · exact absurd k1 hu.2.ne

end CriticalFK.P472
