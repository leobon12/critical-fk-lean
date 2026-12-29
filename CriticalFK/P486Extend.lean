import CriticalFK.P191Seam
import CriticalFK.F01SphereReflection
import CriticalFK.F01Mobius

/-! P486: a placement of a closed disk of a sphere on the unit disc extends to the sphere (Schoenflies and the radial extension). -/
noncomputable section
open Set Filter Topology Metric
namespace CriticalFK.P486
open ST3 InteractingSLE.Foundations.Schoenflies
open IGBlueprint (Sph pt pole value invert)

abbrev bal : Set ST3.Sphere := OnePoint.some '' ball (0:ℂ) 1
abbrev cir : Set ST3.Sphere := OnePoint.some '' sphere (0:ℂ) 1
abbrev dis : Set ST3.Sphere := OnePoint.some '' closedBall (0:ℂ) 1

theorem mem_some (S : Set ℂ) (z : ℂ) : (OnePoint.some z : ST3.Sphere) ∈ (OnePoint.some '' S : Set ST3.Sphere) ↔ z ∈ S :=
  OnePoint.coe_injective.mem_set_image

theorem outer_connected : IsPreconnected (disᶜ : Set ST3.Sphere) := by
  have h1 : IsPreconnected bal := (convex_ball (0:ℂ) 1).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  have h2 : (disᶜ : Set ST3.Sphere) = IGBlueprint.Lib.SphereTopology.invertHomeo '' bal := by
    ext x
    rw [IGBlueprint.Lib.SphereTopology.invertHomeo.image_eq_preimage_symm]
    induction x using OnePoint.rec with
    | infty =>
      refine iff_of_true (fun ⟨z, _, h⟩ => OnePoint.coe_ne_infty z h) ⟨0, mem_ball_self one_pos, ?_⟩
      rw [Homeomorph.eq_symm_apply]; exact ite_eq_left rfl
    | coe z =>
      rw [mem_compl_iff, mem_some, mem_closedBall_zero_iff, not_le, mem_preimage]
      constructor
      · intro h
        have h0 : z⁻¹ ≠ 0 := inv_ne_zero (fun h' => by rw [h', norm_zero] at h; linarith)
        refine ⟨z⁻¹, by rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_one_of_one_lt₀ h, ?_⟩
        rw [Homeomorph.eq_symm_apply]
        refine (ite_eq_right h0).trans ?_
        rw [inv_inv]; rfl
      · rintro ⟨w, hw, h⟩
        rw [Homeomorph.eq_symm_apply] at h
        rw [mem_ball_zero_iff] at hw
        change (if w = 0 then pole else pt w⁻¹) = pt z at h
        split_ifs at h with h0
        · exact (OnePoint.coe_ne_infty z h.symm).elim
        · rw [← OnePoint.coe_injective h, norm_inv]
          exact (one_lt_inv₀ (norm_pos_iff.2 h0)).2 hw
  rw [h2]
  exact h1.image _ IGBlueprint.Lib.SphereTopology.invertHomeo.continuous.continuousOn

/-- A set which is open and closed off the circle and misses infinity is the disc. -/
theorem clop (E : ST3.Sphere ≃ₜ ST3.Sphere) (hE : E OnePoint.infty = OnePoint.infty) {W : Set ST3.Sphere} (ho : IsOpen W)
    (hc : IsClosed (W ∪ E '' cir)) (hd : Disjoint W (E '' cir)) (hi : (OnePoint.infty : ST3.Sphere) ∉ W) (hne : W.Nonempty) : W = E '' bal := by
  have split : ∀ x : ST3.Sphere, x ∈ bal ∨ x ∈ cir ∨ x ∈ disᶜ := by
    intro x
    induction x using OnePoint.rec with
    | infty => exact Or.inr (Or.inr fun ⟨z, _, h⟩ => OnePoint.coe_ne_infty z h)
    | coe z =>
      rw [mem_some, mem_some, mem_compl_iff, mem_some, mem_ball_zero_iff, mem_sphere_zero_iff_norm, mem_closedBall_zero_iff, not_le]
      rcases lt_trichotomy ‖z‖ 1 with h | h | h <;> tauto
  have hoc : Disjoint (disᶜ : Set ST3.Sphere) cir := by
    rw [Set.disjoint_left]; rintro _ h ⟨z, hz, rfl⟩
    exact h ((mem_some _ _).2 (sphere_subset_closedBall hz))
  have hbc : Disjoint (bal : Set ST3.Sphere) cir := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ h
    rw [mem_some, mem_sphere_zero_iff_norm] at h
    rw [mem_ball_zero_iff] at hz; linarith
  have key : ∀ S : Set ST3.Sphere, IsPreconnected S → Disjoint S cir → (E '' S ∩ W).Nonempty → E '' S ⊆ W := by
    intro S hS hSc hn
    refine (hS.image E E.continuous.continuousOn).subset_left_of_subset_union ho hc.isOpen_compl
      (Set.disjoint_left.2 fun x h1 h2 => h2 (Or.inl h1)) ?_ hn
    rintro _ ⟨x, hx, rfl⟩
    by_cases h : E x ∈ W
    · exact Or.inl h
    · refine Or.inr fun h' => h'.elim h ?_
      rintro ⟨y, hy, h2⟩
      exact Set.disjoint_left.1 hSc hx (E.injective h2 ▸ hy)
  have h1 : ¬ (E '' disᶜ ∩ W).Nonempty := fun h => hi (key _ outer_connected hoc h
    ⟨OnePoint.infty, fun ⟨z, _, h⟩ => OnePoint.coe_ne_infty z h, hE⟩)
  have h2 : W ⊆ E '' bal := by
    intro x hx
    obtain ⟨y, rfl⟩ := E.surjective x
    rcases split y with h | h | h
    · exact ⟨y, h, rfl⟩
    · exact (Set.disjoint_left.1 hd hx ⟨y, h, rfl⟩).elim
    · exact (h1 ⟨_, ⟨y, h, rfl⟩, hx⟩).elim
  obtain ⟨x, hx⟩ := hne
  exact h2.antisymm (key _ ((convex_ball (0:ℂ) 1).isPreconnected.image _ OnePoint.continuous_coe.continuousOn) hbc ⟨x, h2 hx, hx⟩)

/-- The radial extension of a homeomorphism of the circle. -/
theorem exists_radial {ψ : ℂ → ℂ} (hc : ContinuousOn ψ (sphere 0 1)) (hi : InjOn ψ (sphere 0 1)) (hm : MapsTo ψ (sphere 0 1) (sphere 0 1))
    (hs : SurjOn ψ (sphere 0 1) (sphere 0 1)) : ∃ K : ℂ ≃ₜ ℂ, (∀ z, ‖K z‖ = ‖z‖) ∧ ∀ z ∈ sphere (0:ℂ) 1, K z = ψ z := by
  have hn := norm_radialExt hm
  have hc' := continuous_radialExt hc hm
  let e : ℂ ≃ ℂ := Equiv.ofBijective (radialExt ψ) ⟨injective_radialExt hm hi, surjective_radialExt hs⟩
  have hprop : Tendsto (radialExt ψ) (cocompact ℂ) (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
    have : norm ∘ radialExt ψ = (norm : ℂ → ℝ) := funext hn
    rw [this]
    exact tendsto_comap
  exact ⟨e.toHomeomorphOfContinuousClosed hc' (isProperMap_iff_tendsto_cocompact.2 ⟨hc', hprop⟩).isClosedMap, hn,
    fun z hz => radialExt_of_mem_sphere hz⟩

/-- **Extension.** `A` is a closed set of a sphere, `L ⊆ A` a simple loop, `A \ L` is open; `f` places `A` on the unit disc and
`L` on the circle. Then `f` extends to a homeomorphism of the sphere. -/
theorem exists_extension {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (hX : Nonempty (X ≃ₜ ST3.Sphere))
    {A L : Set X} (hLA : L ⊆ A) (hA : IsClosed A) (hAL : IsOpen (A \ L)) (hz : ∃ z, z ∉ A) (γ : LoopCircle ≃ₜ L)
    {f : X → ST3.Sphere} (hf : ContinuousOn f A) (hi : InjOn f A) (him : f '' A = dis) (hiL : f '' L = cir) :
    ∃ G : X ≃ₜ ST3.Sphere, EqOn G f A := by
  classical
  obtain ⟨u₀⟩ := hX
  obtain ⟨z₀, hz₀⟩ := hz
  obtain ⟨v, -, hv⟩ := F01.exists_mobius_to_pole (u₀ z₀)
  let u : X ≃ₜ ST3.Sphere := u₀.trans v
  have hu : u z₀ = OnePoint.infty := hv
  have hnot : ∀ x ∈ A, u x ≠ OnePoint.infty := fun x hx h => hz₀ (u.injective (h.trans hu.symm) ▸ hx)
  let η : ParametrizedLoop := ⟨fun t => u (γ t).1, u.continuous.comp (continuous_subtype_val.comp γ.continuous)⟩
  have hηi : Function.Injective η := fun s t h => γ.injective (Subtype.ext (u.injective h))
  have hηr : (loopOf η).trace = u '' L := by
    rw [trace_loopOf]; ext z; constructor
    · rintro ⟨t, rfl⟩; exact ⟨_, (γ t).2, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨γ.symm ⟨x, hx⟩, by change u (γ (γ.symm _)).1 = _; rw [γ.apply_symm_apply]⟩
  obtain ⟨R, hR1, -⟩ := P191.exists_frame (η := loopOf η) ⟨η, rfl, hηi⟩ (by
    rw [hηr]; rintro ⟨x, hx, h⟩; exact hnot x (hLA hx) h)
  let E : ST3.Sphere ≃ₜ ST3.Sphere := R.onePointCongr
  have hEi : E OnePoint.infty = OnePoint.infty := rfl
  have hEz : ∀ z : ℂ, E (OnePoint.some z) = OnePoint.some (R z) := fun _ => rfl
  have hEc : E '' cir = u '' L := by
    ext x
    obtain ⟨y, rfl⟩ := E.surjective x
    rw [E.injective.mem_set_image, ← hηr]
    induction y using OnePoint.rec with
    | infty =>
      refine iff_of_false (fun ⟨z, _, h⟩ => OnePoint.coe_ne_infty z h) ?_
      rw [hηr, hEi]; rintro ⟨x, hx, h⟩; exact hnot x (hLA hx) h
    | coe z => rw [mem_some, hEz, hR1, mem_sphere_zero_iff_norm]
  have hin : u '' (A \ L) = E '' bal := by
    refine clop E hEi (u.isOpenMap _ hAL) ?_ ?_ ?_ ?_
    · rw [hEc, ← image_union, sdiff_union_of_subset hLA]; exact u.isClosedMap _ hA
    · rw [hEc]; exact (disjoint_image_iff u.injective).2 disjoint_sdiff_left
    · rintro ⟨x, hx, h⟩; exact hnot x hx.1 h
    · obtain ⟨x, hx, h⟩ : (OnePoint.some (0:ℂ) : ST3.Sphere) ∈ f '' A := him ▸ (mem_some _ _).2 (by simp)
      refine ⟨u x, x, ⟨hx, fun h' => ?_⟩, rfl⟩
      have : f x ∈ (cir : Set ST3.Sphere) := hiL ▸ mem_image_of_mem f h'
      rw [h, mem_some] at this; simp at this
  -- the plane coordinate of the source
  let P : X ≃ₜ ST3.Sphere := u.trans E.symm
  have hPL : P '' L = cir := by
    change (fun x => E.symm (u x)) '' L = _
    rw [← image_image, ← hEc, image_image]; simp
  have hPA : P '' A = dis := by
    have h1 : P '' (A \ L) = bal := by
      change (fun x => E.symm (u x)) '' _ = _
      rw [← image_image, hin, image_image]; simp
    rw [← sdiff_union_of_subset hLA, image_union, h1, hPL, ← image_union, ball_union_sphere]
  let g : ST3.Sphere → ST3.Sphere := fun z => f (P.symm z)
  have hPs : ∀ {S : Set X} {z}, z ∈ P '' S → P.symm z ∈ S := by
    rintro S _ ⟨x, hx, rfl⟩; rwa [P.symm_apply_apply]
  have hgL : ∀ z ∈ sphere (0:ℂ) 1, g (OnePoint.some z) ∈ (cir : Set ST3.Sphere) := fun z hz => by
    rw [← hiL]; exact mem_image_of_mem f (hPs (by rw [hPL]; exact (mem_some _ _).2 hz))
  let ψ : ℂ → ℂ := fun z => value (g (OnePoint.some z))
  have hψ : ∀ z ∈ sphere (0:ℂ) 1, (OnePoint.some (ψ z) : ST3.Sphere) = g (OnePoint.some z) ∧ ψ z ∈ sphere (0:ℂ) 1 := by
    intro z hz
    obtain ⟨w, hw, h⟩ := hgL z hz
    have : ψ z = w := by change value (g _) = w; rw [← h]; rfl
    rw [this]; exact ⟨h, hw⟩
  have hdc : ∀ z ∈ sphere (0:ℂ) 1, P.symm (OnePoint.some z) ∈ L := fun z hz => hPs (by rw [hPL]; exact (mem_some _ _).2 hz)
  obtain ⟨K, hK1, hK2⟩ := exists_radial (ψ := ψ) (by
      rw [(OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.continuousOn_iff]
      refine ContinuousOn.congr (f := fun z => g (OnePoint.some z)) ?_ (fun z hz => (hψ z hz).1)
      exact hf.comp (P.symm.continuous.comp OnePoint.continuous_coe).continuousOn fun z hz => hLA (hdc z hz))
    (fun z hz w hw h => by
      have h1 : g (OnePoint.some z) = g (OnePoint.some w) := by rw [← (hψ z hz).1, ← (hψ w hw).1, h]
      exact OnePoint.coe_injective (P.symm.injective (hi (hLA (hdc z hz)) (hLA (hdc w hw)) h1)))
    (fun z hz => (hψ z hz).2) (fun w hw => by
      obtain ⟨x, hx, h⟩ : (OnePoint.some w : ST3.Sphere) ∈ f '' L := hiL ▸ (mem_some _ _).2 hw
      obtain ⟨z, hz, h2⟩ : P x ∈ (cir : Set ST3.Sphere) := hPL ▸ mem_image_of_mem P hx
      refine ⟨z, hz, OnePoint.coe_injective ?_⟩
      rw [(hψ z hz).1]; change f (P.symm _) = _; rw [h2, P.symm_apply_apply, h])
  let Q : ST3.Sphere ≃ₜ ST3.Sphere := K.onePointCongr
  have hQz : ∀ z : ℂ, Q (OnePoint.some z) = OnePoint.some (K z) := fun _ => rfl
  have hQd : ∀ x, Q x ∈ (dis : Set ST3.Sphere) ↔ x ∈ (dis : Set ST3.Sphere) := by
    intro x
    induction x using OnePoint.rec with
    | infty => exact Iff.rfl
    | coe z => rw [hQz, mem_some, mem_some, mem_closedBall_zero_iff, mem_closedBall_zero_iff, hK1]
  have hQL : ∀ x ∈ L, Q (P x) = f x := by
    intro x hx
    obtain ⟨z, hz, h⟩ : P x ∈ (cir : Set ST3.Sphere) := hPL ▸ mem_image_of_mem P hx
    rw [← h, hQz, hK2 z hz, (hψ z hz).1]; change f (P.symm _) = _; rw [h, P.symm_apply_apply]
  have hPAm : ∀ x, P x ∈ (dis : Set ST3.Sphere) ↔ x ∈ A := fun x => by rw [← hPA, P.injective.mem_set_image]
  let T : X → ST3.Sphere := A.piecewise f (fun x => Q (P x))
  have hTA : EqOn T f A := A.piecewise_eqOn _ _
  have hTc : ∀ x ∉ A, T x = Q (P x) := fun x hx => A.piecewise_eq_of_notMem _ _ hx
  have hTn : ∀ x ∉ A, T x ∉ (dis : Set ST3.Sphere) := fun x hx => by rw [hTc x hx, hQd, hPAm]; exact hx
  have hfr : frontier A ⊆ L := by
    intro x hx
    by_contra h
    exact hx.2 (interior_mono sdiff_subset (by rw [hAL.interior_eq]; exact ⟨hA.frontier_subset hx, h⟩))
  have hcont : Continuous T := by
    refine continuous_piecewise (fun x hx => (hQL x (hfr hx)).symm) (by rwa [hA.closure_eq]) (Q.continuous.comp P.continuous).continuousOn
  have hTi : Function.Injective T := by
    intro x y h
    have mA : ∀ x ∈ A, T x ∈ (dis : Set ST3.Sphere) := fun x hx => by rw [hTA hx, ← him]; exact mem_image_of_mem f hx
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · rw [hTA hx, hTA hy] at h; exact hi hx hy h
    · exact (hTn y hy (h ▸ mA x hx)).elim
    · exact (hTn x hx (h ▸ mA y hy)).elim
    · rw [hTc x hx, hTc y hy] at h; exact P.injective (Q.injective h)
  have hTs : Function.Surjective T := by
    intro z
    by_cases hz : z ∈ (dis : Set ST3.Sphere)
    · obtain ⟨x, hx, h⟩ := him ▸ hz
      exact ⟨x, (hTA hx).trans h⟩
    · refine ⟨P.symm (Q.symm z), ?_⟩
      have : P.symm (Q.symm z) ∉ A := by
        rw [← hPAm, P.apply_symm_apply, ← hQd, Q.apply_symm_apply]; exact hz
      rw [hTc _ this, P.apply_symm_apply, Q.apply_symm_apply]
  exact ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective T ⟨hTi, hTs⟩), hTA⟩

#print axioms exists_extension
end CriticalFK.P486
