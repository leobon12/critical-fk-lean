import CriticalFK.P472Glue
import CriticalFK.P149Density
import CriticalFK.P149Descent
import CriticalFK.P149RegularMap
import CriticalFK.P149TrunkFibers
import IGBlueprint.Lib.N79_1RingUnique

/-! P472, part 46: **exact contacts from the physical data**. The carrier map goes down to a homeomorphism of the quotient of the auxiliary sphere;
so equal boundary values are contacts, and every rim is a simple curve. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal
namespace CriticalFK.P472
open S07
open P144 (RadiusBounds flp plc model)
open P149 (regularCarrier boundaryPiece boundaryImage regularImage)

variable {v : CornerPath} {β : Side → ℝ → ℂ} {T : ℝ≥0 → ℂ} {F : ℕ → ℂ → ℂ} {U : ℕ → Set ℂ} {ℓ : ℕ → ℝ → ℂ} {R : ℕ → ℝ}

theorem out_open : IsOpen ((OnePoint.some '' closedBall (0 : ℂ) 1)ᶜ : Set (OnePoint ℂ)) :=
  OnePoint.isOpen_compl_image_coe.2 ⟨isClosed_closedBall, isCompact_closedBall 0 1⟩

theorem nonreg (hv : CornerRegular v) (h : RadiusBounds v R) {x : AuxiliarySphere} (hx : x ∈ auxiliarySkeleton v (model hv h))
    (hr : x ∉ regularCarrier v (model hv h)) : ∃ u : Occurrence v, x = OnePoint.some (plc hv h u) := by
  rcases hx with hx | ⟨z, hz, rfl⟩
  · exact absurd (Or.inl (Or.inl hx)) hr
  · rcases hz with (hz | ⟨t, ht, rfl⟩) | hz
    · have h1 : ‖z‖ = 1 := by
        refine le_antisymm (not_lt.1 fun k => hr (Or.inl (Or.inr ⟨z, ?_, rfl⟩))) (by simpa using hz)
        simpa using k
      obtain ⟨u, -, e⟩ := P144.cover_arc hv h h1
      exact ⟨u, by rw [e]⟩
    · obtain ⟨u, -, e⟩ := P144.cover_diam hv h ht.2 .left
      exact ⟨u, by rw [e]⟩
    · obtain ⟨n, hz⟩ := mem_iUnion.1 hz
      obtain ⟨j, hj⟩ := disk_some hz
      have h1 : z ∈ frontier (tangentDisk v (model hv h) n) :=
        ⟨subset_closure hz, fun k => hr (Or.inr (mem_iUnion.2 ⟨n, z, k, rfl⟩))⟩
      obtain ⟨u, -, e, -⟩ := P144.cover_rim hv h hj h1
      exact ⟨u, by rw [e]⟩

section
variable (P : Phys v β T F U ℓ) (h : RadiusBounds v R) {H : ℂ ≃ₜ ℂ} {K : ℕ → ℂ ≃ₜ ℂ} (M : Homs P.reg h β ℓ H K)

/-- The carrier map of the sphere. -/
def Gm (P : Phys v β T F U ℓ) (h : RadiusBounds v R) (H : ℂ ≃ₜ ℂ) (K : ℕ → ℂ ≃ₜ ℂ) : AuxiliarySphere → AuxiliarySphere :=
  OnePoint.map (carr P.reg h T F H (fun n => K n))

include M

theorem gm_out {x : AuxiliarySphere} (hx : x ∈ ((OnePoint.some '' closedBall (0 : ℂ) 1)ᶜ : Set (OnePoint ℂ))) :
    Gm P h H K x = H.onePointCongr x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    have h1 : 1 ≤ ‖z‖ := by
      by_contra k
      exact hx ⟨z, mem_closedBall_zero_iff.2 (not_le.1 k).le, rfl⟩
    exact congrArg OnePoint.some (carr_out P h M h1)

theorem gm_cont : ContinuousOn (Gm P h H K) (auxiliarySkeleton v (model P.reg h)) := by
  intro x hx
  induction x using OnePoint.rec with
  | infty =>
    have h1 : Gm P h H K =ᶠ[𝓝 OnePoint.infty] H.onePointCongr :=
      Filter.eventually_of_mem (out_open.mem_nhds (by simp)) fun x hx => gm_out P h M hx
    exact (H.onePointCongr.continuous.continuousAt.congr h1.symm).continuousWithinAt
  | coe z =>
    have h1 := carr_cont P h M
    have e : (OnePoint.some ⁻¹' auxiliarySkeleton v (model P.reg h) : Set ℂ) =
        (((ball (0 : ℂ) 1)ᶜ ∪ diameterPoint v '' Icc 0 v.1.toNNReal) ∪ ⋃ n, tangentDisk v (model P.reg h) n) := by
      ext w
      constructor
      · rintro (k | ⟨w', k, e⟩)
        · exact absurd k (OnePoint.coe_ne_infty w)
        · exact OnePoint.coe_injective e ▸ k
      · intro k; exact Or.inr ⟨w, k, rfl⟩
    have hz : z ∈ (OnePoint.some ⁻¹' auxiliarySkeleton v (model P.reg h) : Set ℂ) := hx
    rw [e] at hz
    unfold ContinuousWithinAt
    rw [OnePoint.nhdsWithin_coe, e, tendsto_map'_iff]
    exact (OnePoint.continuous_coe.tendsto _).comp (h1 z hz)

theorem gm_occ (u : Occurrence v) : Gm P h H K (OnePoint.some (plc P.reg h u)) = OnePoint.some (β u.val.1 u.val.2) :=
  congrArg OnePoint.some (carr_occ P h M u)

theorem gm_const {x y : AuxiliarySphere} (hx : x ∈ auxiliarySkeleton v (model P.reg h)) (hy : y ∈ auxiliarySkeleton v (model P.reg h))
    (hr : (auxiliarySetoid v (model P.reg h)).r x y) : Gm P h H K x = Gm P h H K y := by
  have hS := P144.primeSide P.reg h P.pol
  rcases P149.eqvGen_eq_or_avoids _ (regularCarrier v (model P.reg h)) (fun x y k => P149.hullGenerator_avoids_regular hS k) hr with e | ⟨h1, h2⟩
  · rw [e]
  · obtain ⟨u, rfl⟩ := nonreg P.reg h hx h1
    obtain ⟨w, rfl⟩ := nonreg P.reg h hy h2
    rw [gm_occ P h M, gm_occ P h M]
    exact congrArg OnePoint.some (P.link u w ((hS.2.2.2.1 u w).1 hr))

/-- The value in the interior of a disk. -/
theorem carr_int {n : ℕ} {z : ℂ} (hz : z ∈ interior (tangentDisk v (model P.reg h) n)) : carr P.reg h T F H (fun n => K n) z ∈ U n := by
  obtain ⟨j, hj⟩ := disk_some (interior_subset hz)
  rw [carr_disk P h M (interior_subset hz)]
  exact (P.cht n j hj).bij.mapsTo (mem_ball_zero_iff.2 ((M.kn n j hj _).trans_lt ((dc_int P.reg h hj z).2 hz)))

/-- **Regular points have one preimage on the skeleton.** -/
theorem gm_global {x y : AuxiliarySphere} (hx : x ∈ regularCarrier v (model P.reg h)) (hy : y ∈ auxiliarySkeleton v (model P.reg h))
    (e : Gm P h H K y = Gm P h H K x) : y = x := by
  have hC := P144.model_tangent P.reg h
  by_cases hxo : x ∈ ((OnePoint.some '' closedBall (0 : ℂ) 1)ᶜ : Set (OnePoint ℂ))
  · by_cases hyo : y ∈ ((OnePoint.some '' closedBall (0 : ℂ) 1)ᶜ : Set (OnePoint ℂ))
    · rw [gm_out P h M hxo, gm_out P h M hyo] at e
      exact H.onePointCongr.injective e
    · exfalso
      obtain ⟨w, hw, rfl⟩ := not_not.1 hyo
      have h1 : ‖carr P.reg h T F H (fun n => K n) w‖ ≤ 1 := by
        by_cases k : (OnePoint.some w : AuxiliarySphere) ∈ regularCarrier v (model P.reg h)
        · rcases k with (k | ⟨w', k, e'⟩) | k
          · exact absurd k (OnePoint.coe_ne_infty w)
          · rw [OnePoint.coe_injective e'] at k; exact absurd hw k
          · obtain ⟨n, w', k, e'⟩ := mem_iUnion.1 k
            rw [OnePoint.coe_injective e'] at k
            obtain ⟨j, hj⟩ := disk_some (interior_subset k)
            exact (mem_ball_zero_iff.1 (P.sub n j hj (carr_int P h M k))).le
        · obtain ⟨u, hu⟩ := nonreg P.reg h hy k
          rw [OnePoint.coe_injective hu, carr_occ P h M]; exact P.le u
      induction x using OnePoint.rec with
      | infty => exact OnePoint.coe_ne_infty _ e
      | coe z =>
        have h2 : 1 < ‖z‖ := by
          by_contra k
          exact hxo ⟨z, mem_closedBall_zero_iff.2 (not_lt.1 k), rfl⟩
        have h3 : carr P.reg h T F H (fun n => K n) w = carr P.reg h T F H (fun n => K n) z := OnePoint.coe_injective e
        rw [h3, carr_out P h M h2.le, M.hn] at h1
        linarith
  · rcases hx with (hx | ⟨z, hz, rfl⟩) | hx
    · exact absurd (by rw [show x = OnePoint.infty from hx]; simp) hxo
    · refine absurd ?_ hxo
      rintro ⟨w, hw, e'⟩
      rw [OnePoint.coe_injective e'] at hw; exact hz hw
    · obtain ⟨n, z, hz, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨j, hj⟩ := disk_some (interior_subset hz)
      have h1 := carr_int P h M hz
      induction y using OnePoint.rec with
      | infty => exact absurd e.symm (OnePoint.coe_ne_infty _)
      | coe w =>
        have h3 : carr P.reg h T F H (fun n => K n) w = carr P.reg h T F H (fun n => K n) z := OnePoint.coe_injective e
        by_cases k : (OnePoint.some w : AuxiliarySphere) ∈ regularCarrier v (model P.reg h)
        · rcases k with (k | ⟨w', k, e'⟩) | k
          · exact absurd k (OnePoint.coe_ne_infty w)
          · rw [OnePoint.coe_injective e'] at k
            have h4 : 1 < ‖w‖ := by simpa using k
            have h5 := mem_ball_zero_iff.1 (P.sub n j hj h1)
            rw [← h3, carr_out P h M h4.le, M.hn] at h5
            linarith
          · obtain ⟨m, w', k, e'⟩ := mem_iUnion.1 k
            rw [OnePoint.coe_injective e'] at k
            obtain ⟨j', hj'⟩ := disk_some (interior_subset k)
            have h4 := carr_int P h M k
            rw [h3] at h4
            have hmn : m = n := by
              by_contra hne
              exact disjoint_left.1 (P.dis m n j' j hj' hj hne) h4 h1
            subst hmn
            rw [carr_disk P h M (interior_subset k), carr_disk P h M (interior_subset hz)] at h3
            have h5 := (P.cht m j hj).bij.injOn (mem_ball_zero_iff.2 ((M.kn m j hj _).trans_lt ((dc_int P.reg h hj w).2 k)))
              (mem_ball_zero_iff.2 ((M.kn m j hj _).trans_lt ((dc_int P.reg h hj z).2 hz))) h3
            rw [dc_inj P.reg h hj ((K m).injective h5)]
        · obtain ⟨u, hu⟩ := nonreg P.reg h hy k
          rw [← h3, OnePoint.coe_injective hu, carr_occ P h M] at h1
          exact absurd h1 (P.off n j hj u)

theorem reg_skel : regularCarrier v (model P.reg h) ⊆ auxiliarySkeleton v (model P.reg h) := by
  rintro x ((hx | ⟨z, hz, rfl⟩) | hx)
  · exact Or.inl hx
  · exact Or.inr ⟨z, Or.inl (Or.inl fun k => hz (ball_subset_closedBall k)), rfl⟩
  · obtain ⟨n, z, hz, rfl⟩ := mem_iUnion.1 hx
    exact Or.inr ⟨z, Or.inr (mem_iUnion.2 ⟨n, interior_subset hz⟩), rfl⟩

/-- The map is open in a disk. -/
theorem gm_open {n : ℕ} : IsOpenEmbedding (Gm P h H K ∘ (Subtype.val : (OnePoint.some '' interior (tangentDisk v (model P.reg h) n) : Set (OnePoint ℂ)) → _)) := by
  have hO : IsOpen (OnePoint.some '' interior (tangentDisk v (model P.reg h) n) : Set (OnePoint ℂ)) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_interior
  have hsub : (OnePoint.some '' interior (tangentDisk v (model P.reg h) n) : Set (OnePoint ℂ)) ⊆ regularCarrier v (model P.reg h) :=
    fun x hx => Or.inr (mem_iUnion.2 ⟨n, hx⟩)
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact ((gm_cont P h M).mono (hsub.trans (reg_skel P h M))).domRestrict
  · intro x y e
    exact Subtype.ext (gm_global P h M (hsub y.2) (reg_skel P h M (hsub x.2)) e)
  · intro O hO'
    by_cases hj : ∃ j, jumpEnumeration v n = some j
    · obtain ⟨j, hj⟩ := hj
      set Q : Set ℂ := OnePoint.some ⁻¹' (Subtype.val '' O) with hQ
      have hQo : IsOpen Q := (hO.isOpenMap_subtype_val O hO').preimage OnePoint.continuous_coe
      have hQs : Q ⊆ interior (tangentDisk v (model P.reg h) n) := by
        rintro z ⟨⟨_, w, hw, rfl⟩, -, e⟩
        exact OnePoint.coe_injective e ▸ hw
      have hR' : ((R n / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (half_pos (h n _ hj).1).ne'
      have h1 : IsOpen (dc P.reg h n '' Q) := by
        have e : dc P.reg h n '' Q = (fun w : ℂ => w * ((R n / 2 : ℝ) : ℂ) + tangentCenter v (model P.reg h) n) ⁻¹' Q := by
          ext w
          constructor
          · rintro ⟨z, hz, rfl⟩
            show _ / _ * _ + _ ∈ Q
            rwa [div_mul_cancel₀ _ hR', sub_add_cancel]
          · intro hw
            refine ⟨_, hw, ?_⟩
            unfold dc
            rw [add_sub_cancel_right, mul_div_cancel_right₀ _ hR']
        rw [e]; exact hQo.preimage (by fun_prop)
      have h2 : IsOpen (K n '' (dc P.reg h n '' Q)) := (K n).isOpenMap _ h1
      have h3 : K n '' (dc P.reg h n '' Q) ⊆ ball 0 1 := by
        rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact mem_ball_zero_iff.2 ((M.kn n j hj _).trans_lt ((dc_int P.reg h hj z).2 (hQs hz)))
      have h4 := IGBlueprint.Lib.N79_1Ring.isOpen_image_of_injOn isOpen_ball (P.cht n j hj).diff (P.cht n j hj).bij.injOn h2 h3
      have e : (Gm P h H K ∘ Subtype.val) '' O = OnePoint.some '' (F n '' (K n '' (dc P.reg h n '' Q))) := by
        ext y
        constructor
        · rintro ⟨⟨x, z, hz, rfl⟩, hx, rfl⟩
          exact ⟨_, ⟨_, ⟨_, ⟨z, ⟨_, hx, rfl⟩, rfl⟩, rfl⟩, rfl⟩, congrArg OnePoint.some (carr_disk P h M (interior_subset hz)).symm⟩
        · rintro ⟨_, ⟨_, ⟨_, ⟨z, ⟨x, hx, e⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
          refine ⟨x, hx, ?_⟩
          have hz : z ∈ interior (tangentDisk v (model P.reg h) n) := hQs ⟨x, hx, e⟩
          show Gm P h H K x.val = _
          rw [e]
          exact congrArg OnePoint.some (carr_disk P h M (interior_subset hz))
      rw [e]
      exact OnePoint.isOpenEmbedding_coe.isOpenMap _ h4
    · have : (Gm P h H K ∘ Subtype.val) '' O = ∅ := by
        rw [image_eq_empty]
        refine eq_empty_of_forall_notMem fun x _ => ?_
        obtain ⟨z, hz, -⟩ := x.2
        exact hj (disk_some (interior_subset hz))
      rw [this]; exact isOpen_empty

end
end CriticalFK.P472
