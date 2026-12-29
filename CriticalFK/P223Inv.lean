import CriticalFK.P212Conf
import CriticalFK.P201Dir
import CriticalFK.P201Splice
import IGBlueprint.Lib.N21_2PointTestCov
import InteractingSLE.GFF.Markov

/-! P223: the inversion at a point, for windows and for free fields. A field on a bounded window gives, with the origin
removed, a field on the image, which is a window around the pole if the origin was inside. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric Metric
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal SmallGammaGeodesics.CC
open scoped ENNReal
namespace CriticalFK.P223
open S10

def inv (w z : ℂ) : ℂ := (z - w)⁻¹
def ret (w u : ℂ) : ℂ := w + u⁻¹

theorem ret_inv (w z : ℂ) : ret w (inv w z) = z := by simp [ret, inv]
theorem inv_ret (w u : ℂ) : inv w (ret w u) = u := by simp [ret, inv]
theorem inv_eq_zero' {w z : ℂ} : inv w z = 0 ↔ z = w := by simp [inv, sub_eq_zero]
theorem ret_eq {w u : ℂ} : ret w u = w ↔ u = 0 := by simp [ret]
theorem ret_inj (w : ℂ) : Function.Injective (ret w) := fun a b h => by rw [← inv_ret w a, h, inv_ret]

theorem diff_inv {w z : ℂ} (h : z ≠ w) : DifferentiableAt ℂ (inv w) z :=
  (differentiableAt_id.sub_const w).inv (sub_ne_zero.2 h)

theorem diff_ret {w u : ℂ} (h : u ≠ 0) : DifferentiableAt ℂ (ret w) u :=
  (differentiableAt_id.inv h).const_add w

variable (w : ℂ)

/-- The window without the origin. -/
def pn (F : Window) : Window := ⟨points F \ {0}, F.isOpen.sdiff isClosed_singleton⟩

/-- The image of the window without the origin. -/
def dn (F : Window) : Window := ⟨{z | z ≠ w ∧ inv w z ∈ points F}, by
  have : {z | z ≠ w ∧ inv w z ∈ points F} = {w}ᶜ ∩ inv w ⁻¹' points F := rfl
  rw [this]
  exact ContinuousOn.isOpen_inter_preimage (fun z hz => (diff_inv hz).continuousAt.continuousWithinAt)
    isClosed_singleton.isOpen_compl F.isOpen⟩

variable {w}

theorem mem_dn {F : Window} {z : ℂ} : z ∈ points (dn w F) ↔ z ≠ w ∧ inv w z ∈ points F := Iff.rfl
theorem mem_pn {F : Window} {z : ℂ} : z ∈ points (pn F) ↔ z ∈ points F ∧ z ≠ 0 := Iff.rfl
theorem pn_le (F : Window) : pn F ≤ F := fun _ h => h.1
theorem dn_mono {F G : Window} (h : G ≤ F) : dn w G ≤ dn w F := fun _ hz => ⟨hz.1, h hz.2⟩
theorem ret_mem {F : Window} {u : ℂ} (h : u ∈ points F) (h0 : u ≠ 0) : ret w u ∈ points (dn w F) :=
  mem_dn.2 ⟨fun e => h0 (ret_eq.1 e), by rwa [inv_ret]⟩

theorem dn_image (F : Window) : points (dn w F) = ret w '' (points F \ {0}) := by
  ext z
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨inv w z, ⟨h2, fun h => h1 (inv_eq_zero'.1 h)⟩, ret_inv w z⟩
  · rintro ⟨u, ⟨h1, h2⟩, rfl⟩; exact ret_mem h1 h2

theorem conf (F : Window) : IsConformalBijection (inv w) (dn w F : Set ℂ) (pn F : Set ℂ) := by
  refine ⟨fun z hz => (diff_inv hz.1).differentiableWithinAt, fun z hz => ⟨hz.2, fun h => hz.1 (inv_eq_zero'.1 h)⟩,
    fun x _ y _ h => ?_, fun u hu => ⟨ret w u, ret_mem hu.1 hu.2, inv_ret w u⟩⟩
  rw [← ret_inv w x, h, ret_inv]

/-- The field on the image. -/
def Ph (w : ℂ) (F : Window) (T : Fld F) : Fld (dn w F) := P212.pull (conf F) (restrictField (pn F) T)

/-- The transported test. -/
def tst (w : ℂ) (F : Window) (φ : Test (dn w F)) : Test F := asTest F (confPushTest (conf F) φ)

theorem Ph_apply {F : Window} (T : Fld F) (φ : Test (dn w F)) : Ph w F T φ = T (tst w F φ) :=
  (P212.pull_apply _ _ _).trans (P201.res_ap (pn_le F) T _)

theorem measurable_Ph (F : Window) : Measurable (Ph w F) :=
  (P212.measurable_pull _).comp (Lib.N2_3R.measurable_restrictField (pn_le F))

theorem coe_tst (F : Window) (φ : Test (dn w F)) : (tst w F φ : ℂ → ℝ) = confPushTest (conf F) φ :=
  P201.coe_up (pn_le F) _

theorem tst_supp (F : Window) (φ : Test (dn w F)) : tsupport (tst w F φ) ⊆ points (pn F) := by
  rw [coe_tst]; exact (confPushTest (conf F) φ).tsupport_subset

/-- The variance after the transport. -/
theorem green_tst {F G : Window} (h : G ≤ F) (φ : Test (dn w F)) :
    greenCov (points G) (tst w F φ) (tst w F φ) = greenCov (points (dn w G)) φ φ := by
  have h0 : (0 : ℂ) ∉ tsupport (tst w F φ) := fun h0 => (tst_supp F φ h0).2 rfl
  refine (Lib.N21_2.greenCov_remove_point G.isOpen 0 _ _ h0 h0).trans ?_
  rw [coe_tst]
  refine Lib.N4_1.greenCov_subdomain_transport (conf F) (D := points (dn w G)) (E := points G \ {0}) (dn_mono h)
    (dn w G).isOpen (pn G).isOpen ?_ φ φ
  exact (conf G).2.image_eq

theorem int_tst (F : Window) (φ : Test (dn w F)) (u : ℂ → ℝ) :
    ∫ y, u y * tst w F φ y = ∫ x, u (inv w x) * φ x := by
  rw [coe_tst]; exact integral_mul_confPushTest (conf F) φ u

theorem adm_pn {F : Window} (hF : ZBAdmissible F) : ZBAdmissible (pn F) := InteractingSLE.GFF.zbAdmissible_mono (pn_le F) hF
theorem adm_dn {F : Window} (hF : ZBAdmissible F) : ZBAdmissible (dn w F) := zbAdmissible_of_conf (conf F) (adm_pn hF)

/-- **The law of the image field.** -/
theorem Ph_law {F : Window} (hF : ZBAdmissible F) (m : ℝ) :
    (gffLaw F fun _ => m).map (Ph w F) = gffLaw (dn w F) fun _ => m := by
  have := P202.isProbability_gff hF m
  have hU := adm_dn (w := w) hF
  refine Lib.N27_1Fin.map_eq_gff hU (P202.locInt_const _ _)
    (Lib.N26_1Fin.gff_of_char hU (P202.locInt_const _ _) (measurable_Ph F) fun φ => ?_)
  have h := P202.gff_char_const hF m (tst w F φ)
  have e := int_tst F φ fun _ => m
  simp only [Ph_apply]
  rw [h, green_tst le_rfl, ← e, integral_const_mul]

theorem ae_Ph {F : Window} (hF : ZBAdmissible F) {m : ℝ} {p : Fld (dn w F) → Prop}
    (h : ∀ᵐ T ∂gffLaw (dn w F) (fun _ => m), p T) : ∀ᵐ T ∂gffLaw F (fun _ => m), p (Ph w F T) := by
  rw [← Ph_law hF m] at h
  exact ae_of_ae_map (measurable_Ph F).aemeasurable h

theorem invFun_eq (F : Window) : EqOn (Function.invFunOn (inv w) (dn w F : Set ℂ)) (ret w) (pn F : Set ℂ) := by
  intro u hu
  have h := (conf (w := w) F).2.injOn.leftInvOn_invFunOn (ret_mem (w := w) hu.1 hu.2)
  rwa [inv_ret] at h

theorem tst_val (F : Window) (φ : Test (dn w F)) : (tst w F φ : ℂ → ℝ) = confPullFun (ret w) (pn F) φ := by
  rw [coe_tst]
  exact SupercriticalConformalCovariance.Reversal.confPullFun_congr_on (invFun_eq F) φ

/-- Restriction to a smaller window commutes with the inversion. -/
theorem Ph_restrict {F G : Window} (h : G ≤ F) (T : Fld F) :
    restrictField (dn w G) (Ph w F T) = Ph w G (restrictField G T) := by
  refine DFunLike.ext _ _ fun φ => ?_
  rw [P201.res_ap (dn_mono h), Ph_apply, Ph_apply, P201.res_ap h]
  congr 1
  refine DFunLike.coe_injective ?_
  rw [P201.coe_up h, tst_val, tst_val, P201.coe_up (dn_mono h)]
  funext y
  by_cases hy : y ∈ (pn G : Set ℂ)
  · rw [confPullFun_of_mem hy, confPullFun_of_mem (show y ∈ (pn F : Set ℂ) from ⟨h hy.1, hy.2⟩)]
  · rw [confPullFun_of_notMem hy]
    by_cases hF : y ∈ (pn F : Set ℂ)
    · rw [confPullFun_of_mem hF, P212.test_zero φ (z := ret w y), mul_zero]
      intro h2
      exact hy ⟨by have := h2.2; rwa [inv_ret] at this, hF.2⟩
    · rw [confPullFun_of_notMem hF]

end CriticalFK.P223
