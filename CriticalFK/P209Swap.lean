import CriticalFK.P209Count
import CriticalFK.P209Par

/-! P209: the field at a wall given the wall and the cut layer, by the two ways to count the pairs. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal Classical

namespace CriticalFK.P209
open S10 P202

/-- The parent. -/
def par (θ : Prm) (x : AuxiliaryField × ℕ) : ℕ := pr (Rl θ) x

/-- The cut layer. -/
def LD (θ : Prm) (x : AuxiliaryField × ℕ) : Layer := ld x.1 θ.s θ.t (wl false x) (wl true (x.1, par θ x))

theorem par_eq {θ : Prm} {J : AuxiliaryField} (hJ : Nice J) {n m : ℕ} (h : Rl θ J n m) : par θ (J, n) = m :=
  Rl.unique hJ (pr_spec (R := Rl θ) (x := (J, n)) ⟨m, h⟩) h

theorem LD_eq {θ : Prm} {J : AuxiliaryField} (hJ : Nice J) {n m : ℕ} (h : Rl θ J n m) :
    LD θ (J, n) = ld J θ.s θ.t (wl false (J, n)) (wl true (J, m)) := by
  unfold LD; rw [par_eq hJ h]

/-- The value at the parent has norm at most one. -/
theorem LP_le {J : AuxiliaryField} (hJ : Nice J) {E : Set Wall} {t : Side} {φ : PlaneTest} {m : ℕ}
    (hx : (J, m) ∈ Az true E t φ) : ‖LP t φ (canon (wl true (J, m)), lay t (cl true (J, m)))‖ ≤ 1 := by
  have hv := valid_of (hJ.valid true) ⟨m, on_occurs hx.1⟩
  have e := sw_canon hv t
  have hs : tsupport (φ : ℂ → ℝ) ⊆ points (sideWindow (wl true (J, m)) t) := e ▸ hx.2.2
  unfold LP
  refine norm_charGaussian_le _ ?_
  simp only [e]
  exact P201.Adm.gv_nonneg (sideWindow_adm hv t) (offL_le _ _) (⟨φ, φ.contDiff, φ.hasCompactSupport, hs⟩ : Test _)

/-- **One pair.** -/
theorem swap_pt {J : AuxiliaryField} (hJ : Nice J) {θ : Prm} {φ : PlaneTest} {B : Set (Wall × Layer)} {n m : ℕ}
    (h : Rel θ φ B J n m) : (J, m) ∈ Az true θ.Et θ.t φ ∧
      cis (lf false (J, n) φ) = cis (θ.κ * mass φ) * cis (lf true (J, m) φ) ∧
      LP θ.s φ (canon (wl false (J, n)), LD θ (J, n)) =
        cis (θ.κ * mass φ) * LP θ.t φ (canon (wl true (J, m)), lay θ.t (cl true (J, m))) := by
  obtain ⟨h, hs, -⟩ := h
  have hWv := valid_of (hJ.valid false) h.occF
  have hPv := valid_of (hJ.valid true) h.occT
  have h1 := enc_sub (hJ.valid true) hWv h.occT h.enc
  refine ⟨⟨h.onT, h.inT, ?_⟩, ?_, ?_⟩
  · rw [sw_canon hPv]
    refine hs.trans ?_
    rw [points_sideWindow hWv, points_sideWindow hPv]
    exact preimage_mono h1
  · have h2 := (gap_spec hJ h.occF h.occT).2 φ
    rw [h.gap] at h2
    show cis (liftAtWall J (wl false (J, n)) φ) = _ * cis (liftAtWall J (wl true (J, m)) φ)
    rw [h2, add_comm, Lib.N21_2.cis_add]
  · rw [LD_eq hJ h]
    have h2 := ld_LP hJ h.occF h.occT h.enc hs
    rw [h.gap] at h2
    have e1 : ∀ (V : Wall) (_ : V.Valid) (s : Side) (A : Layer), LP s φ (canon V, A) = LP s φ (V, A) := fun V hV s A => by
      unfold LP; simp only [sw_canon hV, sw_eq hV]
    rw [e1 _ hWv, h2, e1 _ hPv]
    congr 3
    exact (lay_canon hPv θ.t J).symm

section
variable (ha : U6_1a) (hb : U6_1b) (hh : U6_1h) {G : Set AuxiliaryField} (hG : Gd G) {θ : Prm}
  (hf : MeasurableSet θ.Ef) (ht : MeasurableSet θ.Et)
include ha hb hh hG hf ht

theorem aem_LD : AEMeasurable (LD θ) (ct.restrict (Yy θ)) := by
  have hN := hG.ae.mono hG.nice
  have h1 := aem_pr (R := Rl θ) (fun n m => null_rl hb hh hf ht hN n m)
  let g : (AuxiliaryField × ℕ) × ℕ → Layer := fun q => LM hb hh θ.s θ.t q.2 q.1.2 q.1.1
  have hg : Measurable g := measurable_from_prod_countable_left fun n =>
    measurable_from_prod_countable_left fun m => measurable_LM hb hh ha θ.s θ.t n m
  have h2 : AEMeasurable (fun x : AuxiliaryField × ℕ => g ((x.1, pr (Rl θ) x), x.2)) ct :=
    hg.comp_aemeasurable (h1.prodMk measurable_snd.aemeasurable)
  refine h2.restrict.congr ?_
  refine (ae_restrict_iff'₀ (null_yy hb hh hG hf ht)).2 (ae_ct.2 ?_)
  filter_upwards [hN, ae_LM hb hh hN] with J hJ hL n ⟨m, hm⟩
  show LM hb hh θ.s θ.t n (par θ (J, n)) J = LD θ (J, n)
  rw [LD_eq hJ hm, par_eq hJ hm]
  exact (hL θ.s θ.t n m hm.onF hm.onT).symm

theorem yy_mass (hff : cam false (Prod.snd ⁻¹' (canon ⁻¹' θ.Ef)) < ∞) : ct (Yy θ) < ∞ := by
  rw [← on_mass hb hh false hf] at hff
  exact (measure_mono (show Yy θ ⊆ {x | x ∈ On false ∧ canon (wl false x) ∈ θ.Ef} from
    fun x hx => hx.elim fun m hm => ⟨hm.onF, hm.inF⟩)).trans_lt hff

variable (hff : cam false (Prod.snd ⁻¹' (canon ⁻¹' θ.Ef)) < ∞) (htf : cam true (Prod.snd ⁻¹' (canon ⁻¹' θ.Et)) < ∞)
include hff htf

/-- **The field given the wall and the cut layer.** -/
theorem swap_id (φ : PlaneTest) {B : Set (Wall × Layer)} (hB : MeasurableSet B) :
    ∫ x in YR (Rel θ φ B), cis (lf false x φ) ∂ct =
      ∫ x in YR (Rel θ φ B), LP θ.s φ (canon (wl false x), LD θ x) ∂ct := by
  set R := Rel θ φ B with hRdef
  set A₀ := Az true θ.Et θ.t φ with hA₀
  have hA₀m : MeasurableSet A₀ := measurableSet_az hh true ht θ.t φ
  have hGct : ∀ᵐ x ∂ct, x.1 ∈ G := ae_ct.2 (hG.ae.mono fun J hJ _ => hJ)
  have hR : ∀ n m, NullMeasurableSet {J | R J n m} auxiliaryLaw := null_rel ha hb hh hG hf ht φ hB
  have hu : ∀ᵐ J ∂auxiliaryLaw, ∀ n m m', R J n m → R J n m' → m = m' :=
    hG.ae.mono fun J hJ n m m' h h' => Rl.unique (hG.nice J hJ) h.1 h'.1
  have hsub : YR R ⊆ Yy θ := fun x hx => hx.imp fun m hm => hm.1
  have hfin : ct (YR R) < ∞ := (measure_mono hsub).trans_lt (yy_mass ha hb hh hG hf ht hff)
  have hYm : NullMeasurableSet (YR R) ct := null_yr hR
  have hAfin : ct A₀ < ∞ := az_mass hb hh true ht htf θ.t φ
  have hcm : Measurable fun T : PlaneField => cis (T φ) :=
    Lib.N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply φ)
  let v1 : AuxiliaryField × ℕ → ℂ := fun x => cis (lf true x φ)
  let v2 : AuxiliaryField × ℕ → ℂ := fun x => LP θ.t φ (canon (wl true x), lay θ.t (cl true x))
  have hmo : ct.restrict A₀ ≤ ct.restrict (On true) := Measure.restrict_mono_set _ fun x hx => hx.1
  have hv1 : AEMeasurable v1 (ct.restrict A₀) := hcm.comp_aemeasurable ((lf_aem hb hh true).mono_measure hmo)
  have hv2 : AEMeasurable v2 (ct.restrict A₀) := by
    refine (measurable_LP θ.t φ).comp_aemeasurable (AEMeasurable.prodMk
      (measurable_canon.comp (measurable_wl hh true)).aemeasurable ?_)
    exact (measurable_lay ha θ.t).comp_aemeasurable ((cl_map hb hh true).1.mono_measure hmo)
  let u : AuxiliaryField × ℕ → ℂ := A₀.indicator fun x => v1 x - v2 x
  have hum : AEMeasurable u ct := (aemeasurable_indicator_iff hA₀m).2 (hv1.sub hv2)
  have hv2b : ∀ x ∈ A₀, x.1 ∈ G → ‖v2 x‖ ≤ 1 := fun x hx hJ => LP_le (hG.nice _ hJ) hx
  have hub : ∀ᵐ x ∂ct, ‖u x‖ ≤ 2 := by
    filter_upwards [hGct] with x hJ
    by_cases hx : x ∈ A₀
    · rw [show u x = v1 x - v2 x from indicator_of_mem hx _]
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖v1 x‖ = 1 := norm_cis _
      linarith [hv2b x hx hJ]
    · rw [show u x = 0 from indicator_of_notMem hx _, norm_zero]; exact zero_le_two
  have : IsFiniteMeasure (ct.restrict A₀) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hi1 : Integrable v1 (ct.restrict A₀) :=
    Integrable.of_bound hv1.aestronglyMeasurable 1 (ae_of_all _ fun x => (norm_cis _).le)
  have hi2 : Integrable v2 (ct.restrict A₀) := Integrable.of_bound hv2.aestronglyMeasurable 1
    ((ae_restrict_iff' hA₀m).2 (hGct.mono fun x hJ hx => hv2b x hx hJ))
  have h0 : ∀ k : ℕ, ∫ x in {x | NR R x = k}, u x ∂ct = 0 := by
    intro k
    have h1 : ∫ x in {x | NR R x = k}, u x ∂ct = ∫ x in A₀ ∩ {x | NR R x = k}, (v1 x - v2 x) ∂ct := by
      show ∫ x in {x | NR R x = k}, A₀.indicator (fun x => v1 x - v2 x) x ∂ct = _
      rw [integral_indicator hA₀m, Measure.restrict_restrict hA₀m]
    have hle : ct.restrict (A₀ ∩ {x | NR R x = k}) ≤ ct.restrict A₀ := Measure.restrict_mono_set _ inter_subset_left
    rw [h1, integral_sub (hi1.mono_measure hle) (hi2.mono_measure hle)]
    exact sub_eq_zero.2 (par_exhaust ha hb hh hG hf ht htf φ hB k)
  have main := swap hR hu hfin hum hub h0
  -- back to the walls of the first kind
  have hpt : ∀ᵐ x ∂ct.restrict (YR R), cis (lf false x φ) - LP θ.s φ (canon (wl false x), LD θ x) =
      cis (θ.κ * mass φ) * u (x.1, pr R x) ∧ ‖LP θ.s φ (canon (wl false x), LD θ x)‖ ≤ 1 := by
    refine (ae_restrict_iff'₀ hYm).2 (hGct.mono ?_)
    rintro ⟨J, n⟩ hJ hx
    have hs := pr_spec hx
    obtain ⟨h1, h2, h3⟩ := swap_pt (hG.nice J hJ) hs
    refine ⟨?_, ?_⟩
    · rw [h2, h3, show u (J, pr R (J, n)) = v1 (J, pr R (J, n)) - v2 (J, pr R (J, n)) from indicator_of_mem h1 _, mul_sub]
    · rw [h3, norm_mul, norm_cis, one_mul]; exact LP_le (hG.nice J hJ) h1
  have : IsFiniteMeasure (ct.restrict (YR R)) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hw1 : Integrable (fun x => cis (lf false x φ)) (ct.restrict (YR R)) := by
    refine Integrable.of_bound (AEMeasurable.aestronglyMeasurable (hcm.comp_aemeasurable
      ((lf_aem hb hh false).mono_measure ?_))) 1 (ae_of_all _ fun x => (norm_cis _).le)
    exact Measure.restrict_mono_set _ fun x hx => (hsub hx).elim fun m hm => hm.onF
  have hw2 : Integrable (fun x => LP θ.s φ (canon (wl false x), LD θ x)) (ct.restrict (YR R)) := by
    refine Integrable.of_bound (AEMeasurable.aestronglyMeasurable ((measurable_LP θ.s φ).comp_aemeasurable
      ((measurable_canon.comp (measurable_wl hh false)).aemeasurable.prodMk
        ((aem_LD ha hb hh hG hf ht).mono_measure (Measure.restrict_mono_set _ hsub))))) 1 (hpt.mono fun x hx => hx.2)
  rw [← sub_eq_zero, ← integral_sub hw1 hw2]
  refine (integral_congr_ae (hpt.mono fun x hx => hx.1)).trans ?_
  rw [integral_const_mul, main, mul_zero]
end

end CriticalFK.P209
