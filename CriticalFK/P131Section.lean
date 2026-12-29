import CriticalFK.P131Law
import MoT.S33P1Def

/-! P131: the chart of the strict maximum as a Borel function, and what the marking identity says about it. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Anc6
open scoped ENNReal NNReal
namespace CriticalFK.P131
open CriticalFK.S04 CriticalFK.S06 CriticalFK.P91

variable {γ s : ℝ}

/-- The dilation by `e^t`. -/
def dil (γ t : ℝ) (h : HField) : HField := S06P9.dl γ (Real.exp t) h

theorem toStrip_dil (t : ℝ) (h : HField) : toStrip γ (dil γ t h) = slide t (toStrip γ h) := by
  unfold dil; rw [S06P9.toStrip_dl γ (Real.exp_pos t), Real.log_exp]

theorem toStrip_inj {h h' : HField} (e : toStrip γ h = toStrip γ h') : h = h' := by
  rw [← S06P9.ofStrip_toStrip γ h, e, S06P9.ofStrip_toStrip]

theorem dil_dil (t u : ℝ) (h : HField) : dil γ t (dil γ u h) = dil γ (t + u) h := by
  refine toStrip_inj (γ := γ) ?_
  rw [toStrip_dil, toStrip_dil, toStrip_dil, S06O3.slide_slide, add_comm]

theorem dil_zero (h : HField) : dil γ 0 h = h := by
  unfold dil S06P9.dl
  rw [Real.exp_zero, Complex.ofReal_one]
  exact (S03S2.chg_congr' γ (fun z _ => by simp [mulChart]) h).trans (chg_id γ h)

theorem dil_eq (t : ℝ) (h : HField) : dil γ t h = chg γ hWin (fun z : ℂ => ((Real.exp t : ℝ) : ℂ) * z) h := rfl

theorem measurable_mulFam (γ : ℝ) : Measurable fun q : HField × ℝ => chg γ hWin (fun z : ℂ => ((Real.exp q.2 : ℝ) : ℂ) * z) q.1 := by
  refine S05M6.measurable_chg_family γ (F := fun (t : ℝ) (z : ℂ) => ((Real.exp t : ℝ) : ℂ) * z) (fun t => ?_) fun z _ => ?_
  · exact conf_mul_half (Real.exp_pos t)
  · exact (Complex.measurable_ofReal.comp Real.measurable_exp).mul_const z

theorem measurable_dil (γ : ℝ) : Measurable fun q : ℝ × HField => dil γ q.1 q.2 := by
  have e : (fun q : ℝ × HField => dil γ q.1 q.2) =
      (fun q : HField × ℝ => chg γ hWin (fun z : ℂ => ((Real.exp q.2 : ℝ) : ℂ) * z) q.1) ∘ Prod.swap :=
    funext fun q => dil_eq q.1 q.2
  rw [e]; exact (measurable_mulFam γ).comp measurable_swap

/-- The field in the chart of two marks. -/
def mv (γ : ℝ) (h : HField) (a b : ℝ) : HField := chg γ hWin (S33P1.markChart a b) h

theorem measurable_mv (γ : ℝ) : Measurable fun q : HField × (ℝ × ℝ) => mv γ q.1 q.2.1 q.2.2 := by
  refine S05M6.measurable_chg_family γ (F := fun ω : ℝ × ℝ => S33P1.markChart ω.1 ω.2) (fun ω => S33P1.conf_mark _ _) fun z _ => ?_
  unfold S33P1.markChart
  fun_prop

/-- **The centering map**: `h = e^t`-dilation of a field of `S`, as a Borel function of `h`. -/
theorem exists_center {S : Set HField} (hS : MeasurableSet S) (hT : ∀ k ∈ S, S24N1D.Top γ k) :
    ∃ (U : Set HField) (Φ : HField → ℝ × HField), MeasurableSet U ∧ Measurable Φ ∧
      (∀ h ∈ U, (Φ h).2 ∈ S ∧ h = dil γ (Φ h).1 (Φ h).2) ∧
      ∀ t, ∀ k ∈ S, dil γ t k ∈ U ∧ Φ (dil γ t k) = (t, k) := by
  let X := {q : ℝ × HField // q.2 ∈ S}
  have mX : MeasurableSet {q : ℝ × HField | q.2 ∈ S} := measurable_snd hS
  have : StandardBorelSpace X := mX.standardBorel
  let f : X → HField := fun q => dil γ q.1.1 q.1.2
  have mf : Measurable f := (measurable_dil γ).comp measurable_subtype_coe
  have inj : Function.Injective f := by
    rintro ⟨⟨t, k⟩, hk⟩ ⟨⟨u, k'⟩, hk'⟩ (e : dil γ t k = dil γ u k')
    have e1 : k' = dil γ (-u + t) k := by rw [← dil_dil, e, dil_dil, neg_add_cancel, dil_zero]
    have h0 : -u + t = 0 := S24N1D.top_rigid (hT k hk) (show S24N1D.Top γ (dil γ (-u + t) k) from e1 ▸ hT k' hk')
    rw [h0, dil_zero] at e1
    exact Subtype.ext (Prod.ext (by show t = u; linarith) e1.symm)
  have E := mf.measurableEmbedding inj
  obtain ⟨Φ, mΦ, hΦ⟩ := E.exists_measurable_extend (g := Subtype.val) measurable_subtype_coe fun _ => ⟨(0, 0)⟩
  have hΦ' : ∀ q : X, Φ (f q) = q.1 := fun q => congrFun hΦ q
  refine ⟨range f, Φ, E.measurableSet_range, mΦ, ?_, fun t k hk => ⟨⟨⟨(t, k), hk⟩, rfl⟩, hΦ' ⟨(t, k), hk⟩⟩⟩
  rintro _ ⟨q, rfl⟩
  rw [hΦ']; exact ⟨q.2, rfl⟩

/-- **The re-marked disk in its centered chart has the law of the disk.** -/
theorem marking_center (hid : MarkingIdentity γ s) {S U : Set HField} {Φ : HField → ℝ × HField}
    (mU : MeasurableSet U) (mΦ : Measurable Φ) (h1 : ∀ h ∈ U, (Φ h).2 ∈ S ∧ h = dil γ (Φ h).1 (Φ h).2)
    (h2 : ∀ t, ∀ k ∈ S, dil γ t k ∈ U ∧ Φ (dil γ t k) = (t, k)) (hS : ∀ᵐ h ∂diskHalfLaw γ s, h ∈ S)
    {B : Set HField} (mB : MeasurableSet B) :
    diskHalfLaw γ s B = ∫⁻ h, (ENNReal.ofReal s)⁻¹ ^ 2 *
      ∫⁻ b, (halfLength γ h) {a | mv γ h a b ∈ U ∧ (Φ (mv γ h a b)).2 ∈ B} ∂halfLength γ h ∂diskHalfLaw γ s := by
  set E : Set HField := {h | h ∈ U ∧ (Φ h).2 ∈ B} with hE
  have mE : MeasurableSet E := mU.inter (measurable_snd.comp mΦ mB)
  have key : ∀ (t : ℝ) (h : HField), h ∈ E → dil γ t h ∈ E := fun t h hh => by
    obtain ⟨b1, b2⟩ := h1 h hh.1
    obtain ⟨c1, c2⟩ := h2 (t + (Φ h).1) _ b1
    rw [← dil_dil, ← b2] at c1 c2
    exact ⟨c1, by rw [c2]; exact hh.2⟩
  obtain ⟨F, mF, hF⟩ := S33P1.exists_lift (γ := γ) (G := E.indicator fun _ => (1 : ℝ≥0∞)) (measurable_const.indicator mE) (by
    intro h a ha
    have e : chg γ hWin (For.affChart a 0) h = dil γ (Real.log a) h := by
      rw [S33P1.aff_zero, dil, Real.exp_log ha]; rfl
    rw [e]
    by_cases hh : h ∈ E
    · rw [indicator_of_mem hh, indicator_of_mem (key _ _ hh)]
    · rw [indicator_of_notMem hh, indicator_of_notMem fun h' => hh ?_]
      have := key (-Real.log a) _ h'
      rwa [dil_dil, neg_add_cancel, dil_zero] at this)
  have h3 := hid F (fun _ => 1) mF measurable_const (fun _ => ENNReal.one_ne_top) fun _ _ _ => rfl
  simp only [one_mul, hF] at h3
  have e1 : ∫⁻ h, E.indicator (fun _ => (1 : ℝ≥0∞)) h ∂diskHalfLaw γ s = diskHalfLaw γ s B := by
    rw [lintegral_indicator_const mE, one_mul]
    refine measure_congr ?_
    filter_upwards [hS] with h hh
    obtain ⟨c1, c2⟩ := h2 0 h hh
    rw [dil_zero] at c1 c2
    refine propext ⟨fun h' => ?_, fun h' => ⟨c1, ?_⟩⟩
    · have : (Φ h).2 ∈ B := h'.2
      rwa [c2] at this
    · show (Φ h).2 ∈ B
      rw [c2]; exact h'
  rw [← e1, h3]
  refine lintegral_congr fun h => ?_
  congr 1
  refine lintegral_congr fun b => ?_
  have mb : Measurable fun a : ℝ => mv γ h a b :=
    (measurable_mv γ).comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  have e2 : (fun a => E.indicator (fun _ => (1 : ℝ≥0∞)) (chg γ hWin (S33P1.markChart a b) h)) =
      ((fun a => mv γ h a b) ⁻¹' E).indicator fun _ => 1 := rfl
  rw [e2, lintegral_indicator_const (mb mE), one_mul]; rfl

end CriticalFK.P131
