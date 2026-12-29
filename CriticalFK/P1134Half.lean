import CriticalFK.P1097Interfaces
import CriticalFK.P201Window
import CriticalFK.P206GaussianExhaustion
import IGBlueprint.Lib.N32_3FinSpB

/-! P1134: a split of a random open set into a selected part `W` and the rest.
The new record contains the old one and the readings of the field on all tests
inside the rest. The centred characters of tests inside `W` are orthogonal to
the characters of the new record. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1134
open P201 (gv gv_congr gv_smul gv_union meas_gv)
open P801
open IGBlueprint.Lib.N32_3FinSp (Wgt ev continuous_ev norm_ev ev_add char_ev cis_neg_mul wt_mem wt_not law_reads zeroC)
open IGBlueprint.Lib.N25_3Fin (wt)
open IGBlueprint.Lib.N25_1Fin (integral_mul_condExp continuous_cis norm_cis cis_add)

/-- `W` is one side of a splitting of `O` into two disjoint open sets. -/
def Split (O W : Window) : Prop :=
  ∃ R : Window, points O = points W ∪ points R ∧ Disjoint (points W) (points R)

/-- The support of a test lies in `O` and off `W`. -/
def Rest {U : Window} (O W : Window) (b : Test U) : Prop :=
  tsupport b ⊆ points O ∧ Disjoint (tsupport b) (points W)

theorem gv_zero_of {U W : Window} {φ : Test U} (h : ∀ z ∈ points W, φ z = 0) : gv (points W) φ = 0 := by
  have h1 : gv (points W) φ = gv (points W) ((0 : ℝ) • φ) := gv_congr W fun z hz => by
    show φ z = 0 * φ z
    rw [h z hz, zero_mul]
  rw [h1, gv_smul]; ring

section Det
variable {U O W : Window} (hU : Bornology.IsBounded (points U))
include hU

theorem vnn (hO : O ≤ U) (φ : Test U) : 0 ≤ gv (points O) φ := P201.gv_nonneg hU hO φ

theorem gv_split (hO : O ≤ U) (hs : Split O W) {a b : Test U}
    (ha : tsupport a ⊆ points W) (hb : Rest O W b) :
    gv (points O) (a + b) = gv (points W) a + gv (points O) b := by
  obtain ⟨R, hR, hd⟩ := hs
  have hWO : W ≤ O := fun z hz => hR.symm.subset (Or.inl hz)
  have hRO : R ≤ O := fun z hz => hR.symm.subset (Or.inr hz)
  have hbW : ∀ z ∈ points W, b z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => Set.disjoint_left.1 hb.2 h hz
  have haR : ∀ z ∈ points R, a z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => Set.disjoint_left.1 hd (ha h) hz
  have e (φ : Test U) : gv (points O) φ = gv (points W) φ + gv (points R) φ := by
    rw [hR]; exact gv_union hU hd (hWO.trans hO) (hRO.trans hO) φ
  rw [e, e b, gv_zero_of hbW, zero_add]
  congr 1
  · exact gv_congr W fun z hz => by show a z + b z = a z; rw [hbW z hz, add_zero]
  · exact gv_congr R fun z hz => by show a z + b z = b z; rw [haR z hz, zero_add]

end Det

variable {Ω : Type} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {U : Window} {G : Set Ω} {h g : Ω → Fld U} {O W : Ω → Window}

theorem meas_disjoint {K : Set ℂ} (hK : IsClosed K) :
    MeasurableSet {W : Window | Disjoint K (points W)} := by
  let V : Window := ⟨Kᶜ, hK.isOpen_compl⟩
  have he : {W : Window | Disjoint K (points W)} = {W : Window | W ≤ V} := by
    ext W
    exact ⟨fun h z hz hzK => Set.disjoint_left.1 h hzK hz,
      fun h => Set.disjoint_left.2 fun z hzK hz => h hz hzK⟩
  rw [he]
  exact P201.meas_wle measurable_id measurable_const

/-- The standing data. -/
structure Setup (𝒢 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω) (U : Window)
    (G : Set Ω) (h g : Ω → Fld U) (O W : Ω → Window) : Prop where
  bdd : Bornology.IsBounded (points U)
  full : FullRecordOn 𝒢 P U G h g O
  mW : Measurable[𝒢] W
  split : ∀ᵐ ω ∂P, ω ∈ G → Split (O ω) (W ω)

theorem known_of {S : Set Ω} (hS : MeasurableSet[𝒢] S) : Known P 𝒢 S :=
  ⟨S, hS, ae_of_all _ fun _ => Iff.rfl⟩

omit mΩ in
theorem pairM {m : MeasurableSpace Ω} {k : Ω → Fld U} (hk : Measurable[m] k) (φ : Test U) :
    Measurable[m] fun ω => k ω φ := (LQGMetric.measurable_distOn_apply φ).comp hk

/-- The events on which a test lies in one of the parts. -/
def inW (G : Set Ω) (W : Ω → Window) (a : Test U) : Set Ω := {ω | ω ∈ G ∧ tsupport a ⊆ points (W ω)}
def inR (G : Set Ω) (O W : Ω → Window) (b : Test U) : Set Ω := {ω | ω ∈ G ∧ Rest (O ω) (W ω) b}

namespace Setup
variable (S : Setup 𝒢 P U G h g O W)
include S

theorem inW_meas (a : Test U) : MeasurableSet[𝒢] (inW G W a) :=
  S.full.success.inter (S.mW (Lib.N2_3.measurableSet_subset_window a.hasCompactSupport.isCompact))

theorem inR_meas (b : Test U) : MeasurableSet[𝒢] (inR G O W b) :=
  S.full.success.inter
    ((S.full.om (Lib.N2_3.measurableSet_subset_window b.hasCompactSupport.isCompact)).inter
      (S.mW (meas_disjoint (isClosed_tsupport b))))

theorem varW (φ : Test U) : Measurable[𝒢] fun ω => gv (points (W ω ⊓ U)) φ :=
  (meas_gv S.bdd φ).comp S.mW

theorem varO (φ : Test U) : Measurable[𝒢] fun ω => gv (points (O ω ⊓ U)) φ :=
  (meas_gv S.bdd φ).comp S.full.om

theorem incl : ∀ᵐ ω ∂P, ω ∈ G → O ω ≤ U ∧ W ω ≤ U ∧ Split (O ω) (W ω) := by
  filter_upwards [S.full.sub, S.split] with ω h1 h2 hG
  obtain ⟨R, hR, hd⟩ := h2 hG
  exact ⟨h1 hG, (show W ω ≤ O ω from fun z hz => hR.symm.subset (Or.inl hz)).trans (h1 hG),
    R, hR, hd⟩

theorem wV (φ : Test U) : Wgt P 𝒢 fun ω => ev (gv (points (W ω ⊓ U)) φ) :=
  Wgt.var (S.varW φ).stronglyMeasurable.aestronglyMeasurable

theorem wg (φ : Test U) : Wgt P 𝒢 fun ω => cis (g ω φ) :=
  Wgt.char (pairM S.full.gm φ).stronglyMeasurable.aestronglyMeasurable

omit [MeasurableSpace Ω] S in
theorem _root_.CriticalFK.P1134.wh [mΩ : MeasurableSpace Ω] {P : Measure Ω} {k : Ω → Fld U}
    (hk : Measurable k) (φ : Test U) : Wgt P mΩ fun ω => cis (k ω φ) :=
  Wgt.char (pairM hk φ).stronglyMeasurable.aestronglyMeasurable

variable [IsProbabilityMeasure P]

/-- Characters of the field against a weight of the old record. -/
theorem char_int {w : Ω → ℂ} (hw : Wgt P 𝒢 w) (hw0 : ∀ ω, ω ∉ G → w ω = 0) (χ : Test U) :
    ∫ ω, w ω * cis (h ω χ) ∂P =
      ∫ ω, w ω * (cis (g ω χ) * ev (gv (points (O ω ⊓ U)) χ)) ∂P := by
  let f : Ω → ℂ := fun ω => cis (h ω χ)
  let c : Ω → ℂ := fun ω => cis (g ω χ) * ev (gv (points (O ω ⊓ U)) χ)
  have hle := S.full.le
  have hG := S.full.success
  have hc : Wgt P 𝒢 c := (S.wg χ).mul
    (Wgt.var (S.varO χ).stronglyMeasurable.aestronglyMeasurable)
  have hf : Integrable f P := (wh S.full.hm χ).int
  have hcm : StronglyMeasurable[𝒢] c :=
    ((continuous_cis.measurable.comp (pairM S.full.gm χ)).mul
      (continuous_ev.measurable.comp (S.varO χ))).stronglyMeasurable
  have hci : Integrable c P := (hc.mono hle).int
  have key : G.indicator c =ᵐ[P] P[G.indicator f | 𝒢] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hle (hf.indicator (hle _ hG))
      (fun _ _ _ => (hci.indicator (hle _ hG)).integrableOn) (fun E hE _ => ?_)
      (hcm.indicator hG).aestronglyMeasurable
    rw [setIntegral_indicator (hle _ hG), setIntegral_indicator (hle _ hG),
      S.full.cond (E ∩ G) (hE.inter hG) inter_subset_right χ]
    refine setIntegral_congr_ae (hle _ (hE.inter hG)) ?_
    filter_upwards [S.incl] with ω h1 h2
    have h3 := (h1 h2.2).1
    show cis _ * ev _ = _
    rw [inf_eq_left.2 h3, ← char_ev _ (vnn S.bdd h3 χ)]
    rfl
  have h1 : ∀ k : Ω → ℂ, ∀ ω, w ω * k ω = w ω * G.indicator k ω := fun k ω => by
    by_cases hω : ω ∈ G
    · rw [indicator_of_mem hω]
    · rw [hw0 ω hω, zero_mul, zero_mul]
  show ∫ ω, w ω * f ω ∂P = ∫ ω, w ω * c ω ∂P
  simp only [h1 f, h1 c]
  rw [integral_mul_condExp hle hw.1 hw.2 (hf.indicator (hle _ hG))]
  exact integral_congr_ae (key.mono fun ω h => by simp only [h])

/-- The centred character of a test, minus its mean on `W`. -/
theorem half_two {a : Test U} {w : Ω → ℂ} (hw : Wgt P 𝒢 w)
    (ha : ∀ ω, w ω ≠ 0 → ω ∈ inW G W a) {ψ : Test U} (hψ : ∀ ω, w ω ≠ 0 → ω ∈ inR G O W ψ) :
    ∫ ω, w ω * (cis ((h ω - g ω) a) - ev (gv (points (W ω ⊓ U)) a)) * cis (h ω ψ) ∂P = 0 := by
  have hle := S.full.le
  have w1 : Wgt P 𝒢 fun ω => w ω * cis (-(g ω a)) := hw.mul
    (Wgt.char (pairM S.full.gm a).neg.stronglyMeasurable.aestronglyMeasurable)
  have w2 := hw.mul (S.wV a)
  have h0 : ∀ ω, ω ∉ G → w ω = 0 := fun ω hω => by
    by_contra h; exact hω (ha ω h).1
  have h1 := S.char_int w1 (fun ω hω => by rw [h0 ω hω, zero_mul]) (a + ψ)
  have h2 := S.char_int w2 (fun ω hω => by rw [h0 ω hω, zero_mul]) ψ
  have e : ∀ ω, w ω * (cis ((h ω - g ω) a) - ev (gv (points (W ω ⊓ U)) a)) * cis (h ω ψ) =
      w ω * cis (-(g ω a)) * cis (h ω (a + ψ)) -
        w ω * ev (gv (points (W ω ⊓ U)) a) * cis (h ω ψ) := fun ω => by
    have : (h ω - g ω) a = -(g ω a) + h ω a := by show h ω a - g ω a = _; ring
    rw [this, cis_add, map_add, cis_add]; ring
  simp only [e]
  rw [integral_sub ((w1.mono hle).int_mul (wh S.full.hm _).int)
    ((w2.mono hle).int_mul (wh S.full.hm _).int), h1, h2, sub_eq_zero]
  refine integral_congr_ae ?_
  filter_upwards [S.incl] with ω h3
  by_cases hω : w ω = 0
  · rw [hω]; ring
  obtain ⟨hG, haW⟩ := ha ω hω
  obtain ⟨hO, hW, hs⟩ := h3 hG
  rw [inf_eq_left.2 hO, inf_eq_left.2 hW, gv_split S.bdd hO hs haW (hψ ω hω).2,
    ev_add (vnn S.bdd hW a) (vnn S.bdd hO ψ), map_add, cis_add]
  linear_combination (w ω * cis (g ω ψ) * ev (gv (points (O ω)) ψ) * ev (gv (points (W ω)) a)) *
    cis_neg_mul (g ω a)

end Setup

/-- The reading of a test inside the discarded part. -/
def rd (G : Set Ω) (h : Ω → Fld U) (O W : Ω → Window) (ω : Ω) (b : Test U) : ℝ :=
  if ω ∈ inR G O W b then h ω b else 0

/-- The old record together with all readings in the discarded part. -/
@[instance_reducible] def newRec (𝒢 : MeasurableSpace Ω) (G : Set Ω) (h : Ω → Fld U) (O W : Ω → Window) :
    MeasurableSpace Ω :=
  observed (X := P206.ObservedSpace Ω 𝒢 × (Test U → ℝ)) fun ω => (P206.observe 𝒢 ω, rd G h O W ω)

omit mΩ in
theorem le_newRec : 𝒢 ≤ newRec 𝒢 G h O W := fun s hs =>
  ⟨Prod.fst ⁻¹' s, (measurable_fst : Measurable (Prod.fst :
    P206.ObservedSpace Ω 𝒢 × (Test U → ℝ) → _)) hs, rfl⟩

omit mΩ in
theorem rd_newRec (b : Test U) : Measurable[newRec 𝒢 G h O W] fun ω => rd G h O W ω b := by
  have h1 : Measurable[newRec 𝒢 G h O W]
      fun ω => (P206.observe 𝒢 ω, rd G h O W ω) := comap_measurable _
  exact ((measurable_pi_apply b).comp measurable_snd).comp h1

namespace Setup
variable (S : Setup 𝒢 P U G h g O W)
include S

theorem rd_meas (b : Test U) : Measurable fun ω => rd G h O W ω b :=
  Measurable.ite (S.full.le _ (S.inR_meas b)) (pairM S.full.hm b) measurable_const

theorem rds_meas : Measurable fun ω => rd G h O W ω := measurable_pi_iff.2 S.rd_meas

theorem newRec_le : newRec 𝒢 G h O W ≤ mΩ :=
  ((P206.measurable_observe S.full.le).prodMk S.rds_meas).comap_le

variable [IsProbabilityMeasure P]

theorem half_many {a : Test U} (t : Test U → ℝ) (J : Finset (Test U)) :
    ∀ (w : Ω → ℂ) (ψ : Test U), Wgt P 𝒢 w → (∀ ω, w ω ≠ 0 → ω ∈ inW G W a) →
      (∀ ω, w ω ≠ 0 → ω ∈ inR G O W ψ) →
        ∫ ω, w ω * (cis ((h ω - g ω) a) - ev (gv (points (W ω ⊓ U)) a)) *
          (cis (h ω ψ) * cis (∑ i ∈ J, t i * rd G h O W ω i)) ∂P = 0 := by
  have hle := S.full.le
  induction J using Finset.induction_on with
  | empty =>
    intro w ψ hw ha hψ
    rw [← S.half_two hw ha hψ]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp [cis]
  | insert i J hi ih =>
    intro w ψ hw ha hψ
    let E := inR G O W i
    have hE : Wgt P 𝒢 (wt E) := Wgt.event (known_of (S.inR_meas i))
    have hEc : Wgt P 𝒢 (wt Eᶜ) := Wgt.event (known_of (S.inR_meas i).compl)
    have h1 := ih (fun ω => w ω * wt E ω) (ψ + t i • i) (hw.mul hE)
      (fun ω h => ha ω (left_ne_zero_of_mul h)) (by
      intro ω h
      have hE' : ω ∈ E := by
        by_contra h'
        exact right_ne_zero_of_mul h (wt_not h')
      obtain ⟨hG, h2, h3⟩ := hψ ω (left_ne_zero_of_mul h)
      have h4 : tsupport (ψ + t i • i : Test U) ⊆ tsupport ψ ∪ tsupport i :=
        (tsupport_add (f := (ψ : ℂ → ℝ)) (g := ((t i • i : Test U) : ℂ → ℝ))).trans
          (union_subset_union_right _ (tsupport_smul_subset_right (fun _ => t i) (i : ℂ → ℝ)))
      exact ⟨hG, h4.trans (union_subset h2 hE'.2.1),
        (Set.disjoint_union_left.2 ⟨h3, hE'.2.2⟩).mono_left h4⟩)
    have h2 := ih (fun ω => w ω * wt Eᶜ ω) ψ (hw.mul hEc)
      (fun ω h => ha ω (left_ne_zero_of_mul h)) (fun ω h => hψ ω (left_ne_zero_of_mul h))
    have hD : Integrable (fun ω => cis ((h ω - g ω) a) - ev (gv (points (W ω ⊓ U)) a)) P := by
      refine Integrable.sub ?_ ((S.wV a).mono hle).int
      exact (Wgt.char (G := mΩ) (((pairM S.full.hm a).sub
        (pairM (S.full.gm.mono hle le_rfl) a)).aestronglyMeasurable)).int
    have hr : Wgt P mΩ fun ω => cis (∑ i ∈ J, t i * rd G h O W ω i) :=
      Wgt.char (Finset.measurable_fun_sum _ fun i _ =>
        (S.rd_meas i).const_mul _).aestronglyMeasurable
    have int : ∀ (v : Ω → ℂ) (χ : Test U), Wgt P 𝒢 v → Integrable (fun ω => v ω *
        (cis ((h ω - g ω) a) - ev (gv (points (W ω ⊓ U)) a)) *
          (cis (h ω χ) * cis (∑ i ∈ J, t i * rd G h O W ω i))) P := fun v χ hv => by
      refine (((hv.mono hle).mul ((wh S.full.hm χ).mul hr)).int_mul hD).congr
        (ae_of_all _ fun ω => ?_)
      show v ω * (_ * _) * _ = v ω * _ * (_ * _)
      ring
    have h3 := congrArg₂ (· + ·) h1 h2
    simp only [add_zero] at h3
    rw [← integral_add (int _ _ (hw.mul hE)) (int _ _ (hw.mul hEc))] at h3
    rw [← h3]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    show _ = _ + _
    simp only [Finset.sum_insert hi]
    by_cases hω : ω ∈ E
    · have e : rd G h O W ω i = h ω i := ite_eq_left hω
      rw [wt_mem hω, wt_not (fun h : ω ∈ Eᶜ => h hω), e, cis_add, map_add, map_smul, cis_add,
        smul_eq_mul]
      ring
    · have e : rd G h O W ω i = 0 := ite_eq_right hω
      rw [wt_not hω, wt_mem (show ω ∈ Eᶜ from hω), e, cis_add]
      simp [cis]

/-- **The centred character of a test inside `W`, given the new record.** -/
theorem half (a : Test U) {D : Set Ω} (hD : MeasurableSet[newRec 𝒢 G h O W] D) :
    ∫ ω in D, wt (inW G W a) ω *
      (cis ((h ω - g ω) a) - ev (gv (points (W ω ⊓ U)) a)) ∂P = 0 := by
  have hle := S.full.le
  have wa : Wgt P 𝒢 (wt (inW G W a)) := Wgt.event (known_of (S.inW_meas a))
  refine zeroC (P := P) (P206.measurable_observe hle) S.rds_meas
    (fun (p : Finset (Test U) × (Test U → ℝ)) y => cis (∑ i ∈ p.1, p.2 i * y i))
    (fun p => continuous_cis.measurable.comp
      (Finset.measurable_fun_sum _ fun i _ => (measurable_pi_apply i).const_mul _))
    (fun p y => (norm_cis _).le) (fun p => ⟨(p.1, -p.2), fun y => ?_⟩)
    (fun μ ν _ _ hh => law_reads hh) ?_ (fun B hB p => ?_) hD
  · simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    unfold cis
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    congr 1; push_cast; ring
  · exact (wa.mono hle).int_mul (Integrable.sub (Wgt.char (G := mΩ) (((pairM S.full.hm a).sub
      (pairM (S.full.gm.mono hle le_rfl) a)).aestronglyMeasurable)).int ((S.wV a).mono hle).int)
  · have hB' : MeasurableSet[𝒢] (P206.observe 𝒢 ⁻¹' B) := hB
    rw [← S.half_many (a := a) p.2 p.1
      (fun ω => wt (P206.observe 𝒢 ⁻¹' B) ω * wt (inW G W a) ω) 0
      ((Wgt.event (known_of hB')).mul wa) (fun ω h => ?_) (fun ω h => ?_)]
    · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [map_zero, show cis 0 = 1 by simp [cis]]
      ring
    · by_contra h'
      exact right_ne_zero_of_mul h (wt_not h')
    · have h1 : ω ∈ inW G W a := by
        by_contra h'
        exact right_ne_zero_of_mul h (wt_not h')
      have h2 : tsupport ((0 : Test U) : ℂ → ℝ) = ∅ := tsupport_zero
      exact ⟨h1.1, by rw [h2]; exact empty_subset _, by rw [h2]; exact empty_disjoint _⟩

end Setup
end CriticalFK.P1134
