import CriticalFK.P209SideId
import CriticalFK.P209Event

/-! P209: the two conditional identities written over the walls of the field. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal Classical

namespace CriticalFK.P209
open S10 P202

/-- The canonical wall and the lift. -/
def cl (p : Bool) (x : AuxiliaryField × ℕ) : Wall × PlaneField := (canon (wl p x), lf p x)

/-- The walls of `E` whose side `s` contains the support of the test. -/
def Az (p : Bool) (E : Set Wall) (s : Side) (φ : PlaneTest) : Set (AuxiliaryField × ℕ) :=
  {x | x ∈ On p ∧ canon (wl p x) ∈ E ∧ tsupport (φ : ℂ → ℝ) ⊆ points (sw s (canon (wl p x)))}

section
variable (hb : U6_1b) (hh : U6_1h) (p : Bool)
include hb hh

theorem cl_map : AEMeasurable (cl p) (ct.restrict (On p)) ∧
    (cam p).map (fun x => (canon x.2, liftAtWall x.1.1 x.2)) = (ct.restrict (On p)).map (cl p) := by
  have := P206.wall_standardBorel
  have : StandardBorelSpace PlaneField := standardBorelSpace_distOn _
  exact transfer hb hh p (f := fun J W => (canon W, liftAtWall J W))
    (fun J W V h => by rw [canon_eq h, P208.sameWall_liftAtWall h])
    ((measurable_canon.comp measurable_snd).aemeasurable.prodMk (P205.wall_lift_aem hb p))

/-- Transfer of integrals. -/
theorem cl_integral {G : Wall × PlaneField → ℂ} (hG : Measurable G) :
    ∫ x in On p, G (cl p x) ∂ct = ∫ x, G (canon x.2, liftAtWall x.1.1 x.2) ∂cam p := by
  obtain ⟨h1, h2⟩ := cl_map hb hh p
  have hj : AEMeasurable (fun x : PalmSample => (canon x.2, liftAtWall x.1.1 x.2)) (cam p) :=
    (measurable_canon.comp measurable_snd).aemeasurable.prodMk (P205.wall_lift_aem hb p)
  rw [← integral_map h1 hG.aestronglyMeasurable, ← h2, integral_map hj hG.aestronglyMeasurable]

omit hb in
theorem measurableSet_az {E : Set Wall} (hE : MeasurableSet E) (s : Side) (φ : PlaneTest) : MeasurableSet (Az p E s φ) := by
  have h := measurable_canon.comp (measurable_wl hh p)
  exact (measurableSet_on hh p).inter ((h hE).inter (h (measurableSet_sub_sw s φ.hasCompactSupport.isCompact)))

theorem on_mass {E : Set Wall} (hE : MeasurableSet E) :
    ct {x | x ∈ On p ∧ canon (wl p x) ∈ E} = cam p (Prod.snd ⁻¹' (canon ⁻¹' E)) := by
  obtain ⟨h1, h2⟩ := cl_map hb hh p
  have hS : MeasurableSet {y : Wall × PlaneField | y.1 ∈ E} := measurable_fst hE
  have h3 := congrArg (fun μ => μ {y : Wall × PlaneField | y.1 ∈ E}) h2
  have hj : AEMeasurable (fun x : PalmSample => (canon x.2, liftAtWall x.1.1 x.2)) (cam p) :=
    (measurable_canon.comp measurable_snd).aemeasurable.prodMk (P205.wall_lift_aem hb p)
  simp only [Measure.map_apply_of_aemeasurable h1 hS, Measure.map_apply_of_aemeasurable hj hS] at h3
  refine Eq.trans ?_ h3.symm
  have h4 : MeasurableSet {x | canon (wl p x) ∈ E} := (measurable_canon.comp (measurable_wl hh p)) hE
  show _ = (ct.restrict (On p)) {x | canon (wl p x) ∈ E}
  rw [Measure.restrict_apply h4]
  congr 1
  ext x; exact and_comm

theorem az_mass {E : Set Wall} (hE : MeasurableSet E) (hfin : cam p (Prod.snd ⁻¹' (canon ⁻¹' E)) < ∞) (s : Side)
    (φ : PlaneTest) : ct (Az p E s φ) < ∞ := by
  rw [← on_mass hb hh p hE] at hfin
  exact (measure_mono (show Az p E s φ ⊆ {x | x ∈ On p ∧ canon (wl p x) ∈ E} from fun x hx => ⟨hx.1, hx.2.1⟩)).trans_lt hfin

/-- Integrals over `Az` as integrals over the coupling. -/
theorem az_integral {E : Set Wall} (hE : MeasurableSet E) (s : Side) (φ : PlaneTest) {G : Wall × PlaneField → ℂ}
    (hG : Measurable G) (hGc : ∀ W : Wall, W.Valid → ∀ k, G (canon W, k) = G (W, k)) :
    ∫ x in Az p E s φ, G (cl p x) ∂ct =
      ∫ x in Prod.snd ⁻¹' (canon ⁻¹' E ∩ {W | tsupport (φ : ℂ → ℝ) ⊆ points (sw s W)}), G (x.2, liftAtWall x.1.1 x.2) ∂cam p := by
  let E1 : Set Wall := E ∩ {W | tsupport (φ : ℂ → ℝ) ⊆ points (sw s W)}
  have hE1 : MeasurableSet E1 := hE.inter (measurableSet_sub_sw s φ.hasCompactSupport.isCompact)
  have hE2 : MeasurableSet (canon ⁻¹' E ∩ {W | tsupport (φ : ℂ → ℝ) ⊆ points (sw s W)}) :=
    (measurable_canon hE).inter (measurableSet_sub_sw s φ.hasCompactSupport.isCompact)
  let S : Set (Wall × PlaneField) := {y | y.1 ∈ E1}
  have hS : MeasurableSet S := measurable_fst hE1
  have h1 := cl_integral hb hh p (hG.indicator hS)
  have h2 : ∫ x in Az p E s φ, G (cl p x) ∂ct = ∫ x in On p, S.indicator G (cl p x) ∂ct := by
    have e : Az p E s φ = On p ∩ {x | canon (wl p x) ∈ E1} := rfl
    have hT : MeasurableSet {x | canon (wl p x) ∈ E1} := (measurable_canon.comp (measurable_wl hh p)) hE1
    rw [e, inter_comm, ← Measure.restrict_restrict hT, ← integral_indicator hT]
    rfl
  rw [h2, h1, ← integral_indicator (measurable_snd hE2)]
  refine integral_congr_ae ?_
  filter_upwards [ae_valid hb p] with x hx
  have h3 : (canon x.2, liftAtWall x.1.1 x.2) ∈ S ↔
      x ∈ Prod.snd ⁻¹' (canon ⁻¹' E ∩ {W | tsupport (φ : ℂ → ℝ) ⊆ points (sw s W)}) := by
    show (canon x.2 ∈ E ∧ tsupport (φ : ℂ → ℝ) ⊆ points (sw s (canon x.2))) ↔ (canon x.2 ∈ E ∧ _ ⊆ points (sw s x.2))
    rw [sw_canon hx.1, sw_eq hx.1]
  by_cases h : x ∈ Prod.snd ⁻¹' (canon ⁻¹' E ∩ {W | tsupport (φ : ℂ → ℝ) ⊆ points (sw s W)})
  · rw [indicator_of_mem h, indicator_of_mem (h3.2 h), hGc _ hx.1]
  · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (h3.1 h')]

omit hh hb in
theorem lay_canon' {W : Wall} (hW : W.Valid) (s : Side) (k : PlaneField) : lay s (canon W, k) = lay s (W, k) := by
  rw [lay_eq (canon_valid hW), lay_eq hW]
  show fl (sideWindow (canon W) s) ((canon W).datum s) k = fl _ _ _
  unfold sideWindow
  rw [P208.sameWall_side (canon_same hW), P208.sameWall_datum (canon_same hW)]

/-- **Given the wall and its layer.** -/
theorem ct_layer (ha : U6_1a) {E : Set Wall} (hE : MeasurableSet E)
    (hfin : cam p (Prod.snd ⁻¹' (canon ⁻¹' E)) < ∞) (t : Side) (φ : PlaneTest)
    {Ψ : Wall × Layer → ℂ} (hΨ : Measurable Ψ) (hΨ1 : ∀ q, ‖Ψ q‖ ≤ 1) :
    ∫ x in Az p E t φ, cis (lf p x φ) * Ψ ((cl p x).1, lay t (cl p x)) ∂ct =
      ∫ x in Az p E t φ, LP t φ ((cl p x).1, lay t (cl p x)) * Ψ ((cl p x).1, lay t (cl p x)) ∂ct := by
  let E2 : Set Wall := canon ⁻¹' E ∩ {W | tsupport (φ : ℂ → ℝ) ⊆ points (sw t W)}
  have hE2 : MeasurableSet E2 := (measurable_canon hE).inter (measurableSet_sub_sw t φ.hasCompactSupport.isCompact)
  have hfin2 : cam p (Prod.snd ⁻¹' E2) < ∞ := (measure_mono (preimage_mono inter_subset_left)).trans_lt hfin
  -- the test function made blind to the root
  let Ψ' : Wall × Layer → ℂ := fun q => Ψ (canon q.1, q.2)
  have hΨ' : Measurable Ψ' := hΨ.comp ((measurable_canon.comp measurable_fst).prodMk measurable_snd)
  have hid := layer_id ha hb p hE2 hfin2 t (φ := φ) (fun W hW => hW.2) hΨ' fun q => hΨ1 _
  have hl := measurable_lay ha t
  have hcm : Measurable fun T : PlaneField => cis (T φ) :=
    Lib.N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply φ)
  have mc : Measurable fun y : Wall × PlaneField => canon y.1 := measurable_canon.comp measurable_fst
  have mq : Measurable fun y : Wall × PlaneField => (canon y.1, lay t (canon y.1, y.2)) :=
    mc.prodMk (hl.comp (mc.prodMk measurable_snd))
  let G : Wall × PlaneField → ℂ := fun y => cis (y.2 φ) * Ψ (canon y.1, lay t (canon y.1, y.2))
  let G' : Wall × PlaneField → ℂ := fun y => LP t φ (canon y.1, lay t (canon y.1, y.2)) * Ψ (canon y.1, lay t (canon y.1, y.2))
  have hG : Measurable G := (hcm.comp measurable_snd).mul (hΨ.comp mq)
  have hG' : Measurable G' := ((measurable_LP t φ).comp mq).mul (hΨ.comp mq)
  have hcc : ∀ W : Wall, W.Valid → canon (canon W) = canon W := fun W hW => (canon_eq (canon_same hW)).symm
  have k1 := az_integral hb hh p hE t φ hG fun W hW k => by simp only [G, hcc W hW]
  have k2 := az_integral hb hh p hE t φ hG' fun W hW k => by simp only [G', hcc W hW]
  have hv : ∀ᵐ x ∂ct.restrict (Az p E t φ), (wl p x).Valid := by
    refine (ae_restrict_iff' (measurableSet_az hh p hE t φ)).2 (ae_ct.2 ?_)
    filter_upwards [(hh p).1.2.2] with J hJ n hn
    exact (hJ.1 _ ⟨n, on_occurs hn.1⟩).1
  have hv' : ∀ᵐ x ∂(cam p).restrict (Prod.snd ⁻¹' E2), x.2.Valid :=
    ae_restrict_of_ae ((ae_valid hb p).mono fun _ h => h.1)
  have e1 : ∫ x in Az p E t φ, cis (lf p x φ) * Ψ ((cl p x).1, lay t (cl p x)) ∂ct = ∫ x in Az p E t φ, G (cl p x) ∂ct := by
    refine integral_congr_ae (hv.mono fun x hx => ?_)
    simp only [G, cl, hcc _ hx]
  have e2 : ∫ x in Az p E t φ, LP t φ ((cl p x).1, lay t (cl p x)) * Ψ ((cl p x).1, lay t (cl p x)) ∂ct =
      ∫ x in Az p E t φ, G' (cl p x) ∂ct := by
    refine integral_congr_ae (hv.mono fun x hx => ?_)
    simp only [G', cl, hcc _ hx]
  rw [e1, e2, k1, k2]
  refine Eq.trans (integral_congr_ae (hv'.mono fun x hx => ?_)) (hid.trans (integral_congr_ae (hv'.mono fun x hx => ?_)))
  · simp only [G, Ψ', lay_canon' hx]
  · simp only [G', Ψ', lay_canon' hx]
    congr 1
    unfold LP
    simp only [sw_canon hx, sw_eq hx]

/-- **Given the wall.** -/
theorem ct_base {E : Set Wall} (hE : MeasurableSet E)
    (hfin : cam p (Prod.snd ⁻¹' (canon ⁻¹' E)) < ∞) (s : Side) (φ : PlaneTest)
    {Ψ : Wall → ℂ} (hΨ : Measurable Ψ) (hΨ1 : ∀ q, ‖Ψ q‖ ≤ 1) :
    ∫ x in Az p E s φ, cis (lf p x φ) * Ψ (cl p x).1 ∂ct =
      ∫ x in Az p E s φ, LB s φ (cl p x).1 * Ψ (cl p x).1 ∂ct := by
  let E2 : Set Wall := canon ⁻¹' E ∩ {W | tsupport (φ : ℂ → ℝ) ⊆ points (sw s W)}
  have hE2 : MeasurableSet E2 := (measurable_canon hE).inter (measurableSet_sub_sw s φ.hasCompactSupport.isCompact)
  have hfin2 : cam p (Prod.snd ⁻¹' E2) < ∞ := (measure_mono (preimage_mono inter_subset_left)).trans_lt hfin
  let Ψ' : Wall → ℂ := fun q => Ψ (canon q)
  have hid := base_id hb p hE2 hfin2 s (φ := φ) (fun W hW => hW.2) (hΨ.comp measurable_canon) fun q => hΨ1 _
  have hcm : Measurable fun T : PlaneField => cis (T φ) :=
    Lib.N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply φ)
  have mc : Measurable fun y : Wall × PlaneField => canon y.1 := measurable_canon.comp measurable_fst
  let G : Wall × PlaneField → ℂ := fun y => cis (y.2 φ) * Ψ (canon y.1)
  let G' : Wall × PlaneField → ℂ := fun y => LB s φ (canon y.1) * Ψ (canon y.1)
  have hG : Measurable G := (hcm.comp measurable_snd).mul (hΨ.comp mc)
  have hG' : Measurable G' := ((measurable_LB s φ).comp mc).mul (hΨ.comp mc)
  have hcc : ∀ W : Wall, W.Valid → canon (canon W) = canon W := fun W hW => (canon_eq (canon_same hW)).symm
  have k1 := az_integral hb hh p hE s φ hG fun W hW k => by simp only [G, hcc W hW]
  have k2 := az_integral hb hh p hE s φ hG' fun W hW k => by simp only [G', hcc W hW]
  have hv : ∀ᵐ x ∂ct.restrict (Az p E s φ), (wl p x).Valid := by
    refine (ae_restrict_iff' (measurableSet_az hh p hE s φ)).2 (ae_ct.2 ?_)
    filter_upwards [(hh p).1.2.2] with J hJ n hn
    exact (hJ.1 _ ⟨n, on_occurs hn.1⟩).1
  have hv' : ∀ᵐ x ∂(cam p).restrict (Prod.snd ⁻¹' E2), x.2.Valid :=
    ae_restrict_of_ae ((ae_valid hb p).mono fun _ h => h.1)
  have e1 : ∫ x in Az p E s φ, cis (lf p x φ) * Ψ (cl p x).1 ∂ct = ∫ x in Az p E s φ, G (cl p x) ∂ct := by
    refine integral_congr_ae (hv.mono fun x hx => ?_)
    simp only [G, cl, hcc _ hx]
  have e2 : ∫ x in Az p E s φ, LB s φ (cl p x).1 * Ψ (cl p x).1 ∂ct = ∫ x in Az p E s φ, G' (cl p x) ∂ct := by
    refine integral_congr_ae (hv.mono fun x hx => ?_)
    simp only [G', cl, hcc _ hx]
  rw [e1, e2, k1, k2]
  refine hid.trans (integral_congr_ae (hv'.mono fun x hx => ?_))
  simp only [G', Function.comp_apply]
  congr 1
  unfold LB
  simp only [sw_canon hx, sw_eq hx, P208.sameWall_datum (P208.sameWall_symm (canon_same hx))]
end

end CriticalFK.P209
