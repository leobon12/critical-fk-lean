import CriticalFK.P227Tame
import CriticalFK.P227Condition
import CriticalFK.P223Keys
import CriticalFK.P231Slots

/-! P227: for every caller of every copy the half-layer of its field on the disk is the half-layer of its node, read in
the chart. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P227
open S10 S11 P223

variable {d : DepthReader} {K : Set ℂ} {U : Window} {p q : Sph} {P : Measure ComparisonBase}

theorem ae_goodB (h1 : U6_1a) (hb : U6_1b) (hh : U6_1h) (hP : ComparisonLaw d K U p q P) {L : LiftFamily}
    (hLg : ∀ᵐ J ∂auxiliaryLaw, LiftGood L J) : ∀ᵐ b ∂P, GoodB L b := by
  obtain ⟨κ, hκ, e⟩ := hP.2.2.1
  have h := ae_copies_all hκ ((ae_goodJ h1 hb hh).and hLg)
  rw [show copiesLaw U κ = P.map ComparisonBase.scalar from e.symm] at h
  exact (ae_of_ae_map measurable_scalars.aemeasurable h).mono fun b hb => ⟨fun s => (hb s).1, fun s => (hb s).2⟩

/-- Presence is known up to a null set. -/
theorem present_restrict (h1 : U6_1a) (hb : U6_1b) (hh : U6_1h) (hf : U6_1f_measurability) (hP : ComparisonLaw d K U p q P)
    (s n : ℕ) : ∀ᵐ b ∂P.restrict {b | Present d b s n}, Present d b s n := by
  obtain ⟨L, hL, hLg⟩ := exists_liftFamily hb hh hf
  have hm := meas_prs (d := d) h1.1.2 hh hL (s, n)
  have e : {b | Present d b s n} =ᵐ[P] {b | Prs d L b (s, n)} := by
    filter_upwards [ae_goodB h1 hb hh hP hLg] with b hb
    exact propext (present_iff hb (s, n))
  exact ae_restrict_mem₀ (hm.nullMeasurableSet.congr e.symm)

/-- **The layer of a caller.** -/
theorem layers_ae (h1 : U6_1a) (hb : U6_1b) (hh : U6_1h) (hf : U6_1f_measurability) (hP : ComparisonLaw d K U p q P) :
    ∀ᵐ b ∂P, ∀ s n, Present d b s n → LayerIn (b.quantum s n)
      (halfLayer dWin (slotCaller d b s n).node.mean (unitScalar d b s n))
      (halfLayer (slotCaller d b s n).node.domain (slotCaller d b s n).node.mean (slotCaller d b s n).node.field) := by
  have hg := heightGap_pos
  have := hP.1
  have hs := P214.famMeas_of h1
  obtain ⟨L, hL, hLg⟩ := exists_liftFamily hb hh hf
  refine ae_all_iff.2 fun s => ae_all_iff.2 fun n => ?_
  have hpres := present_restrict h1 hb hh hf hP s n
  have hQ := hP.2.2.2.2 s n
  have hG := ae_goodB h1 hb hh hP hLg
  have hT := tame_ae h1 hb hh hP
  let i : ℕ × ℕ := (s, n)
  have mD : Measurable fun b => (rd d L b i).node.domain := meas_dom h1.1.2 hh hL i
  have mm : Measurable fun b => (rd d L b i).node.mean := meas_mean h1.1.2 hh hL i
  let H : ComparisonBase → PlaneField := fun b => L (callerIndex n).1 (b.scalar s)
  have mH : Measurable H := (hL _).comp (measurable_scalar s)
  let N : ComparisonBase → Layer := fun b => halfLayer (rd d L b i).node.domain (rd d L b i).node.mean
    (restrictField (rd d L b i).node.domain (H b))
  have mN : Measurable N := P214.meas_layer hs mD mm mH fun _ => le_top
  let A₀ : ℝ × Fld dWin → Layer := fun x => halfLayer dWin (x.1 / heightGap) x.2
  have mA : Measurable A₀ := by
    have := P214.meas_layer hs (Ω := ℝ × Fld dWin) (V := fun _ => dWin) (d := fun x => x.1 / heightGap) (h := fun x => x.2)
      measurable_const (measurable_fst.div_const _) measurable_snd (fun _ => le_rfl)
    simpa only [P214.restrictField_self'] using this
  let A : ℝ → Fld dWin → Set ComparisonBase := fun c k => {b | To (b.quantum s n) (A₀ (c, k)) (N b) ∧ From (b.quantum s n) (A₀ (c, k)) (N b)}
  have hA : MeasurableSet {p : (ℝ × Fld dWin) × ComparisonBase | p.2 ∈ A p.1.1 p.1.2} :=
    (meas_to ((measurable_quantum s n).comp measurable_snd) (mA.comp measurable_fst) (mN.comp measurable_snd)).inter
      (meas_from ((measurable_quantum s n).comp measurable_snd) (mA.comp measurable_fst) (mN.comp measurable_snd))
  let R : ComparisonBase → Prop := fun b => GoodB L b ∧ Tame (b.quantum s n) (slotCaller d b s n).node.domain ∧
    (b.quantum s n).Pulls 0 (slotCaller d b s n).node.field (unitScalar d b s n)
  have hR : ∀ᵐ b ∂P, Present d b s n → R b := by
    filter_upwards [hG, hT, ae_imp_of_ae_restrict (P231.ae_reading hQ)] with b b1 b2 b3 hp
    exact ⟨b1, b2 s n hp, (b3 hp).1⟩
  have hfield : ∀ b, GoodB L b → Present d b s n → slotCaller d b s n = rd d L b i ∧
      (slotCaller d b s n).node.field = restrictField (slotCaller d b s n).node.domain (H b) := fun b hg hp => by
    have e := slot_eq hg ((present_iff hg i).1 hp).1
    have e' : slotCaller d b s n = rd d L b i := e
    refine ⟨e', ?_⟩
    rw [e']
    exact (goodNode_model (d := d) h1.1.2 hh hL (b.roots s) (callerIndex n).1 _ (callerIndex n).2.2).2.2.2.2 (b.scalar s)
  have key := caller_ae hQ hpres hR hA fun c x => by
    by_cases hx : ∃ D, Tame x D
    · obtain ⟨D, hD⟩ := hx
      have h3 := chart_layer h1 hD (c / heightGap)
      rw [div_mul_cancel₀ _ hg.ne'] at h3
      filter_upwards [h3] with k hk b hRb hp hq hc hu
      obtain ⟨r1, r2, r3⟩ := hRb
      obtain ⟨e1, e2⟩ := hfield b r1 hp
      have hDD : (slotCaller d b s n).node.domain = D := by
        refine TopologicalSpace.Opens.ext (Set.ext fun z => ?_)
        rw [hq] at r2
        exact (r2.fits.mem_iff (z := z)).symm.trans hD.fits.mem_iff
      have hm : (slotCaller d b s n).node.mean = c / heightGap := by
        rw [← hc]; exact (mul_div_cancel_right₀ _ hg.ne').symm
      have hl : LayerIn (b.quantum s n) (A₀ (c, k)) (N b) := by
        have e3 : N b = halfLayer (slotCaller d b s n).node.domain (slotCaller d b s n).node.mean (slotCaller d b s n).node.field := by
          rw [e2, e1]
        rw [e3, hm]
        rw [hu, hq] at r3
        rw [hq]
        revert r3
        generalize (slotCaller d b s n).node.field = T
        revert T
        rw [hDD]
        exact fun T hT z hz => hk T hT z hz
      exact to_from hl
    · refine ae_of_all _ fun k b hRb hp hq hc hu => absurd ⟨(slotCaller d b s n).node.domain, ?_⟩ hx
      rw [← hq]; exact hRb.2.1
  filter_upwards [key, hG, hT] with b b1 b2 b3 hp
  obtain ⟨e1, e2⟩ := hfield b b2 hp
  have h4 := b1 hp
  have h5 := layerIn_of (b3 s n hp).fits h4.1 h4.2
  have hm : (callerMetadata d b s n).2 / heightGap = (slotCaller d b s n).node.mean := mul_div_cancel_right₀ _ hg.ne'
  have e3 : N b = halfLayer (slotCaller d b s n).node.domain (slotCaller d b s n).node.mean (slotCaller d b s n).node.field := by
    rw [e2, e1]
  have e4 : A₀ ((callerMetadata d b s n).2, unitScalar d b s n) = halfLayer dWin (slotCaller d b s n).node.mean (unitScalar d b s n) := by
    show halfLayer dWin ((callerMetadata d b s n).2 / heightGap) _ = _
    rw [hm]
  rwa [e3, e4] at h5

end CriticalFK.P227
#print axioms CriticalFK.P227.layers_ae
