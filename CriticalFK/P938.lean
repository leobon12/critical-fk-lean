import CriticalFK.P938Read
import CriticalFK.P938Root
import CriticalFK.P616Plan
import CriticalFK.P615Cut
import QuantumZipper.Proofs.Thm18.G4CMeasLusin
import CriticalFK.P612CutUnique

/-! P938: **the law of the cuts of the sphere exists** when all cuts exist (`P616.Gap5`). The law is the image of (surface, counted loop, uniform `t`) under a
Borel map: the root lies at the fraction `t` of the length from a reference root, and the cut is a Borel function of the surface, the loop and the root. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P938
open S49 ST3

local instance : PolishSpace LoopCollection := collection_polish
local instance : PolishSpace Loop := loop_polish
local instance (W : Window) : StandardBorelSpace (Fld W) := LQGMetric.standardBorelSpace_distOn W

abbrev Bs := (CField × LoopCollection) × Loop

/-- Surface with a counted loop. -/
def base : Measure Bs := (twoEnded.prod whole).bind fun x => (counting around x.2).map (Prod.mk x)
def unif : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)
instance : IsProbabilityMeasure unif := ⟨by simp [unif]⟩

def ref (x : Bs) : Pt := (x, rootOf x.2)
def record (q : Bs × ℝ) : Rec deletedPlane := (q.1, posOf (ref q.1, q.2), cut (q.1, posOf (ref q.1, q.2)))
def law : Measure (Rec deletedPlane) := (base.prod unif).map record

theorem measurable_ref : Measurable ref := measurable_id.prodMk (measurable_rootOf.comp measurable_snd)
theorem measurable_point : Measurable fun q : Bs × ℝ => (q.1, posOf (ref q.1, q.2)) :=
  measurable_fst.prodMk (measurable_posOf.comp ((measurable_ref.comp measurable_fst).prodMk measurable_snd))
theorem measurable_record : Measurable record :=
  measurable_fst.prodMk (measurable_point.snd.prodMk (measurable_cut.comp measurable_point))

/-- All cuts at the loop exist. -/
def Good (x : Bs) : Prop := x.1.2.IsSimpleDisjoint ∧ S08.surroundsZero x.2 ∧ pole ∉ x.2.trace ∧
  ∀ p ∈ flat x.2.trace, ∃ O I, LoopHole deletedPlane pole x.1.1 x.1.2 x.2 p O I

theorem hole_cut {x : Bs} (h : Good x) {p : ℂ} (hp : p ∈ flat x.2.trace) :
    LoopHole deletedPlane pole x.1.1 x.1.2 x.2 p (cut (x, p)).1 (cut (x, p)).2 := by
  obtain ⟨O, I, H⟩ := h.2.2.2 p hp
  have e : cut (x, p) = (O, I) := cut_eq h.1 H
  rw [e]; exact H

theorem ref_mem {x : Bs} (h : Good x) : rootOf x.2 ∈ flat x.2.trace := rootOf_mem h.2.2.1 h.2.1

theorem point_mem {x : Bs} (h : Good x) (t : ℝ) : posOf (ref x, t) ∈ flat x.2.trace := by
  have H := hole_cut h (ref_mem h)
  obtain ⟨b, hb, -⟩ := H.inner
  have := posOf_eq h.1 H hb t
  exact this.1 ▸ this.2

theorem record_hole {x : Bs} (h : Good x) (t : ℝ) :
    LoopHole deletedPlane pole (record (x, t)).1.1.1 (record (x, t)).1.1.2 (record (x, t)).1.2 (record (x, t)).2.1 (record (x, t)).rim (record (x, t)).core :=
  hole_cut h (point_mem h t)

/-! ## Almost every counted loop is good -/

theorem occ_finite_point {Γ : LoopCollection} (i : Occurrence Γ) : ∃ z, z ∈ flat (occurrenceLoop i).trace := by
  by_contra hn
  have hT : (occurrenceLoop i).trace ⊆ {pole} := fun y hy => by
    induction y using OnePoint.rec with
    | infty => rfl
    | coe z => exact absurd ⟨z, hy⟩ hn
  have h1 : 0 < Metric.diam (occurrenceLoop i).trace := i.val.1.property
  rw [Metric.diam_subsingleton (subsingleton_singleton.anti hT)] at h1
  exact lt_irrefl _ h1

def counted : Set Bs := {x | S08.loopCounting x.1.2 {x.2} ≠ 0}

theorem measurableSet_counted : MeasurableSet counted := by
  have hS : MeasurableSet {q : Bs × Loop | q.2 = q.1.2} := measurableSet_eq_fun measurable_snd measurable_fst.snd
  have h := Kernel.measurable_kernel_prodMk_left (κ := P170.countingKernel.comap (fun x : Bs => x.1.2) measurable_fst.snd) hS
  exact (measurableSet_eq_fun h measurable_const).compl

theorem counted_occ {x : Bs} (h : x ∈ counted) : ∃ i : Occurrence x.1.2, occurrenceLoop i = x.2 := by
  by_contra hn
  refine h ?_
  have mS : MeasurableSet ({x.2} : Set Loop) := measurableSet_singleton _
  rw [S08.loopCounting, Measure.sum_apply _ mS, ENNReal.tsum_eq_zero]
  intro i
  rw [Measure.dirac_apply' _ mS, indicator_of_notMem]
  exact fun hi => hn ⟨i, hi⟩

theorem exists_good (hw : ∀ᵐ Γ ∂S49.whole, Γ.IsSimpleDisjoint) (hH : P616.Holes) :
    ∃ S : Set Bs, MeasurableSet S ∧ (∀ x ∈ S, Good x) ∧ ∀ᵐ x ∂base, x ∈ S := by
  have h1 : ∀ᵐ y ∂twoEnded.prod whole, y.2.IsSimpleDisjoint ∧ ∀ i : Occurrence y.2, S08.surroundsZero (occurrenceLoop i) →
      ∀ p ∈ flat (occurrenceLoop i).trace, ∃ O I, LoopHole deletedPlane pole y.1 y.2 (occurrenceLoop i) p O I :=
    (Measure.quasiMeasurePreserving_snd.ae hw).and hH
  obtain ⟨N, hN, mN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
  have mA : MeasurableSet {x : Bs | S08.surroundsZero x.2} := P170.measurableSet_surrounds.preimage measurable_snd
  have mS : MeasurableSet ((Prod.fst ⁻¹' Nᶜ ∩ counted) ∩ {x : Bs | S08.surroundsZero x.2}) :=
    ((measurable_fst mN.compl).inter measurableSet_counted).inter mA
  refine ⟨_, mS, ?_, ?_⟩
  · rintro ⟨y, L⟩ ⟨⟨hy, hc⟩, h0⟩
    obtain ⟨i, hi⟩ : ∃ i : Occurrence y.2, occurrenceLoop i = L := counted_occ hc
    subst hi
    have hy' := not_not.1 fun hh => hy (hN hh)
    obtain ⟨z, hz⟩ := occ_finite_point i
    obtain ⟨O, I, H⟩ := hy'.2 i h0 z hz
    exact ⟨hy'.1, h0, P792.valid_pole H, hy'.2 i h0⟩
  · rw [ae_iff]
    change (twoEnded.prod whole).bind P792.fibre ((Prod.fst ⁻¹' Nᶜ ∩ counted) ∩ {x : Bs | S08.surroundsZero x.2})ᶜ = 0
    rw [Measure.bind_apply mS.compl P792.measurable_fibre.aemeasurable]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    have hN1 : ∀ᵐ y ∂twoEnded.prod whole, y ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
    filter_upwards [hN1] with y hy
    change P792.fibre y ((Prod.fst ⁻¹' Nᶜ ∩ counted) ∩ {x : Bs | S08.surroundsZero x.2})ᶜ = 0
    rw [P792.fibre_apply y mS.compl, P613.counting_apply P613.measurableSet_around _ (measurable_prodMk_left mS.compl), ENNReal.tsum_eq_zero]
    intro i
    rw [ite_eq_right]
    rintro ⟨h0, hh⟩
    exact hh ⟨⟨hy, fun hc => P615.one_occ rfl (measurableSet_singleton _) hc⟩, h0⟩

/-! ## The law -/

/-- What holds on the image of a Borel set of full measure holds almost everywhere for the image measure (as `P615.ae_map_good`). -/
theorem ae_map_good {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] {μ : Measure X} [SFinite μ]
    {f : X → Y} (hf : Measurable f) {S : Set X} (mS : MeasurableSet S) (hS : ∀ᵐ x ∂μ, x ∈ S) {P : Y → Prop} (h : ∀ x ∈ S, P (f x)) :
    ∀ᵐ y ∂μ.map f, P y := by
  let _ := upgradeStandardBorel Y
  have hN : NullMeasurableSet (f '' S) (μ.map f) :=
    QuantumZipper.Thm18Asm.G4Core.analyticSet_nullMeasurableSet_of_sFinite (mS.analyticSet_image hf) _
  have h0 : (μ.map f) (f '' S)ᶜ = 0 := by
    rw [Measure.map_apply₀ hf.aemeasurable hN.compl]
    exact measure_mono_null (fun x hx hxS => hx (mem_image_of_mem f hxS)) (ae_iff.1 hS)
  filter_upwards [show ∀ᵐ y ∂μ.map f, y ∈ f '' S from h0] with y hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact h x hx

theorem law_int {Φ : Rec deletedPlane → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ r, Φ r ∂law = ∫⁻ x, (∫⁻ t, Φ (record (x, t)) ∂unif) ∂base := by
  rw [law, lintegral_map hΦ measurable_record]
  exact lintegral_prod (fun q : Bs × ℝ => Φ (record q)) (hΦ.comp measurable_record).aemeasurable

theorem law_ae [SFinite base] {S : Set Bs} (mS : MeasurableSet S) (hS : ∀ᵐ x ∂base, x ∈ S) {P : Rec deletedPlane → Prop}
    (h : ∀ x ∈ S, ∀ t, P (record (x, t))) : ∀ᵐ r ∂law, P r :=
  ae_map_good measurable_record (measurable_fst mS) (Measure.quasiMeasurePreserving_fst.ae hS) fun q hq => h q.1 hq q.2

/-- The point at the fraction `t`, read in any chart of the reference cut. -/
theorem chart_point {x : Bs} (h : Good x) (t : ℝ) :
    Rec.chart ((x, rootOf x.2, cut (x, rootOf x.2)) : Rec deletedPlane) (label 2 (cut (x, rootOf x.2)).2.1 t) = posOf (ref x, t) := by
  have H := hole_cut h (ref_mem h)
  exact (posOf_eq h.1 H (Classical.epsilon_spec (H.inner.imp fun _ h => h.1)) t).1.symm

theorem law_cut (hf : SFinite twoEnded) (hw : ∀ᵐ Γ ∂S49.whole, Γ.IsSimpleDisjoint) (hH : P616.Holes) : SphereCut law := by
  have : SFinite base := P612.count_base_sfinite twoEnded whole P613.measurable_counting_around
  obtain ⟨S, mS, hG, hS⟩ := exists_good hw hH
  have mr := measurable_record
  refine ⟨P613.measurable_counting_around, ?_, ⟨measurable_fst.aemeasurable, measurable_snd.fst.aemeasurable, measurable_snd.snd.fst.aemeasurable,
    measurable_snd.snd.snd.aemeasurable⟩, law_ae mS hS fun x hx t => record_hole (hG x hx) t, fun G mG => ?_⟩
  · change law.map Prod.fst = base
    rw [law, Measure.map_map measurable_fst mr]
    change (base.prod unif).map Prod.fst = base
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  · let G' : Rec deletedPlane → ℝ≥0∞ := fun r => ∫⁻ t, G (r.1, posOf (ref r.1, t)) ∂unif
    have mG' : Measurable G' := by
      have m : Measurable fun q : Rec deletedPlane × ℝ => G (q.1.1, posOf (ref q.1.1, q.2)) :=
        mG.comp (measurable_point.comp (measurable_fst.fst.prodMk measurable_snd))
      exact m.lintegral_prod_right'
    have e : ∫⁻ r : Rec deletedPlane, (∫⁻ t in Ico (0 : ℝ) 1, G (r.1, r.chart (label 2 r.core.1 t))) ∂law = ∫⁻ r, G' r ∂law := by
      refine lintegral_congr_ae (law_ae mS hS fun x hx s => ?_)
      have H0 := hole_cut (hG x hx) (ref_mem (hG x hx))
      refine (P612.root_integral_eq (Or.inr rfl) (ρ := pole) (r := record (x, s)) (r' := ((x, rootOf x.2, cut (x, rootOf x.2)) : Rec deletedPlane))
        (record_hole (hG x hx) s) H0 rfl mG).trans (lintegral_congr fun t => ?_)
      exact congrArg (fun z => G (x, z)) (chart_point (hG x hx) t)
    rw [e, law_int (Φ := fun r : Rec deletedPlane => G (r.1, r.2.1)) (mG.comp (measurable_fst.prodMk measurable_snd.fst)), law_int mG']
    refine lintegral_congr fun x => ?_
    change ∫⁻ t, G (x, posOf (ref x, t)) ∂unif = ∫⁻ _, (∫⁻ t, G (x, posOf (ref x, t)) ∂unif) ∂unif
    rw [lintegral_const, measure_univ, mul_one]

/-- **Existence of the law of the cut.** -/
theorem Gap5_of : CriticalFK.P616.Gap5 := fun hf hw hH => ⟨law, law_cut hf hw hH⟩

#print axioms Gap5_of
end CriticalFK.P938
