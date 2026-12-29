import CriticalFK.P616Weights
import CriticalFK.P625
import CriticalFK.P601
import CriticalFK.P793Cut
import CriticalFK.P613Disk
import CriticalFK.P612CutUnique
import CriticalFK.P615Len
import MoT.S04C3A
import MoT.S34J1B

/-! P937, part 1: what holds for almost every marked disk with its loops: cuts at all loops around 0 with `Charted` insides, and arbitrarily
small loops around 0. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P937
open S49
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior)

local instance : PolishSpace LoopCollection := ST3.collection_polish
local instance : StandardBorelSpace LoopCollection := inferInstance
local instance : PolishSpace Loop := ST3.loop_polish
local instance : StandardBorelSpace Loop := inferInstance
local instance (W : Window) : StandardBorelSpace (Fld W) := LQGMetric.standardBorelSpace_distOn W

/-- An almost sure property of the points gives an almost sure property of the images; nothing is measurable but the map. -/
theorem ae_base {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] {μ : Measure X} {u : X → Y}
    (hu : Measurable u) [SFinite (μ.map u)] {P : X → Prop} (h : ∀ᵐ x ∂μ, P x) : ∀ᵐ y ∂μ.map u, ∃ x, u x = y ∧ P x := by
  let _ := upgradeStandardBorel Y
  obtain ⟨N, hs, hm, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hA : NullMeasurableSet (u '' Nᶜ) (μ.map u) :=
    QuantumZipper.Thm18Asm.G4Core.analyticSet_nullMeasurableSet_of_sFinite (hm.compl.analyticSet_image hu) _
  have h1 : μ.map u (u '' Nᶜ)ᶜ = 0 := by
    rw [Measure.map_apply₀ hu.aemeasurable hA.compl]
    refine measure_mono_null (fun x hx => ?_) h0
    by_contra hn
    exact hx ⟨x, hn, rfl⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with y hy
  obtain ⟨x, hx, e⟩ := not_not.1 hy
  exact ⟨x, e, by_contra fun hn => hx (hs hn)⟩

/-! ## Charted insides -/

theorem charted_shift {h : PField} (H : Charted h) (c : ℝ) : Charted (shift h c) := by
  intro r χ h0 h1 hd hc hi hm he
  have hcf : Conf χ (ringWin r) pWin := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [P615.points_ringWin]
    · exact hd
    · exact hi.mono subset_union_left
    · rw [P615.points_ringWin]
      exact fun z hz => hm (mem_image_of_mem χ hz)
  rw [P65.chg_shift 2 hcf, P615.circleLen_shift h1, P615.circleLen_shift one_pos,
    Measure.map_smul _ (P625.aem_supported P88.meas_circle (P625.length_supported _) (hc.mono subset_union_right)), H r χ h0 h1 hd hc hi hm he]

/-- One Borel set of charted fields has full measure for all perimeters. -/
theorem charted_set : ∃ A : Set PField, MeasurableSet A ∧ (∀ h ∈ A, Charted h) ∧ ∀ l : ℝ, 0 < l → ∀ᵐ h ∂discLaw 2 l, h ∈ A := by
  have hs : SFinite (discLaw 2 1) := (P601.E1_marks_of 1 one_pos).1
  have hT : Measurable fun p : PField × ℝ => shift p.1 p.2 := MoT.S04C3.meas_shift measurable_fst measurable_snd
  have hss : ∀ (h : PField) (a b : ℝ), shift (shift h a) b = shift h (a + b) := MoT.S04C3.shift_shift
  obtain ⟨A, mA, hA, h1, hinv⟩ := MoT.S34J1.exists_inv (μ := discLaw 2 1) (ν := (volume : Measure ℝ)) hT (p := Charted) (P625.E1_charted_of 1 one_pos)
    fun h c => ⟨fun H => by
      have := charted_shift H (-c)
      rwa [P615.shift_back] at this, fun H => charted_shift H c⟩
  refine ⟨A, mA, hA, fun l hl => ?_⟩
  have h5 := (P601.E1_marks_of 1 one_pos).2.2.2.2.1 l hl
  rw [mul_one] at h5
  rw [h5]
  refine Measure.ae_smul_measure ?_ _
  have hm : Measurable fun h : PField => shift h (Real.log l) := hT.comp (measurable_id.prodMk measurable_const)
  refine (ae_map_iff (p := fun h => h ∈ A) hm.aemeasurable mA).2 ?_
  filter_upwards [h1] with h hh
  exact hinv (fun h => shift h (Real.log l)) (fun g => Real.log l + g) (measurePreserving_add_left volume (Real.log l)).quasiMeasurePreserving
    (fun h g => hss h _ g) h hh

theorem inside_charted {l : ℝ} {N : Set (LoopCollection × Loop)} {J : Measure (Rec pWin)} (hJ : DiskCut l N J) (hF : InsideFree J) :
    ∀ᵐ r ∂J, Charted r.core.1 := by
  obtain ⟨A, mA, hA, hfull⟩ := charted_set
  let B : Set Core := {I | I.1 ∈ Aᶜ}
  have mB : MeasurableSet B := measurable_fst mA.compl
  let G : Core → ℝ≥0∞ := B.indicator fun _ => 1
  have mG : Measurable G := measurable_const.indicator mB
  have h := hF (fun _ => 1) G measurable_const mG
  simp only [one_mul] at h
  have h0 : ∫⁻ r, refresh G r.core ∂J = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hJ.valid] with r hr
    have hp : 0 < (perim 2 r.core.1).toReal := ENNReal.toReal_pos hr.finite.1.1.ne' hr.finite.1.2.1.ne
    have e : ∫⁻ I, G I ∂coreLaw (perim 2 r.core.1).toReal = 0 := by
      rw [lintegral_indicator_const mB, one_mul]
      have := (Measure.quasiMeasurePreserving_fst (μ := discLaw 2 (perim 2 r.core.1).toReal) (ν := nest)).ae (hfull _ hp)
      rw [ae_iff] at this
      exact this
    rw [refresh, e, mul_zero]
  rw [h0] at h
  filter_upwards [(lintegral_eq_zero_iff' (mG.comp_aemeasurable hJ.meas.2.2.2)).1 h] with r hr
  by_contra hn
  have hb : r.core ∈ B := fun ha => hn (hA _ ha)
  have hr' : G r.core = 0 := hr
  rw [show G r.core = 1 from indicator_of_mem hb _] at hr'
  exact one_ne_zero hr'

/-! ## From the counted loops to all loops -/

theorem of_counting {Γ : LoopCollection} {Q : Loop → Prop} (h : ∀ᵐ L ∂counting around Γ, Q L) :
    ∀ i : Occurrence Γ, S08.surroundsZero (occurrenceLoop i) → Q (occurrenceLoop i) := by
  intro i hi
  obtain ⟨N, hs, hm, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  by_contra hn
  rw [P613.counting_apply P613.measurableSet_around _ hm, ENNReal.tsum_eq_zero] at h0
  have h1 := h0 i
  rw [ite_eq_left ⟨hi, hs hn⟩] at h1
  exact one_ne_zero h1

theorem disk_holes (hd : E2_deep) {l : ℝ} (hl : 0 < l) : ∀ᵐ x ∂coreLaw l, ∀ i : Occurrence x.2, S08.surroundsZero (occurrenceLoop i) →
    ∃ q O I, LoopHole pWin (pt 1) x.1 x.2 (occurrenceLoop i) q O I ∧ Charted I.1 := by
  obtain ⟨J, hJ, hF⟩ := hd l hl
  have hs : SFinite (discLaw 2 l) := (P601.E1_marks_of l hl).1
  have hb : SFinite (J.map Prod.fst) := by
    rw [hJ.base]
    exact P612.count_base_sfinite _ _ hJ.count
  have h1 := ae_base (μ := J) measurable_fst (hJ.valid.and (inside_charted hJ hF))
  rw [hJ.base] at h1
  have h2 := Measure.ae_ae_of_ae_bind (P793.measurable_base (W := pWin) hJ.count).aemeasurable h1
  filter_upwards [h2] with x hx
  refine of_counting (Q := fun L => ∃ q O I, LoopHole pWin (pt 1) x.1 x.2 L q O I ∧ Charted I.1) ?_
  filter_upwards [ae_of_ae_map measurable_prodMk_left.aemeasurable hx] with L hL
  obtain ⟨⟨s, q, O, I⟩, e, h3, h4⟩ := hL
  change s = (x, L) at e
  subst e
  exact ⟨q, O, I, h3, h4⟩

/-! ## Small loops -/

/-- There are arbitrarily small loops around 0. -/
def Tiny (Γ : LoopCollection) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ i : Occurrence Γ, S08.surroundsZero (occurrenceLoop i) ∧ (occurrenceLoop i).trace ⊆ S43.disk ε

theorem tiny_of {Γ : LoopCollection} (hs : Γ.IsSimpleDisjoint) {K : Set ℂ} (hK : IsCompact K) (hb : ∀ i : Occurrence Γ, (occurrenceLoop i).trace ⊆ pt '' K)
    (hc : ∀ n, ∃! L, counting (aroundAt n) Γ = Measure.dirac L) : Tiny Γ := by
  intro ε hε
  have h1 : ∀ n : ℕ, ∃ i : Occurrence Γ, (Γ, occurrenceLoop i) ∈ aroundAt n := by
    intro n
    by_contra hn
    push Not at hn
    obtain ⟨L, hL, -⟩ := hc n
    have h2 : counting (aroundAt n) Γ univ = 0 := by
      rw [P613.counting_apply (P613.measurableSet_aroundAt n) _ MeasurableSet.univ, ENNReal.tsum_eq_zero]
      exact fun i => ite_eq_right fun h => hn i h.1
    rw [hL, measure_univ] at h2
    exact one_ne_zero h2
  choose f hf using h1
  have hfi : Function.Injective f := fun n m e => by
    have a := (hf n).2
    have b := (hf m).2
    rw [e] at a
    exact ENat.natCast_inj.1 (a.symm.trans b)
  obtain ⟨δ, hδ, hm⟩ := P613.small_trace_diameter hK hε
  have hfin := ST3.finite_large_occurrences Γ δ hδ
  obtain ⟨n, hn⟩ : ∃ n, f n ∉ {i : Occurrence Γ | δ < (occurrenceLoop i).diameter} := by
    by_contra hall
    push Not at hall
    exact infinite_range_of_injective hfi (hfin.subset (range_subset_iff.2 hall))
  have h0 : S08.surroundsZero (occurrenceLoop (f n)) := (hf n).1
  refine ⟨f n, h0, ?_⟩
  have hp : pole ∉ (occurrenceLoop (f n)).trace := fun h => OnePoint.infty_notMem_image_coe (hb _ h)
  have hd := hm _ (hb (f n)) (not_lt.1 hn)
  have hJ := P39.planeTrace_jordan (hs.1 (f n)) hp
  have hz : (0 : ℂ) ∈ InteractingSLE.WangWu.jordanIn (P39.planeTrace (occurrenceLoop (f n))) := by
    rw [← P615.flat_interior (hs.1 _) hp]; exact h0
  intro x hx
  obtain ⟨z, -, rfl⟩ := hb _ hx
  refine ⟨z, ?_, rfl⟩
  have hzf : z ∈ frontier (InteractingSLE.WangWu.jordanIn (P39.planeTrace (occurrenceLoop (f n)))) := by
    rw [InteractingSLE.WangWu.frontier_jordanIn hJ]; exact hx
  have h3 := P38.dist_le_diam_frontier (InteractingSLE.WangWu.isBounded_jordanIn hJ) (frontier_subset_closure hzf) (subset_closure hz)
  rw [InteractingSLE.WangWu.frontier_jordanIn hJ] at h3
  exact Metric.mem_ball.2 (h3.trans_lt hd)

theorem nest_tiny (hc : E2_count) (hn : S43.NestedDisk) : ∀ᵐ Γ ∂nest, Tiny Γ := by
  have h1 : ∀ᵐ Γ ∂nest, Γ.IsSimpleDisjoint ∧ ∃ K : Set ℂ, IsCompact K ∧ ∀ i : Occurrence Γ, (occurrenceLoop i).trace ⊆ pt '' K :=
    P613.nest_ae hn fun W hW _ h Γ hr hs => ⟨hs, _, hW.2.isCompact_closure, P613.readout_trace_bound hr hW.2⟩
  filter_upwards [h1, hc.2.2.2] with Γ h2 h3
  obtain ⟨hs, K, hK, hb⟩ := h2
  exact tiny_of hs hK hb h3

/-- What is used of a disk. -/
structure GoodDisk (x : Core) : Prop where
  simple : x.2.IsSimpleDisjoint
  holes : ∀ i : Occurrence x.2, S08.surroundsZero (occurrenceLoop i) →
    ∃ q O I, LoopHole pWin (pt 1) x.1 x.2 (occurrenceLoop i) q O I ∧ Charted I.1
  tiny : Tiny x.2

theorem disk_ae (hd : E2_deep) (hc : E2_count) (hn : S43.NestedDisk) {l : ℝ} (hl : 0 < l) : ∀ᵐ x ∂coreLaw l, GoodDisk x := by
  have hs : SFinite (discLaw 2 l) := (P601.E1_marks_of l hl).1
  have h := (Measure.quasiMeasurePreserving_snd (μ := discLaw 2 l) (ν := nest)).ae (hc.2.2.1.and (nest_tiny hc hn))
  filter_upwards [disk_holes hd hl, h] with x h1 h2
  exact ⟨h2.1.1, h1, h2.2⟩

#print axioms disk_ae
end CriticalFK.P937
