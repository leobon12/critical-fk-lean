import CriticalFK.S07StatementsMain
import CriticalFK.P91Split
import CriticalFK.P104Test
import CriticalFK.P104Meas
import CriticalFK.P88Act
import CriticalFK.P142Enumeration

/-! U6.birthAttachments, geometry: the boundary measure of every child of the critical
cut is diffuse with full support. This is a test of the marked jump law (P5.3): the
property is measurable and invariant under automorphisms of the disk. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P228
open S04

/-- Diffuse with full support on the circle, whatever the mass. -/
def CircleGood (ν : Measure ℂ) : Prop :=
  ν boundaryCircleᶜ = 0 ∧ (∀ z, ν {z} = 0) ∧
    ∀ O : Set ℂ, IsOpen O → (O ∩ boundaryCircle).Nonempty → 0 < ν O

lemma CircleGood.length {ν : Measure ℂ} [IsFiniteMeasure ν] (h : CircleGood ν) :
    CircleLength ν (ν univ).toReal :=
  ⟨h.1, (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm, h.2.1, h.2.2⟩

lemma circleGood_of_length {ν : Measure ℂ} {s : ℝ} (h : CircleLength ν s) : CircleGood ν :=
  ⟨h.1, h.2.2.1, h.2.2.2⟩

theorem measurableSet_circleGood : MeasurableSet {ν : FiniteMeasure ℂ | CircleGood ν} := by
  have hb := TopologicalSpace.isBasis_countableBasis ℂ
  have hm : ∀ B : Set ℂ, MeasurableSet B → Measurable fun ν : FiniteMeasure ℂ => (ν : Measure ℂ) B :=
    fun B hB => (Measure.measurable_coe hB).comp measurable_subtype_coe
  have e : {ν : FiniteMeasure ℂ | CircleGood ν} =
      {ν : FiniteMeasure ℂ | (ν : Measure ℂ) boundaryCircleᶜ = 0} ∩
      ({ν : FiniteMeasure ℂ | ∫⁻ z, (ν : Measure ℂ) {z} ∂P91.lenKer ν = 0} ∩
        ⋂ b ∈ {b ∈ TopologicalSpace.countableBasis ℂ | (b ∩ boundaryCircle).Nonempty},
          {ν : FiniteMeasure ℂ | 0 < (ν : Measure ℂ) b}) := by
    ext ν
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, CircleGood, P91.noAtom_iff]
    refine and_congr_right fun _ => and_congr_right fun _ =>
      ⟨fun h b hbb => h b (hb.isOpen hbb.1) hbb.2, fun h O hO ⟨z, hz, hzc⟩ => ?_⟩
    obtain ⟨b, hbb, hzb, hbO⟩ := hb.exists_subset_of_mem_open hz hO
    exact (h b ⟨hbb, z, hzb, hzc⟩).trans_le (measure_mono hbO)
  rw [e]
  refine (measurableSet_eq_fun (hm _ P91.measurableSet_circle.compl) measurable_const).inter
    ((measurableSet_eq_fun (Measurable.lintegral_kernel_prod_right' P91.measurable_atom)
      measurable_const).inter
      (MeasurableSet.biInter ((TopologicalSpace.countable_countableBasis ℂ).mono fun b hb => hb.1)
        fun b hb' => measurableSet_lt measurable_const (hm _ (hb.isOpen hb'.1).measurableSet)))

lemma measurable_aut (g : DiskAut) : Measurable (autMap g) := by
  unfold autMap; fun_prop

lemma continuousOn_aut (g : DiskAut) : ContinuousOn (autMap g) (Metric.closedBall 0 1) := by
  unfold autMap
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => ?_
  exact P88.one_sub_ne g.2.1 (mem_closedBall_zero_iff.1 hz)

/-- One direction of the invariance. -/
theorem CircleGood.map_aut {ν : Measure ℂ} (h : CircleGood ν) (g : DiskAut) :
    CircleGood (ν.map (autMap g)) := by
  have hm := measurable_aut g
  refine ⟨?_, fun z => ?_, fun O hO ⟨w, hw, hwc⟩ => ?_⟩
  · rw [Measure.map_apply hm P91.measurableSet_circle.compl]
    exact measure_mono_null (fun z hz hzc => hz (P88.autMap_circle g hzc)) h.1
  · rw [Measure.map_apply hm (measurableSet_singleton z)]
    refine measure_mono_null (t := {autMap (P88.autI g) z} ∪ boundaryCircleᶜ) (fun y hy => ?_)
      (measure_union_null (h.2.1 _) h.1)
    by_cases hyc : y ∈ boundaryCircle
    · left
      have : autMap g y = z := hy
      rw [mem_singleton_iff, ← this, P88.autI_autMap g (le_of_eq hyc)]
    · exact .inr hyc
  · have hwn : ‖w‖ = 1 := hwc
    set w' := autMap (P88.autI g) w
    have hw' : ‖w'‖ = 1 := P88.autMap_circle _ hwn
    have hback : autMap g w' = w := P88.autMap_autI g hwn.le
    rw [Measure.map_apply hm hO.measurableSet]
    obtain ⟨O', hO', he⟩ := (continuousOn_iff'.1 (continuousOn_aut g)) O hO
    have hin : w' ∈ O' := by
      have : w' ∈ autMap g ⁻¹' O ∩ Metric.closedBall 0 1 :=
        ⟨by rw [mem_preimage, hback]; exact hw, mem_closedBall_zero_iff.2 hw'.le⟩
      rw [he] at this; exact this.1
    refine (h.2.2 O' hO' ⟨w', hin, hw'⟩).trans_le ?_
    refine measure_mono_ae ?_
    have hae : ∀ᵐ z ∂ν, z ∈ boundaryCircle := h.1
    filter_upwards [hae] with z hz hzO
    have : z ∈ O' ∩ Metric.closedBall 0 1 := ⟨hzO, mem_closedBall_zero_iff.2 (le_of_eq hz)⟩
    rw [← he] at this; exact this.1

/-- The indicator of the bad boundary measures. -/
def badTest (d : S05.D) : ℝ≥0∞ := if CircleGood d.1.2.2 then 0 else 1

lemma measurable_badTest : Measurable badTest :=
  Measurable.ite ((measurable_fst.snd.snd : Measurable fun d : S05.D => d.1.2.2)
    measurableSet_circleGood) measurable_const measurable_const

lemma badTest_le (d : S05.D) : badTest d ≤ 1 := by unfold badTest; split_ifs <;> simp

theorem badTest_invariant : S05.RootInvariant 2 badTest := by
  intro d d' f _ hd' hf hc _ _ hb
  obtain ⟨g, hg⟩ := P104.exists_aut hf hc
  have hae : ∀ᵐ z ∂(d'.1.2.2 : Measure ℂ), z ∈ boundaryCircle := hd'.2
  have hae' : f =ᵐ[(d'.1.2.2 : Measure ℂ)] autMap g :=
    hae.mono fun z hz => hg (mem_closedBall_zero_iff.2 (le_of_eq hz))
  rw [Measure.map_congr hae'] at hb
  have hback : (d.1.2.2 : Measure ℂ).map (autMap (P88.autI g)) = d'.1.2.2 := by
    rw [hb, Measure.map_map (measurable_aut _) (measurable_aut _)]
    conv_rhs => rw [← Measure.map_id (μ := (d'.1.2.2 : Measure ℂ))]
    exact Measure.map_congr (hae.mono fun z hz => P88.autI_autMap g (le_of_eq hz))
  have : CircleGood (d.1.2.2 : Measure ℂ) ↔ CircleGood (d'.1.2.2 : Measure ℂ) :=
    ⟨fun h => hback ▸ h.map_aut _, fun h => hb ▸ h.map_aut _⟩
  simp only [badTest, this]

/-- The kernel gives no mass to the bad boundary measures. -/
theorem kernel_badTest (hL : L4_4_limit) {l : ℝ} (hl : 0 < l) : ∫⁻ d, badTest d ∂S05.K 2 l = 0 := by
  have h := P91.sampled_good (γ := 2) hl (((hL l hl).2.1).mono fun d hd => hd.1)
  rw [lintegral_eq_zero_iff measurable_badTest]
  exact h.mono fun d hd => by simp [badTest, circleGood_of_length hd.1]

open S07 in
/-- Every child of the critical cut has a boundary measure which is diffuse with full
support. Used of P5.3: `CriticalReadoutMeasurable`, `FullMarkedLaw` (one selected jump),
`MatchedJumps`. -/
theorem ae_child (hL : L4_4_limit) {μ : Measure CutSample}
    (hm : AEMeasurable (cutReadout 2) μ) (hF : FullMarkedLaw μ (cutReadout 2))
    (hj : ∀ᵐ p ∂μ, MatchedJumps (cutReadout 2 p)) :
    ∀ᵐ p ∂μ, ∀ n c, (cutReadout 2 p).exploration.offspring n = some c →
      CircleGood (c.disk.1.2.2 : Measure ℂ) := by
  have key : ∀ k : ℕ, ∀ᵐ p ∂μ, ∀ j, jumpEnumeration (branchPath (cutReadout 2 p)) k = some j →
      branchJumpPayload (cutReadout 2 p) j badTest = 0 := by
    intro k
    have hE := P142.isJumpEnumeration
    let pick : CornerPath → Fin 1 → ℝ≥0 × Side := fun v _ => (jumpEnumeration v k).getD (0, S07.Side.left)
    let A : Set CornerPath := {v | (jumpEnumeration v k).isSome}
    have hk : Measurable fun v => jumpEnumeration v k := (measurable_pi_apply k).comp hE.1
    have hc : Measurable fun o : Option (ℝ≥0 × Side) =>
        ((if o.isSome then 1 else 0 : ℕ), o.getD (0, .left)) := comap_measurable _
    have hpick : Measurable pick := Measurable.of_eval fun _ => (hc.comp hk).snd
    have hA : MeasurableSet A := by
      have : A = (fun v => (if (jumpEnumeration v k).isSome then 1 else 0 : ℕ)) ⁻¹' {1} := by
        ext v; simp only [A]; cases h : jumpEnumeration v k <;> simp [h]
      rw [this]; exact (hc.comp hk).fst (measurableSet_singleton 1)
    have h := hF 1 pick hpick (fun v => Function.injective_of_subsingleton _) (fun _ => badTest)
      (fun _ => measurable_badTest) (fun _ => badTest_invariant) (fun _ => badTest_le) A hA
      (fun v hv i => by
        obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hv
        refine ((hE.2 v).1 _).2 ⟨k, ?_⟩
        change _ = some ((jumpEnumeration v k).getD _)
        rw [hj]; rfl)
    simp only [Finset.univ_unique, Finset.prod_singleton] at h
    have hzero : ∀ p : CutSample, p ∈ (fun ω => branchPath (cutReadout 2 ω)) ⁻¹' A →
        branchJumpKernel (cutReadout 2 p) (pick (branchPath (cutReadout 2 p)) default) badTest = 0 := by
      intro p hp
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (show (jumpEnumeration _ k).isSome from hp)
      have hJ := ((hE.2 _).1 j).2 ⟨k, hj⟩
      have e : pick (branchPath (cutReadout 2 p)) default = j := by
        change (jumpEnumeration _ k).getD _ = j
        rw [hj]; rfl
      rw [e]
      exact kernel_badTest hL (abs_pos.2 hJ.2.2)
    have hbp : AEMeasurable (fun ω => branchPath (cutReadout 2 ω)) μ :=
      measurable_branchPath.comp_aemeasurable hm
    have hpre : NullMeasurableSet ((fun ω => branchPath (cutReadout 2 ω)) ⁻¹' A) μ :=
      hbp.nullMeasurable hA
    rw [lintegral_congr_ae ((ae_restrict_iff'₀ hpre).2 (ae_of_all _ hzero)), lintegral_zero] at h
    have hpay : AEMeasurable (fun p => branchJumpPayload (cutReadout 2 p)
        (pick (branchPath (cutReadout 2 p)) default) badTest) μ := by
      have h1 : Measurable fun b : CriticalBranch => b.exploration :=
        (comap_measurable (fun b : CriticalBranch => (b.parent, b.exploration))).snd
      have hE0 : Measurable fun e : S05.E => (e.geometry, e.lengths, e.lifetime, e.remaining,
          e.offspring) := comap_measurable _
      have hq0 : Measurable fun e : S05.E => pick (e.lifetime, e.lengths) default :=
        (measurable_pi_apply default).comp
          (hpick.comp (hE0.snd.snd.fst.prodMk hE0.snd.fst))
      have hq : Measurable fun e : S05.E => ((pick (e.lifetime, e.lengths) default).1,
          toBool (pick (e.lifetime, e.lengths) default).2) :=
        hq0.fst.prodMk ((measurable_from_top (f := toBool)).comp hq0.snd)
      exact ((P104.measurable_payload hq measurable_badTest).comp h1).comp_aemeasurable hm
    have h2 := (lintegral_eq_zero_iff' hpay.restrict).1 h
    rw [Filter.EventuallyEq, ae_restrict_iff'₀ hpre] at h2
    filter_upwards [h2] with p hp j hj
    have e : pick (branchPath (cutReadout 2 p)) default = j := by
      change (jumpEnumeration _ k).getD _ = j
      rw [hj]; rfl
    have := hp (show (jumpEnumeration _ k).isSome by rw [hj]; rfl)
    rw [e] at this; exact this
  filter_upwards [ae_all_iff.2 key, hj] with p hp hmj n c hc
  obtain ⟨a, h1, h2, -, -⟩ := hmj.1 n c hc
  obtain ⟨k, hk⟩ := ((P142.isJumpEnumeration.2 _).1 _).1 h2
  have hz := hp k _ hk
  have hcut : jumpComponent (cutReadout 2 p) c.time a = some c := by
    obtain ⟨m, _, hu⟩ := hmj.2 _ h2
    have hex : ∃ n c', (cutReadout 2 p).exploration.offspring n = some c' ∧ c'.time = c.time ∧
        c'.side = toBool a := ⟨n, c, hc, rfl, h1.symm⟩
    rw [jumpComponent, dite_eq_left hex]
    have e1 : Nat.find hex = m := hu _ (Nat.find_spec hex)
    have e2 : n = m := hu _ ⟨c, hc, rfl, h1.symm⟩
    rw [e1, ← e2, hc]
  have hz' : badTest c.disk = 0 := by
    have hcut' : S05.cutAt (cutReadout 2 p).exploration c.time (toBool a) = some c := hcut
    simpa [branchJumpPayload, S05.jumpPayload, hcut'] using hz
  by_contra hbad
  simp [badTest, hbad] at hz'

end CriticalFK.P228
