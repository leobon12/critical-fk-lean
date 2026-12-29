import CriticalFK.P472Flat
import CriticalFK.P472Good
import CriticalFK.P291Match

/-! P472, part 19: adding a flat test function to the field of the disk keeps the null sets of the marked disk, for every split and for
random splits, and does not change the boundary measure of the disk. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open MoT (chg Conf gaussField latH TwoSided)
open MoT.Anc6 (ofStrip)
open scoped ENNReal NNReal
namespace CriticalFK.P472
open S05 S04 P291
open P104 (LM)

/-! ### The noise -/

theorem reg_pote {f : HTest} (hf : Flat f) : regular hWin (pote (dirTest f)) = regular hWin f :=
  MoT.S03S2.reg_congr fun z hz => MoT.S03J1.pot_latH f hf hz

/-- The shifted noise. -/
def sh (f : HTest) (ω : StripNoise) : StripNoise := (ω.1, ω.2 + regular hWin f)

theorem sh_meas (f : HTest) : Measurable (sh f) := measurable_fst.prodMk ((measurable_reg f).comp measurable_snd)

theorem sh_ac {f : HTest} (hf : Flat f) : stripNoiseLaw.map (sh f) ≪ stripNoiseLaw := by
  have h1 := lat_shift (dirTest f)
  rw [reg_pote hf] at h1
  show (MoT.twoSided.prod (gaussField hWin latH)).map (Prod.map id fun Y => Y + regular hWin f) ≪ MoT.twoSided.prod (gaussField hWin latH)
  rw [← Measure.map_prod_map _ _ measurable_id (measurable_reg f), Measure.map_id]
  exact Measure.AbsolutelyContinuous.rfl.prod h1

theorem strip_conf : Conf Complex.exp quantumStrip hWin := MoT.S06O2.conf_exp

theorem f_cont (f : HTest) {S : Set ℂ} : ContinuousOn (f : ℂ → ℝ) S := f.continuous.continuousOn

theorem shape_sh (f : HTest) (ω : StripNoise) :
    stripShape 2 (sh f ω) = stripShape 2 ω + regular quantumStrip fun z => f (Complex.exp z) := by
  unfold stripShape sh
  dsimp only
  rw [MoT.S03S2.comp_add strip_conf _ (f_cont f)]
  abel

/-- A field on the strip with a flat function added, seen in the half-plane. -/
theorem ofStrip_add (f : HTest) (k : StripField) :
    ofStrip 2 (k + regular quantumStrip fun z => f (Complex.exp z)) = ofStrip 2 k + regular hWin f := by
  unfold MoT.Anc6.ofStrip
  rw [MoT.S03S2.chg_add 2 MoT.S06P9.conf_log _ (u := fun z => f (Complex.exp z)) (f.continuous.comp Complex.continuous_exp).continuousOn]
  congr 1
  refine MoT.S03S2.reg_congr fun z hz => ?_
  show f (Complex.exp (Complex.log z)) = f z
  rw [Complex.exp_log (MoT.S03S2.half_nz hz)]

theorem f_real (f : HTest) (x : ℝ) : f x = 0 := MoT.S03F1.test_off f fun h => by
  have : (0 : ℝ) < (x : ℂ).im := h
  simp at this

/-- The boundary length does not see the function. -/
theorem cr_flat {k : HField} (H : CG {0}ᶜ k) (f : HTest) : cr (k + regular hWin f) = cr k := by
  unfold P291.cr
  rw [(cg_add flat H (f_cont f)).2]
  have : (fun x : ℝ => ENNReal.ofReal (Real.exp (f (x : ℂ)))) = 1 := by funext x; rw [f_real]; simp
  rw [this]; exact withDensity_one

theorem shape_cg : ∀ᵐ ω ∂stripNoiseLaw, CG {0}ᶜ (ofStrip 2 (stripShape 2 ω)) := by
  have h1 : ∀ᵐ ω ∂(stripNoiseLaw : Measure StripNoise), Nice (S41.beadShape 2 2 ω) := nice_shape 2
  filter_upwards [h1, P281.strip_shape_two] with ω a b
  have : ofStrip 2 (stripShape 2 ω) = S41.beadShape 2 2 ω := b
  rw [this]; exact a.cg

theorem per_eq (ω : StripNoise) : shapePerimeter 2 ω = cr (ofStrip 2 (stripShape 2 ω)) univ := by
  unfold shapePerimeter stripLengthInitial
  rw [ite_eq_left rfl]
  unfold stripBoundaryCritical
  rw [Measure.map_apply P90.measurable_stripBoundary MeasurableSet.univ, preimage_univ]; rfl

theorem field_sh (f : HTest) (s : ℝ) : ∀ᵐ ω ∂stripNoiseLaw,
    S04.diskField 2 s (sh f ω) = S04.diskField 2 s ω + regular quantumStrip fun z => f (Complex.exp z) := by
  filter_upwards [shape_cg] with ω hω
  have e : shapePerimeter 2 (sh f ω) = shapePerimeter 2 ω := by
    rw [per_eq, per_eq, shape_sh, ofStrip_add, cr_flat hω]
  unfold S04.diskField IGBlueprint.shift
  rw [e, shape_sh]; abel

/-! ### The disk -/

/-- The disk with a function added to its field. -/
def Td (f : HTest) (D : DiskState) : DiskState := diskState 2 (D.1 + regular quantumStrip fun z => f (Complex.exp z))

theorem Td_meas (f : HTest) : Measurable (Td f) :=
  (P101.measurable_diskState 2).comp ((Lib.N25_2.measurable_add_fld _).comp measurable_fst)

/-- What is used of one disk. -/
structure Flt (D : DiskState) : Prop where
  state : D = diskState 2 D.1
  cg : CG {0}ᶜ (ofStrip 2 D.1)

theorem Flt.len {D : DiskState} (h : Flt D) (f : HTest) : (Td f D).2.2 = D.2.2 := by
  conv_rhs => rw [h.state]
  unfold Td
  rw [P91.lengthState_eq, P91.lengthState_eq]
  have e : halfLength 2 (ofStrip 2 (D.1 + regular quantumStrip fun z => f (Complex.exp z))) = halfLength 2 (ofStrip 2 D.1) := by
    rw [ofStrip_add, half_eq, half_eq, cr_flat h.cg]
  exact congrArg (fun μ : Measure ℝ => finiteVersion (μ.map P91.bd)) e

theorem shape_two : shapeLaw 2 = stripNoiseLaw := by unfold shapeLaw; exact ite_eq_left rfl

theorem disk_flt (s : ℝ) : ∀ᵐ ω ∂stripNoiseLaw, Flt (diskState 2 (S04.diskField 2 s ω)) := by
  filter_upwards [shape_cg] with ω hω
  refine ⟨rfl, ?_⟩
  show CG {0}ᶜ (ofStrip 2 (IGBlueprint.shift _ _))
  have : ofStrip 2 (IGBlueprint.shift (stripShape 2 ω) (perimeterShift 2 (s / boundaryScale 2) (shapePerimeter 2 ω))) =
      ofStrip 2 (stripShape 2 ω) + regular hWin fun _ => perimeterShift 2 (s / boundaryScale 2) (shapePerimeter 2 ω) := by
    unfold MoT.Anc6.ofStrip IGBlueprint.shift
    rw [MoT.S03S2.chg_add 2 MoT.S06P9.conf_log _ continuousOn_const]
  rw [this]
  exact (cg_add flat hω continuousOn_const).1

/-- **Null sets of disks.** -/
theorem disk_null {f : HTest} (hf : Flat f) (s : ℝ) {A : Set DiskState} (hA : MeasurableSet A) (h0 : diskLaw 2 s A = 0) :
    ∀ᵐ ω ∂stripNoiseLaw, Td f (diskState 2 (S04.diskField 2 s ω)) ∉ A := by
  have hm := P88.measurable_state 2 s
  unfold diskLaw at h0
  rw [shape_two, Measure.map_apply hm hA] at h0
  have h1 := sh_ac hf h0
  rw [Measure.map_apply (sh_meas f) (hm hA)] at h1
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1, field_sh f s] with ω a b
  intro k
  refine a ?_
  show diskState 2 (S04.diskField 2 s (sh f ω)) ∈ A
  rw [b]; exact k

/-- **Null sets of marked disks.** -/
theorem marked_null {f : HTest} (hf : Flat f) (z : Split) {A : Set MarkedD} (hA : MeasurableSet A) (h0 : J 2 z A = 0) :
    ∀ᵐ d ∂J 2 z, ((Td f d.1.1, d.1.2), d.2) ∉ A := by
  set s := total z
  set t := z.1 / total z
  have mm := P91.measurable_mark t
  -- the marks are read from the boundary measure
  have h1 : ∀ᵐ p ∂sampledRootLaw 2 s, (p, boundaryLabel p.1.2.2 p.2 t) ∉ A := by
    have : J 2 z A = sampledRootLaw 2 s ((fun p : RootedState => (p, boundaryLabel p.1.2.2 p.2 t)) ⁻¹' A) := Measure.map_apply mm hA
    rw [this] at h0
    exact measure_eq_zero_iff_ae_notMem.1 h0
  have hB : MeasurableSet {p : RootedState | (p, boundaryLabel p.1.2.2 p.2 t) ∈ A} := mm hA
  let N : Set DiskState := {D | P91.lenOf id measurable_id D {x | ((D, x), boundaryLabel D.2.2 x t) ∈ A} ≠ 0}
  have mN : MeasurableSet N := by
    have := Kernel.measurable_kernel_prodMk_left (κ := P91.lenOf id measurable_id) hB
    exact (this (measurableSet_singleton 0)).compl
  have hN : diskLaw 2 s N = 0 := by
    rw [ae_iff] at h1
    simp only [not_not] at h1
    rw [P91.sampled_eq] at h1
    rw [P91.graph_apply _ hB, lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hB)] at h1
    exact (ae_iff.1 h1)
  have h2 : ∀ᵐ D ∂diskLaw 2 s, Td f D ∉ N ∧ (Td f D).2.2 = D.2.2 := by
    have hm := P88.measurable_state 2 s
    unfold diskLaw
    refine (ae_map_iff hm.aemeasurable ((Td_meas f mN).compl.inter ?_)).2 ?_
    · have : StandardBorelSpace (FiniteMeasure ℂ) := P189.finite_standard
      exact measurableSet_eq_fun (Td_meas f).snd.snd measurable_snd.snd
    · rw [shape_two]
      filter_upwards [disk_null hf s mN hN, disk_flt s] with ω a b using ⟨a, b.len f⟩
  have h3 : ∀ᵐ p ∂sampledRootLaw 2 s, (((Td f p.1, p.2), boundaryLabel p.1.2.2 p.2 t) : MarkedD) ∉ A := by
    rw [P91.sampled_eq]
    refine P91.ae_graph (P91.lenOf id measurable_id) (p := fun p : RootedState => (((Td f p.1, p.2), boundaryLabel p.1.2.2 p.2 t) : MarkedD) ∉ A) ?_ ?_
    · exact ((((Td_meas f).comp measurable_fst).prodMk measurable_snd).prodMk (measurable_snd.comp mm) hA).compl
    · filter_upwards [h2] with D hD
      have h4 : P91.lenOf id measurable_id (Td f D) {x | ((Td f D, x), boundaryLabel (Td f D).2.2 x t) ∈ A} = 0 := not_not.1 hD.1
      have h5 : P91.lenOf id measurable_id (Td f D) = P91.lenOf id measurable_id D := by
        rw [P91.lenOf_apply, P91.lenOf_apply]; exact congrArg (fun μ : FiniteMeasure ℂ => lengthProbability μ) hD.2
      rw [h5, hD.2] at h4
      exact measure_eq_zero_iff_ae_notMem.1 h4
  show ∀ᵐ d ∂(sampledRootLaw 2 s).map fun p => (p, boundaryLabel p.1.2.2 p.2 t), ((Td f d.1.1, d.1.2), d.2) ∉ A
  exact (ae_map_iff mm.aemeasurable ((((Td_meas f).comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd hA).compl).2 h3

/-! ### The samples -/

/-- The sample with a function added to the field of the disk. -/
def Tj (f : HTest) (d : MarkedD) : MarkedD := ((Td f d.1.1, d.1.2), d.2)

theorem Tj_meas (f : HTest) : Measurable (Tj f) := (((Td_meas f).comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd

/-- **What holds for almost every sample holds after adding the function.** -/
theorem ae_shift {f : HTest} (hf : Flat f) {ρ : Measure (ℝ × ℝ)} {P : S07.CutSample → Prop} (h : ∀ᵐ p ∂S44.cutMix ρ, P p) :
    ∀ᵐ p ∂S44.cutMix ρ, P (Tj f p.1, p.2) := by
  obtain ⟨A, hA, mA, A0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have m : Measurable fun p : S07.CutSample => (Tj f p.1, p.2) := ((Tj_meas f).comp measurable_fst).prodMk measurable_snd
  have hc := S44.critLaw_prob
  refine measure_mono_null (t := (fun p : S07.CutSample => (Tj f p.1, p.2)) ⁻¹' A) (fun p hp => hA hp) ?_
  unfold S44.cutMix at A0 ⊢
  have mc : ∀ {B : Set S07.CutSample}, MeasurableSet B → Measurable fun z : ℝ × ℝ => S44.cutLaw z B := fun hB =>
    (Measure.measurable_coe hB).comp S44.measurable_cutLaw
  rw [Measure.bind_apply mA S44.measurable_cutLaw.aemeasurable, lintegral_eq_zero_iff (mc mA)] at A0
  rw [Measure.bind_apply (m mA) S44.measurable_cutLaw.aemeasurable,
    lintegral_eq_zero_iff (mc (m mA))]
  filter_upwards [A0] with z hz
  have h1 : ∀ᵐ d ∂J 2 z, S44.critLaw (Prod.mk d ⁻¹' A) = 0 := Measure.ae_ae_of_ae_prod (measure_eq_zero_iff_ae_notMem.1 hz) |>.mono
    fun d hd => measure_eq_zero_iff_ae_notMem.2 hd
  have mB : MeasurableSet {d : MarkedD | S44.critLaw (Prod.mk d ⁻¹' A) ≠ 0} := (measurable_measure_prodMk_left mA (measurableSet_singleton 0)).compl
  have h2 := marked_null hf z mB (ae_iff.1 h1)
  show (J 2 z).prod S44.critLaw _ = 0
  rw [Measure.prod_apply (m mA), lintegral_eq_zero_iff (measurable_measure_prodMk_left (m mA))]
  filter_upwards [h2] with d hd
  exact not_not.1 hd

end CriticalFK.P472
