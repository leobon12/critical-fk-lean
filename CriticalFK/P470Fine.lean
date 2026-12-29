import CriticalFK.P470Rim
import CriticalFK.P281Height
import CriticalFK.P104Law
import CriticalFK.P107Geo

/-! P470, part 2: critical half-plane fields whose area and length may be read in every chart; an invariant Borel version.
(`P104Fine`, `P104Cov` at `γ = 2`.) -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
namespace CriticalFK.P470
open S04 P291
open MoT.Anc6 (toStrip ofStrip)
open P88 (moved act autM autI)

/-- The area of the critical disk with half-plane field `k`, on the unit disk. -/
def AM (k : HField) : Measure ℂ := S01.criticalChaos (chg 2 dWin uncayley k)
/-- Its boundary length, on the unit circle. -/
abbrev LM (k : HField) : Measure ℂ := P104.LM 2 k

/-- Area and length of `k` are good in every chart. -/
structure Fine (k : HField) : Prop where
  rim : Rim k
  bulk : P47.CriticalGood (chg 2 dWin uncayley k)
  fin : IsFiniteMeasure (AM k)
  circ : 0 < (LM k univ).toReal ∧ CircleLength (LM k) (LM k univ).toReal

variable {k : HField}

/-! ### Measures on the circle -/

theorem circle_map {ν : Measure ℂ} {s : ℝ} (H : CircleLength ν s) (g : DiskAut) : CircleLength (ν.map (autMap g)) s := by
  obtain ⟨h1, h2, h3, h4⟩ := H
  have hm := P88.measurable_autMap g
  have mC : MeasurableSet boundaryCircle := P91.measurableSet_circle
  refine ⟨?_, ?_, fun z => ?_, fun O hO hn => ?_⟩
  · rw [Measure.map_apply hm mC.compl]
    exact measure_mono_null (fun w hw hw1 => hw (P88.autMap_circle g hw1)) h1
  · rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, h2]
  · rw [Measure.map_apply hm (measurableSet_singleton z)]
    refine measure_mono_null (t := boundaryCircleᶜ ∪ {autMap (autI g) z}) (fun w hw => ?_) (measure_union_null h1 (h3 _))
    by_cases hw1 : w ∈ boundaryCircle
    · have hw2 : ‖w‖ = 1 := hw1
      have hw : autMap g w = z := hw
      exact Or.inr (by rw [← hw, P88.autI_autMap g hw2.le]; rfl)
    · exact Or.inl hw1
  · obtain ⟨z, hz, hz1⟩ := hn
    have hz1 : ‖z‖ = 1 := hz1
    have hw : autMap g (autMap (autI g) z) = z := P88.autMap_autI g hz1.le
    have hw1 : ‖autMap (autI g) z‖ = 1 := P88.autMap_circle _ hz1
    have hc := P104.cont_autMap g hw1.le
    obtain ⟨O', h5, h6, h7⟩ := mem_nhds_iff.1 (hc (hO.mem_nhds (by rw [hw]; exact hz)))
    rw [Measure.map_apply hm hO.measurableSet]
    exact (h4 O' h6 ⟨_, h7, hw1⟩).trans_le (measure_mono h5)

theorem LM_supp (k : HField) : ∀ᵐ z ∂LM k, ‖z‖ = 1 := by
  refine (ae_map_iff P91.measurable_bd.aemeasurable P91.measurableSet_circle).2 (.of_forall fun x => P91.bd_mem x)

theorem Rim.cov' (H : Rim k) (g : DiskAut) : LM (P88.moved 2 g k) = (LM k).map (autMap (autI g)) := by
  show P104.LM 2 _ = Measure.map _ (P104.LM 2 k)
  rw [← H.cov g, Measure.map_map (P88.measurable_autMap _) (P88.measurable_autMap _)]
  refine (Measure.map_id.symm).trans (Measure.map_congr ?_)
  filter_upwards [LM_supp (P88.moved 2 g k)] with z hz
  exact (P88.autI_autMap g hz.le).symm

/-! ### Moving the field -/

theorem unit_moved (g : DiskAut) (k : HField) :
    chg 2 dWin uncayley (moved 2 g k) = chg 2 dWin (autMap g) (chg 2 dWin uncayley k) := by
  unfold P88.moved
  rw [chg_comp 2 P88.conf_uncayley (P88.conf_aut g), chg_comp 2 (P88.conf_act g) P88.conf_uncayley]
  refine S03S2.chg_congr' 2 (fun w hw => ?_) _
  have hw1 : w ≠ 1 := P88.ne_one_of (P88.mem_disk.1 hw)
  show uncayley (autMap g (S04.cayley (uncayley w))) = uncayley (autMap g w)
  rw [P88.cayley_uncayley hw1]

theorem AM_cov (H : Fine k) (g : DiskAut) : (AM (moved 2 g k)).map (autMap g) = AM k := by
  unfold AM; rw [unit_moved]
  exact P54.criticalChaos_chart (P104.aut_onto g) H.bulk

theorem Fine.moved (H : Fine k) (g : DiskAut) : Fine (moved 2 g k) := by
  refine ⟨H.rim.moved g, by rw [unit_moved]; exact P158.good_chart (P104.aut_onto g) H.bulk, ⟨?_⟩, ?_⟩
  · have h1 := congrArg (fun μ : Measure ℂ => μ univ) (AM_cov H g)
    simp only [Measure.map_apply (P88.measurable_autMap g) MeasurableSet.univ, preimage_univ] at h1
    rw [h1]; exact H.fin.measure_univ_lt_top
  · have e : LM (P88.moved 2 g k) univ = LM k univ := by
      rw [H.rim.cov' g, Measure.map_apply (P88.measurable_autMap _) MeasurableSet.univ, preimage_univ]
    rw [e, H.rim.cov' g]
    exact ⟨H.circ.1, circle_map H.circ.2 _⟩

theorem fine_moved (g : DiskAut) (k : HField) : Fine (moved 2 g k) ↔ Fine k :=
  ⟨fun h => by rw [← P104.moved_one k g]; exact h.moved _, fun h => h.moved g⟩

theorem whole_shift (H : Whole k) (c : ℝ) : Whole (IGBlueprint.shift k c) := by
  obtain ⟨h1, h2⟩ := cg_add (flat isOpen_univ) H.1 (w := fun _ => c) continuousOn_const
  refine ⟨h1, fun x => ?_⟩
  show S04.boundaryCritical hWin univ (k + regular hWin fun _ => c) {x} = 0
  rw [h2, withDensity_const, Measure.smul_apply, H.2 x, smul_zero]

theorem LM_shift (k : HField) (c : ℝ) : LM (IGBlueprint.shift k c) = ENNReal.ofReal (Real.exp c) • LM k := by
  show (halfLength 2 _).map _ = _ • (halfLength 2 _).map _
  rw [← Measure.map_smul _ P91.measurable_bd.aemeasurable]
  congr 1
  unfold halfLength boundaryInitial
  rw [ite_eq_left rfl, ite_eq_left rfl, P99.critical_shift, smul_comm]

theorem unit_shift (k : HField) (c : ℝ) : chg 2 dWin uncayley (IGBlueprint.shift k c) = IGBlueprint.shift (chg 2 dWin uncayley k) c :=
  S08J.chg_shift P88.conf_uncayley k c

theorem AM_shift (H : P47.CriticalGood (chg 2 dWin uncayley k)) (c : ℝ) :
    AM (IGBlueprint.shift k c) = ENNReal.ofReal (Real.exp (2 * c)) • AM k := by
  unfold AM; rw [unit_shift]
  have e := P47.criticalChaos_eq (P47.sequenceLimit_add H.1 H.2.2 (u := fun _ => c) continuousOn_const)
  exact e.trans (withDensity_const _)

theorem circle_smul {ν : Measure ℂ} {s : ℝ} (H : CircleLength ν s) (c : ℝ) :
    CircleLength (ENNReal.ofReal (Real.exp c) • ν) (Real.exp c * s) := by
  obtain ⟨h1, h2, h3, h4⟩ := H
  refine ⟨by rw [Measure.smul_apply, h1, smul_zero], ?_, fun z => by rw [Measure.smul_apply, h3, smul_zero], fun O hO hn => ?_⟩
  · rw [Measure.smul_apply, h2, smul_eq_mul, ENNReal.ofReal_mul (Real.exp_pos c).le]
  · rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos c)).ne' (h4 O hO hn).ne'

theorem Fine.shift (H : Fine k) (c : ℝ) : Fine (IGBlueprint.shift k c) := by
  obtain ⟨g, h, hne, h1, h2⟩ := H.rim
  have e := AM_shift H.bulk c
  have hF := H.fin
  refine ⟨⟨g, h, hne, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [P104.moved_shift]; exact whole_shift h1 c
  · rw [P104.moved_shift]; exact whole_shift h2 c
  · rw [unit_shift]; exact P47.criticalGood_add H.bulk continuousOn_const
  · rw [e]; exact ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  · have e1 : (LM (IGBlueprint.shift k c) univ).toReal = Real.exp c * (LM k univ).toReal := by
      rw [LM_shift, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos c).le]
    rw [e1, LM_shift]
    exact ⟨mul_pos (Real.exp_pos c) H.circ.1, circle_smul H.circ.2 c⟩

theorem fine_shift (c : ℝ) (k : HField) : Fine (IGBlueprint.shift k c) ↔ Fine k := by
  refine ⟨fun h => ?_, fun h => h.shift c⟩
  have := h.shift (-c)
  rwa [S04C3.shift_shift, add_neg_cancel, S34J1.shift_zero'] at this

/-! ### The area and the state -/

theorem AM_ball (k : HField) : AM k (Metric.ball 0 1)ᶜ = 0 := by
  rw [← P104.ptsD]; exact (P47.criticalChaos_local _).1

theorem AM_ne (H : Fine k) : AM k ≠ 0 := fun h0 => by
  have h1 := H.bulk.2.1.2.2 (points dWin) dWin.isOpen Subset.rfl ⟨0, P88.mem_disk.2 (by simp)⟩
  change 0 < AM k _ at h1
  rw [h0] at h1; exact lt_irrefl _ h1

theorem state_area {f : StripField} (H : Fine (ofStrip 2 f)) : ((diskState 2 f).2.1 : Measure ℂ) = AM (ofStrip 2 f) := by
  have e : chg 2 dWin uncayley (ofStrip 2 f) = S05.unitField 2 (diskState 2 f) := (P104.unit_eq rfl).symm
  have hF := H.fin
  have hB : P47.CriticalGood (S05.unitField 2 (diskState 2 f)) := e ▸ H.bulk
  have e2 : chg 2 quantumStrip S04.compactify (S05.unitField 2 (diskState 2 f)) = f := by
    show chg 2 quantumStrip S04.compactify (chg 2 dWin (fun z => Complex.log (uncayley z)) f) = f
    rw [chg_comp 2 P104.conf_strip P107.conf_compactify]
    exact (S03S2.chg_congr' 2 (g := id) (fun z hz => P107.expand_compactify hz) f).trans (chg_id 2 f)
  have hf : P47.CriticalGood f := by have := P158.good_chart P158.ontoS hB; rwa [e2] at this
  have h3 := P54.criticalChaos_chart P158.ontoS hB
  rw [e2] at h3
  have := (P158.fine_state hf (by rw [h3, ← e]; exact hF)).2
  rw [this, ← e]; rfl

theorem state_len {f : StripField} (H : Fine (ofStrip 2 f)) : ((diskState 2 f).2.2 : Measure ℂ) = LM (ofStrip 2 f) := by
  have : IsFiniteMeasure ((halfLength 2 (chg 2 hWin Complex.log f)).map P91.bd) := P91.CircleLength.finite H.circ.2
  rw [P91.lengthState_eq]
  exact P91.finiteVersion_coe _

/-! ### Almost every disk -/

theorem half_law (s : ℝ) : diskHalfLaw 2 s = (shapeLaw 2).map fun ω => ofStrip 2 (S04.diskField 2 s ω) := rfl

theorem measurable_half (s : ℝ) : Measurable fun ω : StripNoise => ofStrip 2 (S04.diskField 2 s ω) := P88.measurable_halfSample 2 s

theorem fine_ae {s : ℝ} (hs : 0 < s) : ∀ᵐ ω ∂shapeLaw 2, Fine (ofStrip 2 (S04.diskField 2 s ω)) := by
  have h1 := ae_of_ae_map (measurable_half s).aemeasurable (rim_ae hs)
  have h2 := ae_of_ae_map (measurable_half s).aemeasurable (P88.half_good (Or.inr rfl) hs ((P158.l44 s hs).2.1.mono fun d hd => hd.1))
  filter_upwards [h1, h2, P158.sample_fine hs] with ω k1 k2 k3
  have e : chg 2 dWin uncayley (ofStrip 2 (S04.diskField 2 s ω)) = S05.unitField 2 (diskState 2 (S04.diskField 2 s ω)) :=
    (P104.unit_eq rfl).symm
  have hC : CircleLength (LM (ofStrip 2 (S04.diskField 2 s ω))) s := P91.circleLength_of k2.2.1 (fun O hO hn _ => k2.2.2 O hO hn) k2.1
  have hT : (LM (ofStrip 2 (S04.diskField 2 s ω)) univ).toReal = s := by rw [hC.2.1, ENNReal.toReal_ofReal hs.le]
  refine ⟨k1, by rw [e]; exact k3.1, ?_, by rw [hT]; exact ⟨hs, hC⟩⟩
  unfold AM; rw [e, ← k3.2]; infer_instance

/-- The disks of all perimeters are shifted copies of one. -/
theorem sample_shift : ∀ᵐ ω ∂shapeLaw 2, ∀ s : ℝ, 0 < s →
    ofStrip 2 (S04.diskField 2 s ω) = IGBlueprint.shift (ofStrip 2 (S04.diskField 2 1 ω)) (Real.log s) := by
  have e : shapeLaw 2 = stripNoiseLaw := ite_eq_left rfl
  rw [e]
  filter_upwards [P281.disk_shift P149.local_chaos, P281.noise_good] with ω h1 h2 s hs
  rw [h1 s hs, h1 1 one_pos, S04C3.bead_shift (γ := 2) (v := 2) (by norm_num) (c := wedgeDrift 2 2) h2, Real.log_one]
  congr 2; ring

/-- **An invariant Borel set of good fields**, of full measure for the critical disks of all perimeters at once. -/
theorem exists_fine : ∃ A : Set HField, MeasurableSet A ∧ (∀ k ∈ A, Fine k) ∧ (∀ g : DiskAut, ∀ k ∈ A, moved 2 g k ∈ A) ∧
    ∀ᵐ ω ∂shapeLaw 2, ∀ s : ℝ, 0 < s → ofStrip 2 (S04.diskField 2 s ω) ∈ A := by
  have : IsProbabilityMeasure (diskHalfLaw 2 1) := P88.half_prob (Or.inr rfl) 1
  have hT : Measurable fun q : HField × (DiskAut × ℝ) => IGBlueprint.shift (moved 2 q.2.1 q.1) q.2.2 :=
    S04C3.meas_shift (Measurable.comp (g := fun p : DiskAut × HField => moved 2 p.1 p.2) (f := fun q : HField × (DiskAut × ℝ) => (q.2.1, q.1))
      (P88.measurable_moved 2) (measurable_snd.fst.prodMk measurable_fst)) measurable_snd.snd
  have : NeZero (automorphismLaw.prod (volume : Measure ℝ)) := ⟨fun h0 => by
    have h1 := congrArg (fun μ : Measure (DiskAut × ℝ) => μ univ) h0
    simp only [← univ_prod_univ, Measure.prod_prod, measure_univ, Real.volume_univ, Measure.coe_zero, Pi.zero_apply, one_mul] at h1
    exact ENNReal.top_ne_zero h1⟩
  have := P88.shape_prob (γ := 2) (Or.inr rfl)
  have h0 : ∀ᵐ k ∂diskHalfLaw 2 1, Fine k := P131.ae_push (measurable_half 1) (fine_ae one_pos)
  obtain ⟨A, h1, h2, h3, h4⟩ := S34J1.exists_inv (ν := automorphismLaw.prod (volume : Measure ℝ)) hT h0 fun k g => by
    show Fine (IGBlueprint.shift (moved 2 g.1 k) g.2) ↔ _
    rw [fine_shift, fine_moved]
  have a1 : ∀ g : DiskAut, ∀ k ∈ A, moved 2 g k ∈ A := fun g => by
    refine h4 (moved 2 g) (fun q => (autM g q.1, q.2)) ?_ fun k q => ?_
    · exact S34J1.quasi_prod (P88.qmp_left g) (Measure.QuasiMeasurePreserving.id volume)
    · show IGBlueprint.shift (moved 2 q.1 (moved 2 g k)) q.2 = IGBlueprint.shift (moved 2 (autM g q.1) k) q.2
      rw [P88.moved_moved]
  have a2 : ∀ c, ∀ k ∈ A, IGBlueprint.shift k c ∈ A := fun c => by
    refine h4 (fun k => IGBlueprint.shift k c) (fun q => (q.1, q.2 + c)) ?_ fun k q => ?_
    · exact S34J1.quasi_prod (Measure.QuasiMeasurePreserving.id automorphismLaw) (measurePreserving_add_right volume c).quasiMeasurePreserving
    · show IGBlueprint.shift (moved 2 q.1 (IGBlueprint.shift k c)) q.2 = IGBlueprint.shift (moved 2 q.1 k) (q.2 + c)
      rw [P104.moved_shift, S04C3.shift_shift, add_comm c]
  refine ⟨A, h1, h2, a1, ?_⟩
  filter_upwards [sample_shift, ae_of_ae_map (measurable_half 1).aemeasurable h3] with ω k1 k2 s hs
  rw [k1 s hs]; exact a2 _ _ k2

end CriticalFK.P470
