import CriticalFK.P2028Plan
import CriticalFK.P1818Chart
import CriticalFK.P1818Disk
import CriticalFK.P639Trans
import CriticalFK.P231DiskTest
import CriticalFK.P88HaarClass
import CriticalFK.P88Act
import CriticalFK.P02Normalization

/-! P2273, part 1: the set `Near` of disks whose total length is read near the boundary, in the chart moved by almost every automorphism, and with almost every constant s added to the field
(so no law of `total` under constants is needed). It has `P2028.LocalLengths` (`near_local`), is Borel (`near_measurable`), does not change under automorphisms (`Near.move`), and contains almost every critical disk (`near_disk`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2273
open S04 (DiskAut DiskState autMap automorphismLaw)
open P1818 (edgeWin total)
open S05 (unitField)

/-- The chart of the edge window number m, moved by θ. -/
def mov (θ : DiskAut) (z : ℂ) : ℂ := autMap θ (S04.cayley z)

theorem mov_conf (θ : DiskAut) (m : ℕ) : Conf (mov θ) (edgeWin m) dWin := by
  have h : Conf (mov θ) hWin dWin := (P88.conf_aut θ).comp P189.conf_cayley
  exact ⟨h.diff.mono (P1818.edge_le m), h.inj.mono (P1818.edge_le m), fun z hz => h.maps (P1818.edge_le m hz)⟩

/-- The length read in the window m from the field u moved by θ, with the constant s. -/
def rd (m : ℕ) (θ : DiskAut) (s : ℝ) (u : Fld dWin) : ℝ≥0∞ :=
  ENNReal.ofReal (S04.boundaryScale 2) * total (edgeWin m) (shift (chg 2 (edgeWin m) (mov θ) u) s)

theorem rd_measurable (m : ℕ) : Measurable fun p : (ℝ × DiskAut) × Fld dWin => rd m p.1.2 p.1.1 p.2 := by
  have h1 : Measurable fun p : DiskAut × Fld dWin => chg 2 (edgeWin m) (mov p.1) p.2 := by
    refine P46.measurable_chg_family 2 mov (fun θ => mov_conf θ m) fun z _ => ?_
    have hc : Measurable (starRingEnd ℂ : ℂ → ℂ) := Complex.continuous_conj.measurable
    have a1 : Measurable fun p : DiskAut => p.1.1 := measurable_subtype_coe.fst
    have a2 : Measurable fun p : DiskAut => p.1.2 := measurable_subtype_coe.snd
    exact (a2.mul (measurable_const.sub a1)).div (measurable_const.sub ((hc.comp a1).mul measurable_const))
  have h2 : Measurable fun p : (ℝ × DiskAut) × Fld dWin => shift (chg 2 (edgeWin m) (mov p.1.2) p.2) p.1.1 :=
    P02.measurable_shift.comp ((h1.comp (measurable_fst.snd.prodMk measurable_snd)).prodMk measurable_fst.fst)
  exact ((P1818.measurable_total (P1818.edge_flat m)).comp h2).const_mul _

/-- **The total length of D is read near the boundary.** -/
def Near (D : DiskState) : Prop :=
  ∀ᵐ s : ℝ, ∀ᵐ θ ∂automorphismLaw, ∀ m, rd m θ s (unitField 2 D) = ENNReal.ofReal (Real.exp s) * (D.2.2 : Measure ℂ) univ

seal rd in
theorem near_measurable : MeasurableSet {D : DiskState | Near D} := by
  let B : Set (DiskState × (ℝ × DiskAut)) := {p | ∀ m, rd m p.2.2 p.2.1 (unitField 2 p.1) = ENNReal.ofReal (Real.exp p.2.1) * (p.1.2.2 : Measure ℂ) univ}
  have hB : MeasurableSet B := by
    have e : B = ⋂ m, {p | rd m p.2.2 p.2.1 (unitField 2 p.1) = ENNReal.ofReal (Real.exp p.2.1) * (p.1.2.2 : Measure ℂ) univ} := by ext p; simp [B]
    rw [e]
    have g1 : Measurable fun p : DiskState × (ℝ × DiskAut) => (p.2,unitField 2 p.1) := measurable_snd.prodMk (P231.measurable_unit.comp measurable_fst)
    have g2 : Measurable fun p : DiskState × (ℝ × DiskAut) => (p.1.2.2 : Measure ℂ) univ := P91.measurable_mass.comp measurable_fst.snd.snd
    have g3 : Measurable fun p : DiskState × (ℝ × DiskAut) => ENNReal.ofReal (Real.exp p.2.1) := (Real.measurable_exp.comp measurable_snd.fst).ennreal_ofReal
    refine MeasurableSet.iInter fun m => ?_
    have g4 : Measurable fun p : DiskState × (ℝ × DiskAut) => rd m p.2.2 p.2.1 (unitField 2 p.1) := (rd_measurable m).comp g1
    exact measurableSet_eq_fun g4 (g3.mul g2)
  have e : {D : DiskState | Near D} = {D | ((volume : Measure ℝ).prod automorphismLaw) (Prod.mk D ⁻¹' Bᶜ) = 0} := by
    ext D
    have hs : MeasurableSet {x : ℝ × DiskAut | (D,x) ∈ B} := measurable_prodMk_left hB
    exact (Measure.ae_prod_iff_ae_ae (μ := (volume : Measure ℝ)) (ν := automorphismLaw) (p := fun x => (D,x) ∈ B) hs).symm
  rw [e]
  exact (measurable_measure_prodMk_left hB.compl) (measurableSet_singleton 0)

theorem rd_move (m : ℕ) (θ α : DiskAut) (s : ℝ) (u : Fld dWin) : rd m α s (chg 2 dWin (autMap θ) u) = rd m (P88.autM θ α) s u := by
  unfold rd
  rw [chg_comp 2 (P88.conf_aut θ) (mov_conf α m)]
  refine congrArg (fun k => _ * total (edgeWin m) (shift k s)) (S03S2.chg_congr' 2 (fun z hz => ?_) _)
  exact (P88.autM_map θ α (P1818.cayley_lt (P1818.edge_le m hz)).le).symm

/-- `Near` does not change under automorphisms. -/
theorem Near.move {D D' : DiskState} (h : Near D) {θ : DiskAut} (e : unitField 2 D' = chg 2 dWin (autMap θ) (unitField 2 D))
    (hb : (D'.2.2 : Measure ℂ) univ = (D.2.2 : Measure ℂ) univ) : Near D' := by
  filter_upwards [h] with s hs
  filter_upwards [(P88.qmp_left θ).ae hs] with α hα m
  rw [e, rd_move, hb]; exact hα m

/-- An automorphism carries a thin collar into a collar. -/
theorem collar_maps (θ : DiskAut) {b : ℝ} (hb : b < 1) : ∃ m, MapsTo (mov θ) (points (edgeWin m)) (points (P2028.collar b)) := by
  have hc : ContinuousOn (autMap θ) (Metric.closedBall 0 1) := by
    unfold S04.autMap
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => ?_
    exact P88.one_sub_ne θ.2.1 (mem_closedBall_zero_iff.1 hz)
  let C : Set ℂ := Metric.closedBall 0 1 ∩ (fun z => ‖autMap θ z‖) ⁻¹' Iic b
  have hC : IsCompact C := (isCompact_closedBall _ _).of_isClosed_subset (hc.norm.preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_Iic) inter_subset_left
  obtain ⟨ρ, hρ, h1⟩ : ∃ ρ : ℝ, ρ < 1 ∧ ∀ w ∈ C, ‖w‖ ≤ ρ := by
    rcases C.eq_empty_or_nonempty with he | hn
    · exact ⟨0, one_pos, fun w hw => by rw [he] at hw; exact hw.elim⟩
    · obtain ⟨w, hw, hm⟩ := hC.exists_isMaxOn hn continuous_norm.continuousOn
      refine ⟨‖w‖, lt_of_le_of_ne (mem_closedBall_zero_iff.1 hw.1) fun h => ?_, fun v hv => hm hv⟩
      have h2 : ‖autMap θ w‖ ≤ b := hw.2
      rw [P88.autMap_circle θ h] at h2
      exact absurd h2 (not_le.2 hb)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hρ)
  refine ⟨m, fun z hz => ?_⟩
  obtain ⟨h3, h4⟩ := P1818.cayley_an hz
  refine ⟨?_, P88.autMap_lt θ h4⟩
  by_contra hn
  have h5 := h1 (S04.cayley z) ⟨mem_closedBall_zero_iff.2 h4.le, not_lt.1 hn⟩
  have h8 : 1 / ((m : ℝ) + 2) ≤ 1 / ((m : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

theorem collar_le (b : ℝ) : P2028.collar b ≤ dWin := fun _ hz => P88.mem_disk.2 hz.2

/-- **The total length is read near the boundary.** -/
theorem near_local : P2028.LocalLengths {D | Near D} := by
  intro D hD D' hD' θ τ b hb e
  have ht : ∀ᵐ s : ℝ, ∀ᵐ α ∂automorphismLaw, ∀ m, rd m α (s + τ) (unitField 2 D) = ENNReal.ofReal (Real.exp (s + τ)) * (D.2.2 : Measure ℂ) univ :=
    (measurePreserving_add_right (volume : Measure ℝ) τ).quasiMeasurePreserving.ae hD
  have hD' : Near D' := hD'
  obtain ⟨s, h1, h2⟩ := (hD'.and ht).exists
  obtain ⟨α, h3, h4⟩ := (h1.and ((P88.qmp_left θ).ae h2)).exists
  obtain ⟨m, hm⟩ := collar_maps α hb
  have cm : Conf (mov α) (edgeWin m) (P2028.collar b) := ⟨(mov_conf α m).diff, (mov_conf α m).inj, hm⟩
  have key : rd m α s (unitField 2 D') = rd m (P88.autM θ α) (s + τ) (unitField 2 D) := by
    rw [← rd_move]
    unfold rd
    rw [← P189.chg_rest (collar_le b) cm (unitField 2 D'), e, P189.chg_rest (collar_le b) cm, P65.chg_shift 2 (mov_conf α m), P130.shift_shift, add_comm τ s]
  rw [h3 m, h4 m, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos s).le, mul_assoc] at key
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 (Real.exp_pos s)).ne' ENNReal.ofReal_ne_top).1 key

/-! ### Critical disks -/

theorem act_onto (θ : DiskAut) : ConfOnto (P88.act θ) hWin hWin := by
  refine ⟨(P88.conf_act θ).diff, (P88.conf_act θ).maps, (P88.conf_act θ).inj, fun w hw => ⟨P88.act (P88.autI θ) w, (P88.conf_act _).maps hw, ?_⟩⟩
  have h1 := P88.cayley_lt hw
  show S04.uncayley (autMap θ (S04.cayley (P88.act (P88.autI θ) w))) = w
  rw [P88.cayley_act hw, P88.autMap_autI θ h1.le]
  exact QuantumZipper.CA.cayleyInv_cayley (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (le_of_lt hw))

/-- A disk with a nice field and its own length. -/
theorem near_of {d : DiskState} (hd : d = S04.diskState 2 d.1) {l : ℝ} (hl : 0 < l) (H : S04.CircleLength (d.2.2 : Measure ℂ) l) (N : P291.Nice (P639.hf d)) : Near d := by
  obtain ⟨hfin, htot⟩ := P1818.disk_total hl hd H
  refine ae_of_all _ fun s => ae_of_all _ fun θ m => ?_
  have c := P88.conf_act θ
  have c' : Conf (P88.act θ) (edgeWin m) hWin := ⟨c.diff.mono (P1818.edge_le m), c.inj.mono (P1818.edge_le m), fun z hz => c.maps (P1818.edge_le m hz)⟩
  have e1 : chg 2 (edgeWin m) (mov θ) (unitField 2 d) = chg 2 (edgeWin m) (P88.act θ) (P639.hf d) := by
    rw [← P1818.hf_eq', chg_comp 2 P189.conf_cayley c']
    exact S03S2.chg_congr' 2 (fun z hz => (P88.cayley_act (P1818.edge_le m hz)).symm) _
  have e2 : shift (chg 2 (edgeWin m) (mov θ) (unitField 2 d)) s = restrictField (edgeWin m) (chg 2 hWin (P88.act θ) (shift (P639.hf d) s)) := by
    rw [e1, P639.chg_sub (P1818.edge_le m) c, P65.chg_shift 2 c']
  have e3 : P291.cr (shift (P639.hf d) s) univ = ENNReal.ofReal (Real.exp s) * P291.cr (P639.hf d) univ := by
    rw [P291.cr_shift, Measure.smul_apply, smul_eq_mul]
  unfold rd
  rw [e2, P1818.total_chart (P1818.edge_le m) (P1818.edge_flat m) (N.shift s) (by rw [e3]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) (act_onto θ), e3,
    mul_left_comm, htot, H.2.1]

/-- **Almost every critical disk.** -/
theorem near_disk {l : ℝ} (hl : 0 < l) : ∀ᵐ d ∂S04.criticalDisk l, Near d := by
  obtain ⟨A, -, h1, h2⟩ := P639.exists_nice
  have ms : Measurable (S04.diskState 2) := P101.measurable_diskState 2
  have h3 : ∀ᵐ d ∂S04.criticalDisk l, d = S04.diskState 2 d.1 :=
    (ae_map_iff (ms.comp (P110.measurable_field 2 l)).aemeasurable (measurableSet_eq_fun measurable_id (ms.comp measurable_fst))).2 (ae_of_all _ fun _ => rfl)
  filter_upwards [h2 l, h3, P101.disk_good P158.l44 (Or.inr rfl) hl] with d a b c using near_of b hl c (h1 d a)

/-! ### The test -/

def test (d : S05.D) : ℝ≥0∞ := if Near d.1 then 0 else 1

theorem test_measurable : Measurable test := Measurable.ite (measurable_fst near_measurable) measurable_const measurable_const
theorem test_le (d : S05.D) : test d ≤ 1 := by unfold test; split_ifs <;> simp
theorem test_zero {d : S05.D} : test d = 0 ↔ Near d.1 := by unfold test; split_ifs with h <;> simp [h]

theorem test_invariant : S05.RootInvariant 2 test := by
  intro d d' f _ hd' hf hc hr _ hb
  obtain ⟨θ, hθ⟩ := P104.exists_aut hf hc
  have e : unitField 2 d'.1 = chg 2 dWin f (unitField 2 d.1) := by
    have h := hr; unfold S05.rootSurface Srf.pull at h
    simp only [Srf.mk.injEq, heq_eq_eq, true_and] at h
    exact h.1
  have e1 : unitField 2 d'.1 = chg 2 dWin (autMap θ) (unitField 2 d.1) := by
    rw [e]; exact S03S2.chg_congr' 2 (fun z hz => hθ (mem_closedBall_zero_iff.2 (P88.mem_disk.1 hz).le)) _
  have e2 : unitField 2 d.1 = chg 2 dWin (autMap (P88.autI θ)) (unitField 2 d'.1) := by
    rw [e1, chg_comp 2 (P88.conf_aut θ) (P88.conf_aut (P88.autI θ))]
    refine ((S03S2.chg_congr' 2 (fun z hz => ?_) _).trans (chg_id 2 _)).symm
    exact P88.autMap_autI θ (P88.mem_disk.1 hz).le
  have hm : (d.1.2.2 : Measure ℂ) univ = (d'.1.2.2 : Measure ℂ) univ := by
    have hae : ∀ᵐ z ∂(d'.1.2.2 : Measure ℂ), z ∈ S04.boundaryCircle := by rw [ae_iff]; exact hd'.2
    have : (d.1.2.2 : Measure ℂ) = (d'.1.2.2 : Measure ℂ).map (autMap θ) := by
      rw [hb]; exact Measure.map_congr (hae.mono fun z hz => hθ (mem_closedBall_zero_iff.2 (le_of_eq (show ‖z‖ = 1 from hz))))
    rw [this, Measure.map_apply (P88.measurable_autMap θ) MeasurableSet.univ, preimage_univ]
  unfold test
  rw [propext (⟨fun h => h.move e1 hm.symm, fun h => h.move e2 hm⟩ : Near d.1 ↔ Near d'.1)]

theorem test_K {l : ℝ} (hl : 0 < l) : ∫⁻ d, test d ∂S05.K 2 l = 0 := by
  rw [lintegral_eq_zero_iff test_measurable]
  have h : ∀ᵐ p ∂S04.sampledRootLaw 2 l, Near p.1 := by
    rw [P91.sampled_eq]
    exact P91.ae_graph (P91.lenOf id measurable_id) (p := fun p : S05.D => Near p.1) (measurable_fst near_measurable) ((near_disk hl).mono fun d hd => ae_of_all _ fun _ => hd)
  exact h.mono fun d hd => test_zero.2 hd

end CriticalFK.P2273
#print axioms CriticalFK.P2273.near_local
#print axioms CriticalFK.P2273.test_K
