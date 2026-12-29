import CriticalFK.P1818Read
import CriticalFK.P639Trans
import CriticalFK.P639Almost
import CriticalFK.P98Maps
import CriticalFK.P189Length
import CriticalFK.P281Disk
import CriticalFK.S50Defs
import CriticalFK.P192Length
import CriticalFK.P701FieldsLaw

/-! P1818, part 3: the length of a cut loop is the total length of the field of the sphere in any chart of its inside; it is read
near the boundary. (`cut_chart`, `hf_eq`, `disk_measure`, `sigma_cut` repeat proofs of `P639Rec` and `P639`, which were not yet
compiled.) -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1818
open S04 (CircleLength DiskState)
open S08 S50 P639

section Disk
variable {x : PalmPoint} {side : Bool} {d : DiskState} {e : SphereClosureMap}

theorem ext_inj' (h : Function.Injective e) : InjOn (closureExtension e) (Metric.closedBall 0 1) := fun z hz w hw he => by
  have h1 : closureExtension e z = e ⟨z, hz⟩ := dite_eq_left hz
  have h2 : closureExtension e w = e ⟨w, hw⟩ := dite_eq_left hw
  rw [h1, h2] at he
  exact congrArg Subtype.val (h he)

theorem cut_inner' (h : InteriorCut 2 x side d e) : closureExtension e '' Metric.ball 0 1 = sideDomain x.2.1 side := by
  obtain ⟨M, φ, -, -, -, him, he, -⟩ := h
  rw [← him]; exact image_congr he

theorem cut_chart' (h : InteriorCut 2 x side d e) {N : ST2.Sphere ≃ₜ ST2.Sphere} (hN : ST2.IsMobius N) {ρ : ℂ → ℂ} {V : Window} (cρ : Conf ρ V ⊤)
    (hV : ∀ z ∈ points V, N (pt (ρ z)) ∈ sideDomain x.2.1 side) : ∃ κ, Conf κ V dWin ∧
      (∀ z ∈ points V, closureExtension e (κ z) = N (pt (ρ z))) ∧ chg 2 V ρ (LF x.1.1 N) = chg 2 V κ (S09.unitChart d.1) := by
  obtain ⟨M, φ, hM, hd, hi, him, he, hf, -⟩ := h
  have cφ : Conf φ dWin ⊤ := ⟨by rwa [P189.points_disk], by rwa [P189.points_disk], fun _ _ => trivial⟩
  obtain ⟨κ, h1, h2, h3⟩ := chart_trans x.1.1 hM hN cφ cρ fun z hz => by
    have h4 := hV z hz
    rw [← him] at h4
    obtain ⟨w, hw, e1⟩ := h4
    exact ⟨w, hw, e1.symm⟩
  refine ⟨κ, h1, fun z hz => ?_, ?_⟩
  · have h5 := h1.maps hz
    rw [P189.points_disk] at h5
    rw [he _ h5]; exact h2 z hz
  · rw [hf, P189.unitChart_chg cφ]; exact h3

theorem hf_eq' (d : DiskState) : chg 2 hWin S04.cayley (S09.unitChart d.1) = hf d := by
  unfold S09.unitChart hf
  rw [chg_comp 2 P189.conf_logUncayley P189.conf_cayley]
  refine S03S2.chg_congr' 2 (fun z hz => ?_) _
  exact congrArg Complex.log (QuantumZipper.CA.cayleyInv_cayley (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (le_of_lt hz)))

/-- The total length of the circle, read on the line. -/
theorem disk_total {s : ℝ} (hs : 0 < s) (hd : d = S04.diskState 2 d.1) (H : CircleLength d.2.2 s) :
    P291.cr (hf d) univ ≠ ⊤ ∧ ENNReal.ofReal (S04.boundaryScale 2) * P291.cr (hf d) univ = ENNReal.ofReal s := by
  have e1 : (d.2.2 : Measure ℂ) = S04.finiteVersion ((S04.stripLength 2 d.1).map S04.compactify) := by
    conv_lhs => rw [hd]
    rfl
  have mb : Measurable fun x : ℝ => S04.compactify (S04.stripBoundary x) := P189.measurable_compactify.comp P189.measurable_stripBoundary
  have e2 : (S04.stripLength 2 d.1).map S04.compactify =
      ENNReal.ofReal (S04.boundaryScale 2) • (P291.cr (hf d)).map fun x : ℝ => S04.compactify (S04.stripBoundary x) := by
    unfold S04.stripLength S04.stripLengthInitial S04.stripBoundaryCritical
    rw [ite_eq_left rfl, Measure.map_smul _ P189.measurable_compactify.aemeasurable,
      Measure.map_map P189.measurable_compactify P189.measurable_stripBoundary]
    rfl
  have hfin : IsFiniteMeasure ((S04.stripLength 2 d.1).map S04.compactify) := by
    by_contra hn
    have h1 := H.2.1
    rw [e1, show S04.finiteVersion ((S04.stripLength 2 d.1).map S04.compactify) = 0 from dite_eq_right hn] at h1
    have h2 : (0 : ℝ≥0∞) = ENNReal.ofReal s := h1
    exact (ENNReal.ofReal_pos.2 hs).ne h2
  have e3 : (d.2.2 : Measure ℂ) = ENNReal.ofReal (S04.boundaryScale 2) • (P291.cr (hf d)).map fun x : ℝ => S04.compactify (S04.stripBoundary x) := by
    rw [e1, show S04.finiteVersion ((S04.stripLength 2 d.1).map S04.compactify) = ⟨_, hfin⟩ from dite_eq_left hfin]
    exact e2
  have h1 := H.2.1
  rw [e3, Measure.smul_apply, Measure.map_apply mb MeasurableSet.univ, preimage_univ, smul_eq_mul] at h1
  refine ⟨fun ht => ?_, h1⟩
  rw [ht] at h1
  have h2 := (ENNReal.ofReal_pos.2 hs).ne'
  by_cases h0 : ENNReal.ofReal (S04.boundaryScale 2) = 0
  · rw [h0, zero_mul] at h1; exact h2 h1.symm
  · rw [ENNReal.mul_top h0] at h1; exact ENNReal.ofReal_ne_top h1.symm

/-- **The value of the reader** in a chart ρ of one whole side, with a constant c added to the field. -/
theorem cut_value (h : InteriorCut 2 x side d e) (he : Function.Injective e) {s : ℝ} (hs : 0 < s) (H : CircleLength d.2.2 s)
    (N : P291.Nice (hf d)) {ρ : ℂ → ℂ} (cρ : Conf ρ hWin ⊤) (hρ : (fun z => pt (ρ z)) '' points hWin = sideDomain x.2.1 side)
    {V : Window} (hVW : V ≤ hWin) (hV : FlatEdge V univ) (c : ℝ) :
    ENNReal.ofReal (S04.boundaryScale 2) * total V (chg 2 V ρ (shift (ST2.localField 2 x.1.1) c)) = ENNReal.ofReal (Real.exp c * s) := by
  have hq : ST2.QGamma 2 = 2 := by norm_num [ST2.QGamma]
  have hLF : LF x.1.1 (Homeomorph.refl ST2.Sphere) = ST2.localField 2 x.1.1 := by
    unfold LF; rw [P65.recoordinate_id, hq]
  obtain ⟨κ, c1, h2, h3⟩ := cut_chart' h P46.isMobius_id cρ fun z hz => hρ ▸ ⟨z, hz, rfl⟩
  rw [hLF] at h3
  have cψ : Conf (S04.uncayley ∘ κ) hWin hWin := P189.conf_uncayley.comp c1
  have hψ : ConfOnto (S04.uncayley ∘ κ) hWin hWin := by
    refine ⟨cψ.diff, fun z hz => cψ.maps hz, cψ.inj, fun w hw => ?_⟩
    have hv := P189.conf_cayley.maps hw
    rw [P189.points_disk] at hv
    have h4 : closureExtension e (S04.cayley w) ∈ (fun z => pt (ρ z)) '' points hWin := by
      rw [hρ, ← cut_inner' h]; exact ⟨_, hv, rfl⟩
    obtain ⟨z, hz, h5⟩ := h4
    have h6 : closureExtension e (κ z) = closureExtension e (S04.cayley w) := (h2 z hz).trans h5
    have h7 := c1.maps hz
    rw [P189.points_disk] at h7
    have h8 := ext_inj' he (Metric.ball_subset_closedBall h7) (Metric.ball_subset_closedBall hv) h6
    refine ⟨z, hz, ?_⟩
    change S04.uncayley (κ z) = w
    rw [h8]
    exact QuantumZipper.CA.cayleyInv_cayley (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (le_of_lt hw))
  have e1 : chg 2 hWin ρ (ST2.localField 2 x.1.1) = chg 2 hWin (S04.uncayley ∘ κ) (hf d) := by
    rw [h3, ← hf_eq', chg_comp 2 P189.conf_cayley cψ]
    refine S03S2.chg_congr' 2 (fun z hz => ?_) _
    exact (P189.cayley_uncayley (c1.maps hz)).symm
  obtain ⟨hfin, htot⟩ := disk_total hs h.choose_spec.choose_spec.2.2.2.2.2.2.1 H
  have e2 : chg 2 V ρ (shift (ST2.localField 2 x.1.1) c) = restrictField V (chg 2 hWin (S04.uncayley ∘ κ) (shift (hf d) c)) := by
    rw [← chg_sub hVW cρ, P65.chg_shift 2 cρ, e1, P65.chg_shift 2 cψ]
  have e3 : P291.cr (shift (hf d) c) univ = ENNReal.ofReal (Real.exp c) * P291.cr (hf d) univ := by
    rw [P291.cr_shift, Measure.smul_apply, smul_eq_mul]
  rw [e2, total_chart hVW hV (N.shift c) (by rw [e3]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hψ, e3,
    mul_left_comm, htot, ← ENNReal.ofReal_mul (Real.exp_pos c).le]

end Disk

/-! ## Good loops -/

/-- Loop and sphere come from a cut into two disks with regular fields. -/
def Cuts (q : ST2.State × ST3.Loop) : Prop := ∃ (b : Bool) (p : QuantumPair) (e : Bool → SphereClosureMap),
  ActualPair 2 (q.1,q.2,b) p e ∧ S09.ProperPair p ∧ P291.Nice (hf p.2.1.1) ∧ P291.Nice (hf p.2.1.2)

theorem Cuts.value {s : ST2.State} {η : ST3.Loop} (h : Cuts (s,η)) {ρ : ℂ → ℂ} (cρ : Conf ρ hWin ⊤)
    (hρ : (fun z => pt (ρ z)) '' points hWin = sideDomain η false) {V : Window} (hVW : V ≤ hWin) (hV : FlatEdge V univ) (c : ℝ) :
    0 < S09.intrinsicLength s η ∧
    ENNReal.ofReal (S04.boundaryScale 2) * total V (chg 2 V ρ (shift (ST2.localField 2 s.1) c)) =
      ENNReal.ofReal (Real.exp c * S09.intrinsicLength s η) := by
  obtain ⟨b, p, e, h1, h2, n1, n2⟩ := h
  rw [P189.intrinsicLength_eq P192.intrinsic_version_closed _ _ _ _ _ h1 h2]
  obtain ⟨a1, -, -, -, -, a2, a3, i1, i2, l1, l2, -⟩ := h1
  refine ⟨a1, ?_⟩
  cases b
  · exact cut_value a2 i1 a1 l1 n1 cρ hρ hVW hV c
  · exact cut_value a3 i2 a1 l2 n2 cρ hρ hVW hV c

/-- A property of almost every marked loop holds for all loops (step of `P189.all_loops`). -/
theorem loops_all {G : ST2.State × ST3.Loop → Prop}
    (h : ∀ᵐ x ∂decoratedLoopPalm (ST2.Pcrit : Measure ST2.State) (ST3.cle4Law : Measure ST3.LoopCollection), G (P189.forget x)) :
    ∀ᵐ x ∂P701.sphereLoops, ∀ i : ST3.Occurrence x.2, G (x.1, ST3.occurrenceLoop i) := by
  unfold decoratedLoopPalm at h
  unfold P701.sphereLoops
  filter_upwards [Measure.ae_ae_of_ae_bind P170.decorated_measurable.aemeasurable h] with x hx
  have m : Measurable (fun y : ST3.Loop × Bool => (x.1, x.2, y.1, y.2)) := by fun_prop
  have h2 := Measure.ae_ae_of_ae_prod (ae_of_ae_map m.aemeasurable hx)
  refine (P189.ae_counting (p := fun η => G (x.1, η))).1 (h2.mono fun η hη => ?_)
  obtain ⟨b, hb⟩ := hη.exists
  exact hb

/-- Almost every sphere cuts along all its loops. -/
theorem all_cuts (h9 : CriticalFK.S08.P5_9) : ∀ᵐ T ∂P701.sphereLoops, ∀ i : ST3.Occurrence T.2, Cuts (T.1,ST3.occurrenceLoop i) := by
  obtain ⟨J, j1, j2, j3, j4, j5⟩ := h9.1
  obtain ⟨sq, q2⟩ := P189.pair_facts P192.intrinsic_version_closed
  have j2' : J.map (fun r => (r.2.1, r.2.2.2)) = (quantumPairLaw 2 criticalPalmConstant).prod
      (Measure.pi fun _ : Bool => (ST3.nestedDiskLaw 1 zero_lt_one : Measure ST3.LoopCollection)) := j2
  have sJ : SigmaFinite J := SigmaFinite.of_map _ j5 (by rw [j2']; infer_instance)
  have good : ∀ᵐ r ∂J, S09.ProperPair r.2.1 ∧ P291.Nice (hf r.2.1.2.1.1) ∧ P291.Nice (hf r.2.1.2.1.2) := by
    refine ae_of_ae_map (p := fun q : QuantumPair × (Bool → ST3.LoopCollection) =>
      S09.ProperPair q.1 ∧ P291.Nice (hf q.1.2.1.1) ∧ P291.Nice (hf q.1.2.1.2)) j5 ?_
    rw [j2']; exact Measure.quasiMeasurePreserving_fst.ae (q2.and pair_nice)
  have := P189.record_standard
  have := P189.state_standard
  have : PolishSpace ST3.Loop := ST3.loop_polish
  have hc : ∀ᵐ r ∂J, Cuts (P189.forget r.1) := by
    filter_upwards [j3, good] with r hr hp
    exact ⟨_, _, _, hr.1, hp⟩
  rcases isEmpty_or_nonempty CutRecord with hE | hN
  · have h0 : J = 0 := Measure.eq_zero_of_isEmpty J
    rw [h0, Measure.map_zero] at j1
    have h : ∀ᵐ x ∂decoratedLoopPalm (ST2.Pcrit : Measure ST2.State) (ST3.cle4Law : Measure ST3.LoopCollection),
        Cuts (P189.forget x) := by
      have j1' : 0 = decoratedLoopPalm (ST2.Pcrit : Measure ST2.State) (ST3.cle4Law : Measure ST3.LoopCollection) := j1
      rw [← j1']; simp
    exact loops_all h
  · have h1 := Lib.N22_1.ae_map_pred_source_sigmaFinite (P := J) (f := fun r : CutRecord => P189.forget r.1)
      (P189.measurable_forget.comp measurable_fst) hc
    have e : J.map (fun r : CutRecord => P189.forget r.1) = (decoratedLoopPalm (ST2.Pcrit : Measure ST2.State)
        (ST3.cle4Law : Measure ST3.LoopCollection)).map P189.forget := by
      rw [← show J.map Prod.fst = decoratedLoopPalm _ _ from j1, Measure.map_map P189.measurable_forget measurable_fst]; rfl
    rw [e] at h1
    exact loops_all (ae_of_ae_map P189.measurable_forget.aemeasurable h1)

end CriticalFK.P1818
#print axioms CriticalFK.P1818.all_cuts
#print axioms CriticalFK.P1818.Cuts.value
