import CriticalFK.P766JP858Gap
import CriticalFK.P766JArc
import CriticalFK.P469Perimeter

/-! P766: **at a stable time of the path the boundary measure of the remaining disk is good, and its total is the total of the path.** From the law at this
time (`UptoLaw`), as canonical tests see the field of the remaining disk, hence its total boundary length, but not the place of the root. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal BoundedContinuousFunction Classical
namespace CriticalFK.P766.J.P858
open CriticalFK.P470
open S05 S07 S11 S44 P470
open P104 (cn ctest model jInt)
open P100 (state)
open LQGMetric (CoordJ pairJ pairJInv)

/-- The past sees whether the value of the path at the time lies in `A`. -/
def seen (A : Set Split) : Set (ℝ≥0 × (ℝ≥0 → Split)) := {x | ∀ᶠ n : ℕ in atTop, x.2 (n : ℝ≥0) ∈ A}

theorem measurable_seen {A : Set Split} (hA : MeasurableSet A) : MeasurableSet (seen A) := by
  have e : seen A = ⋃ N : ℕ, ⋂ n : ℕ, ⋂ _ : N ≤ n, {x : ℝ≥0 × (ℝ≥0 → Split) | x.2 (n : ℝ≥0) ∈ A} := by
    ext x; simp [seen, eventually_atTop]
  rw [e]
  exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ((measurable_pi_apply (n : ℝ≥0)).comp measurable_snd) hA

theorem mem_seen {A : Set Split} {T : LengthPath → ℝ≥0∞} {v : LengthPath} : see T v ∈ seen A ↔ v.val (tm T v) ∈ A := by
  obtain ⟨N, hN⟩ := exists_nat_ge (tm T v)
  have h : ∀ n : ℕ, N ≤ n → (see T v).2 (n : ℝ≥0) = v.val (tm T v) := fun n hn => by
    show v.val (min _ _) = _
    rw [min_eq_right (hN.trans (by exact_mod_cast hn))]
  refine ⟨fun k => ?_, fun k => ?_⟩
  · obtain ⟨M, hM⟩ := eventually_atTop.1 k
    have := hM (max M N) (le_max_left _ _)
    rwa [h _ (le_max_right _ _)] at this
  · exact eventually_atTop.2 ⟨N, fun n hn => by rw [h n hn]; exact k⟩

/-- `1` if the total boundary length lies in `B`. -/
def mF (B : Set ℝ≥0∞) (d : MarkedD) : ℝ≥0∞ := B.indicator 1 (P469.boundaryMass d.1)

theorem mF_meas {B : Set ℝ≥0∞} (hB : MeasurableSet B) : Measurable (mF B) :=
  (measurable_one.indicator hB).comp (P91.measurable_mass.comp measurable_fst.fst.snd.snd)

theorem mF_inv (B : Set ℝ≥0∞) : MarkInvariant 2 (mF B) := by
  intro d d' f h1 h2 h3 h4 h5 h6 h7
  unfold mF
  congr 1
  refine P469.boundaryMass_invariant 2 _ _ f h1 h2 h3 h4 ?_ h6 h7
  unfold markedSurface Srf.pull at h5
  unfold rootSurface Srf.pull
  rw [Srf.mk.injEq] at h5 ⊢
  exact ⟨h5.1, h5.2.1, funext fun _ => congrFun h5.2.2 0⟩

/-- The model disk has the total of the remaining disk. -/
theorem Nice.mass {e : E} (H : Nice e) {t : ℝ≥0} (ht : Survives e t) (hf : Fine (pairJInv hWin (P104.rd 2 e t))) (z : Split) (B : Set ℝ≥0∞) :
    ∃ m : MarkedD, remSplit e t = ownSplit m ∧ FineD m.1.1 ∧ mF B (model 2 (pairJInv hWin (P104.rd 2 e t), z)) = B.indicator 1 (P469.boundaryMass m.1) := by
  obtain ⟨h, d, g, G, hfi, rfl⟩ := H
  have R := G.raw hfi
  set s := completeAt 2 d g t with hsdef
  obtain ⟨m1, -, -, m4, m5⟩ := P229.state_marks R.marks R.fin.gen s
  have hd : (state 2 d g s).1.1 = S04.diskState 2 (chg 2 quantumStrip (componentChart (targetComponent d g s) ∘ S04.compactify) (S05.unitField 2 d.1.1)) := rfl
  have ec : cn 2 (state 2 d g s) = P104.canonD 2 (state 2 d g s) := by unfold P104.cn P104.canonD; rw [P104.mk1_eq m1]
  rw [rd_run ht, LQGMetric.pairJInv_pairJ, ec] at hf ⊢
  obtain ⟨A, k1, -⟩ := P104.canon_moved hd m1
  have hfine := (fine_moved A _).1 (k1 ▸ hf)
  refine ⟨state 2 d g s, ?_, hfine, ?_⟩
  · rw [rem_run ht]; unfold gs; exact ite_eq_left (show FineD (state 2 d g s).1.1 from hfine)
  · have h1 := (rep hd hfine m4 m1 m5 (z := ownSplit (state 2 d g s)) rfl (add_sub_cancel _ _).symm).2 (mF B) (mF_inv B)
    exact h1.symm

theorem total_own (m : MarkedD) : total (ownSplit m) = (P469.boundaryMass m.1).toReal := add_sub_cancel _ _

/-- The total of almost every disk of the kernel. -/
theorem jInt_mass {z : Split} (hz : z ∈ F04.positiveQuadrant) {B : Set ℝ≥0∞} (hB : ENNReal.ofReal (total z) ∉ B) : jInt 2 (mF B) z = 0 := by
  unfold P104.jInt
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [P472.J_split hz] with d hd
  have h1 : total (P472.sp d) = total z := by rw [hd.2]
  have h2 : (P469.boundaryMass d.1).toReal = total z := (add_sub_cancel _ _).symm.trans h1
  have h3 : P469.boundaryMass d.1 = ENNReal.ofReal (total z) := by
    rw [← h2]; exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  show B.indicator 1 _ = 0
  rw [h3]; exact indicator_of_notMem hB _

/-- **The total at a stable time.** -/
theorem total_at (H : Hyp) {z : ℝ × ℝ} (T₀ : Typ z) {T : LengthPath → ℝ≥0∞} (mT : Measurable T) (hO : StableO T) (hU : UptoLaw z T) :
    ∀ᵐ w ∂sL z, ∀ t : ℝ≥0, T (Ln w) = t → Survives (ex w) t →
      ∃ m : MarkedD, remSplit (ex w) t = ownSplit m ∧ FineD m.1.1 ∧ total (ownSplit m) = total ((Ln w).val t) := by
  have := J_prob T₀.pos
  have hfin : IsFiniteMeasure (sL z) := by show IsFiniteMeasure ((J 2 z).prod (levelLaw 0)); infer_instance
  have hN : ∀ᵐ w ∂sL z, Nice (ex w) := by
    filter_upwards [H.ae_smp T₀] with w S using ⟨_, _, _, S.good, S.dok.fine, rfl⟩
  have hX : AEMeasurable (fun w => ex w) (sL z) := P231.measurable_explore.comp_aemeasurable T₀.meas
  let f : ℝ≥0 × (ℝ≥0 → Split) → Fin 0 → ℝ≥0 × Bool := fun _ i => i.elim0
  let G : Fin 0 → S05.D → ℝ≥0∞ := fun i => i.elim0
  have key : ∀ (A : Set Split) (_ : MeasurableSet A) (B : Set ℝ≥0∞) (_ : MeasurableSet B) (_ : ∀ x ∈ A, ENNReal.ofReal (total x) ∉ B),
      ∀ᵐ w ∂sL z, ∀ t : ℝ≥0, T (Ln w) = t → Survives (ex w) t → (Ln w).val t ∈ A →
        ∃ m : MarkedD, remSplit (ex w) t = ownSplit m ∧ FineD m.1.1 ∧ P469.boundaryMass m.1 ∉ B := by
    intro A hA B hB hAB
    obtain ⟨a1, a2⟩ := kern (n := 0) (μ := sL z) (X := fun w => ex w) hX hN mT hO
      (fun n t h1 h2 Φ => (hU n t h1 h2 Φ).trans (t.swap H T₀ h2 ((measurable_jInt Φ).comp (measurable_at mT)))) (measurable_seen hA) (f := f) measurable_const (G := G)
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (mF_meas hB) (mF_inv B)
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, ne_eq, one_ne_zero, not_false_eq_true, forall_const] at a1 a2
    have hL : AEMeasurable (fun w => Ln w) (sL z) := P114.measurable_lengths.comp_aemeasurable hX
    have hC : NullMeasurableSet ((fun w => (ex w).lengths) ⁻¹' Bs T (seen A) f) (sL z) :=
      hL.nullMeasurableSet_preimage (measurable_Bs mT (measurable_seen hA) measurable_const)
    have e0 : ∫⁻ w in (fun w => (ex w).lengths) ⁻¹' Bs T (seen A) f, jInt 2 (mF B) ((ex w).lengths.val (tm T (ex w).lengths)) ∂sL z = 0 := by
      refine (lintegral_congr_ae ((ae_restrict_iff'₀ hC).2 (ae_of_all _ fun w hw => ?_))).trans lintegral_zero
      exact jInt_mass hw.2.2.1 (hAB _ (mem_seen.1 hw.2.1))
    rw [e0] at a2
    have hm : AEMeasurable (fun w => mF B (model 2 (pairJInv hWin (P104.rd 2 (ex w) (tm T (ex w).lengths)), (ex w).lengths.val (tm T (ex w).lengths))))
        ((sL z).restrict ((fun w => (ex w).lengths) ⁻¹' Bs T (seen A) f)) := by
      have r1 := aem_rd (μ := (sL z).restrict ((fun w => (ex w).lengths) ⁻¹' Bs T (seen A) f)) hX.restrict (ae_restrict_of_ae hN) mT
        ((ae_restrict_iff'₀ hC).2 (hN.mono fun w a h => a.alive h.2.2.1))
      exact ((mF_meas hB).comp measurable_model).comp_aemeasurable
        (((LQGMetric.measurable_pairJInv hWin).comp_aemeasurable r1).prodMk ((measurable_at mT).comp_aemeasurable hL).restrict)
    have a3 := (lintegral_eq_zero_iff' hm).1 a2
    filter_upwards [(ae_restrict_iff'₀ hC).1 a1, (ae_restrict_iff'₀ hC).1 a3, hN] with w b1 b2 b3 t ht hs hv
    have e1 : tm T (Ln w) = t := by unfold tm; rw [ht, ENNReal.toNNReal_coe]
    have hw : w ∈ (fun w => (ex w).lengths) ⁻¹' Bs T (seen A) f := by
      refine ⟨by rw [ht]; exact ENNReal.coe_lt_top, mem_seen.2 (by rw [e1]; exact hv), by rw [e1]; exact b3.pos hs, fun i => i.elim0, fun i => i.elim0⟩
    have c1 := b1 hw
    have c2 := b2 hw
    rw [show tm T (ex w).lengths = t from e1] at c1 c2
    obtain ⟨m, m1, m2, m3⟩ := b3.mass hs c1 ((ex w).lengths.val t) B
    refine ⟨m, m1, m2, fun hB' => ?_⟩
    have c3 : mF B (model 2 (pairJInv hWin (P104.rd 2 (ex w) t), (ex w).lengths.val t)) = 0 := c2
    rw [m3, indicator_of_mem hB'] at c3
    exact one_ne_zero c3
  have mt' : Measurable fun x : Split => total x := measurable_fst.add measurable_snd
  have k0 := key univ MeasurableSet.univ ∅ MeasurableSet.empty (fun _ _ h => h)
  have k1 : ∀ᵐ w ∂sL z, ∀ q : ℚ, ∀ t : ℝ≥0, T (Ln w) = t → Survives (ex w) t → (Ln w).val t ∈ {x : Split | total x ≤ q} →
        ∃ m : MarkedD, remSplit (ex w) t = ownSplit m ∧ FineD m.1.1 ∧ P469.boundaryMass m.1 ∉ Ioi (ENNReal.ofReal q) :=
    ae_all_iff.2 fun q => key _ (measurableSet_le mt' measurable_const) _ measurableSet_Ioi fun x hx h =>
      absurd (ENNReal.ofReal_le_ofReal (show total x ≤ q from hx)) (not_le.2 h)
  have k2 : ∀ᵐ w ∂sL z, ∀ q : ℚ, ∀ t : ℝ≥0, T (Ln w) = t → Survives (ex w) t → (Ln w).val t ∈ {x : Split | (q : ℝ) ≤ total x} →
        ∃ m : MarkedD, remSplit (ex w) t = ownSplit m ∧ FineD m.1.1 ∧ P469.boundaryMass m.1 ∉ Iio (ENNReal.ofReal q) :=
    ae_all_iff.2 fun q => key _ (measurableSet_le measurable_const mt') _ measurableSet_Iio fun x hx h =>
      absurd (ENNReal.ofReal_le_ofReal (show (q : ℝ) ≤ total x from hx)) (not_le.2 h)
  filter_upwards [k0, k1, k2, hN] with w b0 b1 b2 b3 t ht hs
  obtain ⟨m, m1, m2, -⟩ := b0 t ht hs (mem_univ _)
  have hp := b3.pos hs
  have hp' : 0 < total ((Ln w).val t) := add_pos hp.1 hp.2
  refine ⟨m, m1, m2, le_antisymm ?_ ?_⟩
  · refine le_of_forall_lt_rat_imp_le fun q hq => ?_
    obtain ⟨m', m1', -, m3⟩ := b1 q t ht hs hq.le
    rw [← m1, m1', total_own]
    exact ENNReal.toReal_le_of_le_ofReal (hp'.trans hq).le (not_lt.1 m3)
  · refine le_of_forall_rat_lt_imp_le fun q hq => ?_
    obtain ⟨m', m1', -, m3⟩ := b2 q t ht hs hq.le
    rw [← m1, m1', total_own]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 (not_lt.1 m3)

end CriticalFK.P766.J.P858
