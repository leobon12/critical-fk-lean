import CriticalFK.P472Quant
import CriticalFK.P475Repair

/-! P472, part 17c: **the length path has the raw split at the time zero and at every cut**, for random splits. For one split this is the marked
law; the identity is read from the Borel clock and the Borel splits at almost every later time, so the exceptional set is a null set of the
mixture too. `lengthReadout_two` is the only place where the text of `S05.lengthReadout` is used. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P472
open S05 S44 S07
open P112 (Marks)
open P106 (Gen Vd ct)
open P114 (Same kf stq)

variable {h : HField} {d : MarkedD} {g : Geometry}

/-- **The length path at the critical value**. -/
theorem lengthReadout_two (H : ∃ t, (lengthReadout 2 d g).val t ≠ 0) : lengthReadout 2 d g = P475.pathReadout 2 d g :=
  (P475.pathReadout_of_ne H).symm

/-- The length path has the raw splits at almost every time. -/
theorem path_ae (H : ∃ t, (lengthReadout 2 d g).val t ≠ 0) :
    ∀ᵐ t : ℝ, 0 < t → (lengthReadout 2 d g).val t.toNNReal = P475.rawSplit 2 d g t.toNNReal := by
  have e := lengthReadout_two H
  by_cases K : ∃ z : LengthPath, ∀ᵐ t : ℝ, 0 < t → z.val t.toNNReal = P475.rawSplit 2 d g t.toNNReal
  · obtain ⟨z, hz⟩ := K
    rw [e, P475.pathReadout_of hz]; exact hz
  · obtain ⟨t, ht⟩ := H
    refine absurd ?_ ht
    rw [e]; unfold P475.pathReadout; rw [dite_eq_right K]; rfl

/-! ### Borel versions of the duration and of the completed time -/

def Dm (p : CutSample) : ℝ≥0∞ := ⨆ n : ℕ, ENNReal.ofReal (Qm (p, (n : ℝ≥0)))

def Cm (p : CutSample × ℝ≥0) : ℝ≥0 := (⨅ q : ℚ≥0, if (p.2 : ℝ) < Qm (p.1, (q : ℝ≥0)) then ((q : ℝ≥0) : ℝ≥0∞) else ⊤).toNNReal

theorem Dm_meas : Measurable Dm := by
  refine Measurable.iSup fun n => ?_
  have h1 : Measurable fun p : CutSample => (p, (n : ℝ≥0)) := measurable_id.prodMk measurable_const
  exact (Measurable.comp (g := Qm) (f := fun p : CutSample => (p, (n : ℝ≥0))) Qm_meas h1).ennreal_ofReal

theorem Cm_meas : Measurable Cm := by
  refine (Measurable.iInf fun q => ?_).ennreal_toNNReal
  have h1 : Measurable fun p : CutSample × ℝ≥0 => (p.1, (q : ℝ≥0)) := measurable_fst.prodMk measurable_const
  have h2 : Measurable fun p : CutSample × ℝ≥0 => Qm (p.1, (q : ℝ≥0)) :=
    Measurable.comp (g := Qm) (f := fun p : CutSample × ℝ≥0 => (p.1, (q : ℝ≥0))) Qm_meas h1
  exact Measurable.ite (measurableSet_lt measurable_snd.coe_nnreal_real h2) measurable_const measurable_const

theorem Smp.dur_eq (S : Smp h d g) (hQ : ∀ s, quantumClock 2 d g s = Qm ((d, g), s)) : duration 2 d g = Dm (d, g) := by
  unfold duration Dm
  simp only [← hQ]
  refine le_antisymm (iSup_le fun s => ?_) (iSup_le fun n => le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (quantumClock 2 d g s)) n)
  obtain ⟨n, hn⟩ := exists_nat_ge s
  exact (ENNReal.ofReal_le_ofReal (S.mono hn)).trans (le_iSup (fun n : ℕ => ENNReal.ofReal (quantumClock 2 d g n)) n)

theorem Smp.comp_eq (S : Smp h d g) (hQ : ∀ s, quantumClock 2 d g s = Qm ((d, g), s)) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < duration 2 d g) :
    completeAt 2 d g t = Cm ((d, g), t) := by
  have hne : {s | (t : ℝ) < quantumClock 2 d g s}.Nonempty := by
    obtain ⟨s, hs⟩ := lt_iSup_iff.1 (show (t : ℝ≥0∞) < ⨆ s, ENNReal.ofReal (quantumClock 2 d g s) from ht)
    refine ⟨s, ?_⟩
    have := ENNReal.coe_lt_coe.1 (show (t : ℝ≥0∞) < ((quantumClock 2 d g s).toNNReal : ℝ≥0∞) from hs)
    exact (NNReal.coe_lt_coe.2 this).trans_eq (S.coe s)
  have e : (completeAt 2 d g t : ℝ≥0∞) = ⨅ q : ℚ≥0, if (t : ℝ) < Qm ((d, g), (q : ℝ≥0)) then ((q : ℝ≥0) : ℝ≥0∞) else ⊤ := by
    refine le_antisymm (le_iInf fun q => ?_) (le_of_forall_gt fun c hc => ?_)
    · split_ifs with hq
      · rw [← hQ] at hq
        exact ENNReal.coe_le_coe.2 (csInf_le (OrderBot.bddBelow _) hq)
      · exact le_top
    · obtain ⟨s, hs, hsc⟩ : ∃ s, (t : ℝ) < quantumClock 2 d g s ∧ (s : ℝ≥0∞) < c := by
        obtain ⟨c', h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
        obtain ⟨s, hs, h3⟩ := exists_lt_of_csInf_lt hne (ENNReal.coe_lt_coe.1 h1)
        exact ⟨s, hs, (ENNReal.coe_lt_coe.2 h3).trans h2⟩
      obtain ⟨c', h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hsc
      obtain ⟨q, h3, h4⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 h1))
      have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast (s.coe_nonneg.trans h3.le)
      obtain ⟨Q, hQ'⟩ : ∃ Q : ℚ≥0, (Q : ℚ) = q := ⟨⟨q, hq0⟩, rfl⟩
      have e1 : ((Q : ℝ≥0) : ℝ) = (q : ℝ) := by
        rw [← hQ', ← NNReal.coe_toRealHom, map_nnratCast NNReal.toRealHom Q]
        exact (Rat.cast_nnratCast (K := ℝ) Q).symm
      refine (iInf_le _ Q).trans_lt ?_
      have h5 : s ≤ (Q : ℝ≥0) := NNReal.coe_le_coe.1 (by rw [e1]; exact h3.le)
      rw [ite_eq_left (by rw [← hQ]; exact hs.trans_le (S.mono h5))]
      refine (ENNReal.coe_lt_coe.2 ?_).trans h2
      exact NNReal.coe_lt_coe.1 (by rw [e1]; exact h4)
  unfold Cm
  rw [← e, ENNReal.toNNReal_coe]

/-- The split at a quantum time. -/
def Rm (p : CutSample × ℝ≥0) : Split := Sp (Fs (p.1, Cm p))

theorem FCm_meas : Measurable fun p : CutSample × ℝ≥0 => Fs (p.1, Cm p) :=
  Measurable.comp (g := Fs) (f := fun p : CutSample × ℝ≥0 => (p.1, Cm p)) Fs_meas (measurable_fst.prodMk Cm_meas)

theorem Rm_meas : Measurable Rm := Measurable.comp (g := Sp) (f := fun p : CutSample × ℝ≥0 => Fs (p.1, Cm p)) Sp_meas FCm_meas

/-! ### The exceptional sets -/

def E1 : Set (CutSample × ℝ) := {q | 0 < q.2 ∧ (q.2.toNNReal : ℝ≥0∞) < Dm q.1 ∧ Fs (q.1, Cm (q.1, q.2.toNNReal)) ∉ GS}

theorem E1_meas : MeasurableSet E1 := by
  have h1 : Measurable fun q : CutSample × ℝ => (q.1, q.2.toNNReal) := measurable_fst.prodMk measurable_snd.real_toNNReal
  have h2 := Measurable.comp (g := fun p : CutSample × ℝ≥0 => Fs (p.1, Cm p)) (f := fun q : CutSample × ℝ => (q.1, q.2.toNNReal)) FCm_meas h1
  exact (measurableSet_lt measurable_const measurable_snd).inter
    ((measurableSet_lt measurable_snd.real_toNNReal.coe_nnreal_ennreal (Dm_meas.comp measurable_fst)).inter (h2 GS_meas).compl)

/-- The raw time of an index. -/
def To : Option ℕ → CutSample → ℝ≥0
  | none, _ => 0
  | some k, p => ct (rationalPoint k) p.2
def Vo : Option ℕ → Set CutSample
  | none => univ
  | some k => {p | Vd k p.2}

theorem To_meas (o : Option ℕ) : Measurable (To o) := by
  cases o with
  | none => exact measurable_const
  | some k => exact (P106.ct_meas _).comp measurable_snd
theorem Vo_meas (o : Option ℕ) : MeasurableSet (Vo o) := by
  cases o with
  | none => exact MeasurableSet.univ
  | some k => exact measurable_snd (P106.Vd_meas k)

def E2 (o : Option ℕ) (j : ℕ) : Set (CutSample × ℝ) :=
  {q | 1 / ((j : ℝ) + 1) < dist (Rm (q.1, (Qm (q.1, To o q.1)).toNNReal + q.2.toNNReal)) (Sp (Fs (q.1, To o q.1)))}

theorem E2_meas (o : Option ℕ) (j : ℕ) : MeasurableSet (E2 o j) := by
  have t1 : Measurable fun q : CutSample × ℝ => (q.1, To o q.1) := measurable_fst.prodMk ((To_meas o).comp measurable_fst)
  have t2 : Measurable fun q : CutSample × ℝ => (Qm (q.1, To o q.1)).toNNReal :=
    (Measurable.comp (g := Qm) (f := fun q : CutSample × ℝ => (q.1, To o q.1)) Qm_meas t1).real_toNNReal
  have t3 : Measurable fun q : CutSample × ℝ => (q.1, (Qm (q.1, To o q.1)).toNNReal + q.2.toNNReal) :=
    measurable_fst.prodMk (t2.add measurable_snd.real_toNNReal)
  have t4 := Measurable.comp (g := Rm) (f := fun q : CutSample × ℝ => (q.1, (Qm (q.1, To o q.1)).toNNReal + q.2.toNNReal)) Rm_meas t3
  have t5 := Measurable.comp (g := Sp) (f := fun q : CutSample × ℝ => Fs (q.1, To o q.1)) Sp_meas
    (Measurable.comp (g := Fs) (f := fun q : CutSample × ℝ => (q.1, To o q.1)) Fs_meas t1)
  exact measurableSet_lt measurable_const (t4.dist t5)

def bG : Set CutSample := {p | volume {t : ℝ | (p, t) ∈ E1} ≠ 0}
def bV (o : Option ℕ) : Set CutSample :=
  {p | p ∈ Vo o ∧ ∃ j : ℕ, ∀ m : ℕ, volume {t : ℝ | (p, t) ∈ E2 o j ∩ (univ ×ˢ Ioo (0 : ℝ) (1 / ((m : ℝ) + 1)))} ≠ 0}

theorem bG_meas : MeasurableSet bG := ((measurable_measure_prodMk_left E1_meas) (measurableSet_singleton 0)).compl
theorem bV_meas (o : Option ℕ) : MeasurableSet (bV o) := by
  have e : bV o = Vo o ∩ ⋃ j : ℕ, ⋂ m : ℕ, {p | volume {t : ℝ | (p, t) ∈ E2 o j ∩ (univ ×ˢ Ioo (0 : ℝ) (1 / ((m : ℝ) + 1)))} ≠ 0} := by
    ext p; simp only [bV, mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter]
  rw [e]
  refine (Vo_meas o).inter (MeasurableSet.iUnion fun j => MeasurableSet.iInter fun m => ?_)
  exact ((measurable_measure_prodMk_left ((E2_meas o j).inter (MeasurableSet.univ.prod measurableSet_Ioo))) (measurableSet_singleton 0)).compl

end CriticalFK.P472
