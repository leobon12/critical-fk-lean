import CriticalFK.P469BankRead
import MoT.S13S1A
import MoT.S16C5B
import Mathlib.MeasureTheory.Measure.Interval

/-! Endpoint values of the bank readings, by closedness of the clock graph. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S41 S44 MoT.S13V

theorem bank_Iic (h : HField) (s : Side) (r : ℝ) :
    bank 2 h s (Iic r) = bank 2 h s (Ioc 0 r) := by
  apply measure_congr
  filter_upwards [P291.bank_pos h s] with y hy
  exact propext ⟨fun h => ⟨hy, h⟩, fun h => h.2⟩

theorem bank_Iic_zero (h : HField) (s : Side) : bank 2 h s (Iic 0) = 0 := by
  rw [bank_Iic, Ioc_self, measure_empty]

theorem bank_read_zero {h : HField} {s : Side} (hf : len 2 s h < ⊤) :
    Tendsto (fun r => (bank 2 h s (Ioc 0 r)).toReal) (𝓝[>] 0) (𝓝 0) := by
  have he : (⋂ r > (0 : ℝ), Iic r) = Iic 0 := by
    ext y
    simp only [mem_iInter, mem_Iic]
    constructor
    · intro H
      by_contra! hy
      obtain ⟨r, hr, hry⟩ := exists_between hy
      exact hry.not_ge (H r hr)
    · exact fun H r hr => H.trans hr.le
  have ht := tendsto_measure_biInter_gt (μ := bank 2 h s) (s := fun r : ℝ => Iic r)
    (fun _ _ => nullMeasurableSet_Iic) (fun _ _ _ hab => Iic_subset_Iic.2 hab)
    ⟨1, zero_lt_one, (bank_finite hf _).ne⟩
  rw [he, bank_Iic_zero] at ht
  simpa only [Function.comp_def, bank_Iic, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht

theorem bank_read_top {h : HField} {s : Side} (hf : len 2 s h < ⊤) :
    Tendsto (fun r => (bank 2 h s (Ioc 0 r)).toReal) atTop (𝓝 (len 2 s h).toReal) := by
  have ht := tendsto_measure_Iic_atTop (bank 2 h s)
  rw [← P291.len_bank] at ht
  simpa only [Function.comp_def, bank_Iic] using (ENNReal.tendsto_toReal hf.ne).comp ht

theorem piece_chart_closed {p : Cut} {d : CutData} {s : Side}
    (hd : MoT.S13M.Lists 2 p.raw s d) {k : ℕ} (hk : (d.out k).isSome) :
    ContinuousOn (d.piece k).F (closure half) ∧
      MapsTo (d.piece k).F (closure half) (closure half) := by
  obtain ⟨l, h, c, he, hp, -⟩ := hd.entry hk
  refine ⟨(hp.2 s).1.1.2, ?_⟩
  intro z hz
  apply closure_mono (fun w hw => (Lib.SphereTopology.isComp_subset hp.1 hw).1)
  exact MoT.S13S1.Push.chart_closure (hp.2 s).1 hz

theorem piece_chart_comp {v w : Node} {s t : Side} {c : Curve} {k : ℕ}
    (hv : ContinuousOn v.chart (closure half) ∧ MapsTo v.chart (closure half) (closure half))
    (hd : (cutList s t v.duo c).Of 2 half (walls (sideOf s)) (Cut.raw (v.duo.1, c)))
    (hw : v.piece s t c k = some w) :
    ContinuousOn w.chart (closure half) ∧ MapsTo w.chart (closure half) (closure half) := by
  have hk := piece_some_iff.1 (show (v.piece s t c k).isSome by simp [hw])
  have hC := piece_chart_closed hd hk
  unfold Node.piece at hw
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.1 hw
  exact ⟨hv.1.comp hC.1 hC.2, hv.2.comp hC.2⟩

theorem bead_chart_closed {x : Duo} {s : Side}
    (hG : ∀ t σ v, bead t x σ = some v → GoodNode t σ.length v) :
    ∀ σ v, bead s x σ = some v →
      ContinuousOn v.chart (closure half) ∧ MapsTo v.chart (closure half) (closure half) := by
  intro σ
  induction σ with
  | nil =>
    intro v hv
    have he : v = ⟨0, x, id⟩ := Option.some.inj hv.symm
    rw [he]
    exact ⟨continuousOn_id, mapsTo_id _⟩
  | cons k σ ih =>
    intro w hw
    cases hb : bead s x σ with
    | none => simp [bead, hb] at hw
    | some v =>
      have hv := ih v hb
      have hg := hG s σ v hb
      have hd : (cutList (if σ = [] then s else s.opp) s.opp v.duo
          (nodeLine s σ.length v.duo.2)).Of 2 half
          (walls (sideOf (if σ = [] then s else s.opp)))
          (Cut.raw (v.duo.1, nodeLine s σ.length v.duo.2)) := by
        apply (cutList_spec _).1
        split_ifs with hσ
        · exact hg.old
        · exact hg.trunk (by simpa using hσ)
      exact piece_chart_comp hv hd (by simpa [bead, hb] using hw)

/-- The graph of a continuous clock along a compact curve is closed. -/
theorem closed_clock_graph {c : Curve} {C : ℝ → ℝ}
    (hC : ContinuousOn C (Icc 0 1)) :
    IsClosed ((fun t => (c.run t, C t)) '' Icc (0 : ℝ) 1) :=
  (isCompact_Icc.image_of_continuousOn ((Lib.N1_2.continuousOn_run c).prodMk hC)).isClosed

theorem bankReading_ends {s : Side} {x : Duo} {σ : List ℕ} {v : Node}
    (hR : BankReading s x σ v)
    (hV : ContinuousOn v.chart (closure half))
    (hC : ContinuousOn (seamClock (initialList s x) s) (Icc 0 1))
    (hf : len 2 s.opp v.duo.1 < ⊤) :
    (∃ t ∈ Icc (0 : ℝ) 1, (line x.2).run t = v.chart (pt 0) ∧
      seamClock (initialList s x) s t = (nestLens s x).start σ) ∧
    (∃ t ∈ Icc (0 : ℝ) 1, (line x.2).run t = v.chart pole ∧
      seamClock (initialList s x) s t =
        (nestLens s x).start σ + (len 2 s.opp v.duo.1).toReal) := by
  have hclosed := closed_clock_graph (c := line x.2) hC
  have hmem : ∀ r > (0 : ℝ),
      (v.chart (realPt (s.opp.sign * r)),
        (nestLens s x).start σ + (bank 2 v.duo.1 s.opp (Ioc 0 r)).toReal) ∈
        (fun t => ((line x.2).run t, seamClock (initialList s x) s t)) '' Icc 0 1 := by
    intro r hr
    obtain ⟨t, ht, he, he'⟩ := hR r hr
    exact ⟨t, ht, Prod.ext he he'⟩
  constructor
  · have ht := ((hV _ MoT.S16C5.zero_mem).tendsto.comp (MoT.S16C5.bank_zero s.opp)).prodMk_nhds
      ((show Tendsto (fun _ : ℝ => (nestLens s x).start σ) (𝓝[>] 0)
        (𝓝 ((nestLens s x).start σ)) from tendsto_const_nhds).add (bank_read_zero hf))
    simp only [add_zero] at ht
    obtain ⟨t, ht, he⟩ := hclosed.mem_of_tendsto ht
      (by filter_upwards [self_mem_nhdsWithin] with r hr using hmem r hr)
    exact ⟨t, ht, (Prod.mk.inj he).1, (Prod.mk.inj he).2⟩
  · have ht := ((hV _ MoT.S16C5.pole_mem).tendsto.comp (MoT.S16C5.bank_top s.opp)).prodMk_nhds
      ((show Tendsto (fun _ : ℝ => (nestLens s x).start σ) atTop
        (𝓝 ((nestLens s x).start σ)) from tendsto_const_nhds).add (bank_read_top hf))
    obtain ⟨t, ht, he⟩ := hclosed.mem_of_tendsto ht
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr using hmem r hr)
    exact ⟨t, ht, (Prod.mk.inj he).1, (Prod.mk.inj he).2⟩

end CriticalFK.P469

#print axioms CriticalFK.P469.bead_chart_closed
#print axioms CriticalFK.P469.bankReading_ends
