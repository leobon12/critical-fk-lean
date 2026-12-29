import CriticalFK.P2047Ends
import CriticalFK.P1772

/-! P2047, the window of a sweep along a run: `P1772.sweep_window` with the steps of the two ends (`Frame`). The proof is the one of `sweep_window`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2047
open I01 S08 P1153 P1159 P594 P560 P966 P1693 P1772

variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {t : S12.PrimaryInput} {m : MosaicMarks} {C : ChartCut c}

theorem sweep_frame (g : P1819.Track c P x t m) (h : Run c P x (fun _ => m) t C) (H : ∀ j, Placement (x j)) {i n y z}
    (hr : (mosaicRequests c.key.requests)[i]? = some (.sweep n y z)) :
    ∃ a v, ∃ s u : ℝ≥0, Frame (seqData P x t H) () a v (fun j => requestStep (x j) (P j) (mosaicRequests c.key.requests) m n y)
        (fun j => requestStep (x j) (P j) (mosaicRequests c.key.requests) m n z) s u ∧
      P873.Follows (seqData P x t H) () n a ∧
      C.1.2.1 (sweepRank (mosaicRequests c.key.requests) i) = (u : ℝ) - s ∧
      C.1.2.2 (sweepRank (mosaicRequests c.key.requests) i) = cutPath (path v) s u ∧
      ∀ᶠ j in atTop, requestStep (x j) (P j) (mosaicRequests c.key.requests) m n z ≤ (requestTrace (x j) a).length := by
  have F := g.fit H
  have hc : Adm (seqData P x t H) () m c.key.requests := .of_forall fun j => (h.real j).1
  obtain ⟨a, v, s, u, hv, hf, hs, ht⟩ := P1819.sweep_cuts F hc hr
  have g0 := F.base
  have hv : t a = .inr v := hv
  set f := fun j => requestStep (x j) (P j) (mosaicRequests c.key.requests) m n y with hfd
  set k := fun j => requestStep (x j) (P j) (mosaicRequests c.key.requests) m n z with hkd
  have hV : ∀ᶠ j in atTop, f j < k j ∧
      ((((mosaicTrace (x j) n).drop (f j)).take (k j - f j)).length = k j - f j) := hc.mono fun j hj => by
    have := hj.2.1 _ (P1311.piece_mem hr)
    exact ⟨this.2.2.2.2.2.1, this.2.2.2.2.2.2⟩
  have c1 : Tendsto (fun j => (finiteScales c (x j) (P j) m).2.1 (sweepRank (mosaicRequests c.key.requests) i)) atTop
      (𝓝 (C.1.2.1 (sweepRank (mosaicRequests c.key.requests) i))) := tendsto_pi_nhds.1 h.cut.fst_nhds.snd_nhds.fst_nhds _
  have c2 := word_tendsto h (sweepRank (mosaicRequests c.key.requests) i)
  have hT := P1153.T_atTop (p := seqData P x t H) g0.scale
  have e1 : C.1.2.1 (sweepRank (mosaicRequests c.key.requests) i) = (u : ℝ) - s := by
    refine tendsto_nhds_unique c1 (((ht.tendsto g0 hv).sub (hs.tendsto g0 hv)).congr' ?_)
    filter_upwards [hV] with j ⟨h4, _⟩
    rw [elapsed_eq (m := fun _ => m) hr j, Nat.cast_sub h4.le, sub_div]
    rfl
  have hsu : s < u := by
    obtain ⟨δ, hδ, hl⟩ := h.long
    have h1 : δ ≤ (u : ℝ) - s := by
      rw [← e1]
      exact ge_of_tendsto c1 (hl.mono fun j hj => hj.1 _ (sweepRank_lt hr rfl))
    rw [← NNReal.coe_lt_coe]; linarith
  have hlen : Tendsto (fun j => ((requestTrace (x j) a).length : ℝ) / F05.peelingTime (P j)) atTop (𝓝 (life v).toReal) :=
    (node_parts (p := seqData P x t H) (ω := ()) g0.scale hv (g0.node a) (g0.life a v hv)).2.1
  have hlen' : ∀ᶠ j in atTop, k j ≤ (requestTrace (x j) a).length := by
    filter_upwards [hf] with j h1
    have h1 : mosaicCaller (x j) n = finiteCaller (x j) a := h1
    rw [← P1374.trace_same h1]
    exact state_le (valid_at h.real hr j).2.2.1
  have hle : (u : ℝ) ≤ (life v).toReal := by
    refine le_of_tendsto_of_tendsto (ht.tendsto g0 hv) hlen ?_
    filter_upwards [hlen', hT.eventually_gt_atTop 0] with j h3 h2
    exact div_le_div_of_nonneg_right (by exact_mod_cast h3) h2.le
  refine ⟨a, v, s, u, ⟨hv, hs, ht, hsu, hle, hV.mono fun j hj => hj.1⟩, hf, e1, ?_, hlen'⟩
  refine tendsto_nhds_unique c2 (window_limit g0 hv hs ht (hV.mono fun j hj => hj.1.le) ?_)
  filter_upwards [hV, hf, g0.scale.eventually_gt_atTop 1] with j ⟨h4, h5⟩ h6 hP d hd r
  have hd : finiteCaller (x j) a = some d := hd
  have h6 : mosaicCaller (x j) n = finiteCaller (x j) a := h6
  have e1 : mosaicTrace (x j) n = callerTrace (x j).2.1 d := by
    rw [P1374.trace_same h6]; unfold requestTrace; rw [hd]; rfl
  have h7 : k j ≤ (callerTrace (x j).2.1 d).length := by
    rw [List.length_take, List.length_drop, e1] at h5
    omega
  have hw : actualSweep (x j) (P j) c.key.requests m (sweepRank (mosaicRequests c.key.requests) i) =
      (((mosaicTrace (x j) n).drop (f j)).take (k j - f j)).map eventDecoration := by
    rw [word_some (sweep_piece hr rfl)]; rfl
  change stepWordPath (P j) ((actualSweep (x j) (P j) c.key.requests m (sweepRank (mosaicRequests c.key.requests) i)).map Prod.fst) r = _
  refine Eq.trans ?_ (word_cut _ d hP h4.le h7 r)
  rw [hw, e1, List.map_map]
  rfl
end CriticalFK.P2047
#print axioms CriticalFK.P2047.sweep_frame
