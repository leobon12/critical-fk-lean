import CriticalFK.P593Order
import CriticalFK.P1789

/-! P593: the rank of a designated bridge. Its caller may be inside of a retained terminal, so there is no clock. But the axis `.bridge i` is the size of the
jump, and different jumps of a route have different sizes. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P593
open I01 S08 P1153 P1163 P560 P1695

variable {c : FiniteChartCode} {P P' : ℕ → ℝ} {x x' : ℕ → PalmSample} {m m' : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C C' : ChartCut c}
  {e a : S12.Address} {v : S12.PrimaryNode}

/-- Two jumps of one route with the same size are one jump. -/
theorem jump_inj (S : Site c P x m t C e a v) {τ τ' : ℝ≥0} (h : τ ≤ P1374.top v) (h' : τ' ≤ P1374.top v) (h0 : G (path v) τ ≠ 0)
    (h0' : G (path v) τ' ≠ 0) (hs : |G (path v) τ| = |G (path v) τ'|) : τ = τ' := by
  obtain ⟨H, g, hF⟩ := S.run.base
  obtain ⟨I, k, hI, hk⟩ := P1374.jump_kid g (a := a) (v := v) S.node h h0
  obtain ⟨I', k', hI', hk'⟩ := P1374.jump_kid g (a := a) (v := v) S.node h' h0'
  have e1 := P1696.cuts_size g S.run.fine S.node hI hk
  have e2 := P1696.cuts_size g S.run.fine S.node hI' hk'
  have e3 : P873.child a k = P873.child a k' := P1696.same_address S.run.fine (e1.trans (hs.trans e2.symm))
  have hk' : P1696.Cuts x a k I' := by
    filter_upwards [hk'] with n hn
    rw [e3]; exact hn
  have e4 := P1694.cuts_same (x := x) (a := a) (fun b => hF b) hk hk'
  exact P1695.time_unique (P1374.at_tendsto g S.node hI) ((P1374.at_tendsto g S.node hI').congr' (e4.mono fun n hn =>
    congrArg (fun k : ℕ => (k : ℝ) / F05.peelingTime (P n)) hn.symm))

/-- What a designated bridge selects, and its size. -/
theorem bridge_limit (S : Site c P x m t C e a v) {u : MosaicMarks} (hu : ∀ᶠ n in atTop, (m n).2 = u.2) {i : ℕ} {κ : ℚ}
    (hr : (reqs c)[i]? = some (.bridge e κ)) {H : ∀ j, P1159.Placement (x j)} (g : P1374.Base (P1159.seqData P x t H) ()) :
    ∃ (I : ℕ → ℕ) (τ : ℝ≥0), τ ≤ P1374.top v ∧ G (path v) τ ≠ 0 ∧ P1374.At (P1159.seqData P x t H) () a v I τ ∧
      (∀ᶠ n in atTop, designatedStep (x n) (P n) (reqs c) u e i = some (I n)) ∧ |G (path v) τ| = C.1.1 (P1789.slot c i) := by
  have d := fun n => desig (x := x n) (P := P n) (m := m n) (e := e) hr rfl rfl (P1159.valid_at S.run.real hr n)
  obtain ⟨I, τ, h1, hG, hA, h3⟩ := P1374.designated_limit (p := P1159.seqData P x t H) (ω := ()) g (n := e) S.node S.spot
    (P1159.positive_of S.run.real) (m := u) (i := i) (by
      filter_upwards [hu] with n hn
      have := d n
      rw [designated_congr hn] at this
      exact Option.isSome_iff_exists.2 ⟨_, this⟩)
  refine ⟨I, τ, h1, hG, hA, h3, ?_⟩
  have hc : Tendsto (fun n => (finiteChartCut c (x n) (P n) (m n)).1.1 (P1789.slot c i)) atTop (𝓝 (C.1.1 (P1789.slot c i))) :=
    (((continuous_apply (P1789.slot c i)).comp (continuous_fst.comp continuous_fst)).tendsto C).comp S.run.cut
  refine tendsto_nhds_unique (f := fun n => (finiteChartCut c (x n) (P n) (m n)).1.1 (P1789.slot c i)) (Metric.tendsto_nhds.2 fun ε hε => ?_) hc
  filter_upwards [hA.size g S.node (half_pos hε), hu, h3, S.spot] with n h4 h5 h6 h7
  have hv := P1159.valid_at S.run.real hr n
  obtain ⟨ev, s, j, q1, q2, -, q3⟩ := P865.bridge_kind hv
  have h6 : designatedStep (x n) (P n) (reqs c) u e i = some (I n) := h6
  rw [← designated_congr h5, d n] at h6
  rw [Option.some.inj h6, P1374.trace_same h7] at q3
  have h8 : abs ((stepSize ev.step : ℝ) / P n - |G (path v) τ|) ≤ ε / 2 := h4 ev q3
  rw [P1789.axis_eq hr (P1159.piece_at hr) q1 q2, Real.dist_eq]
  rw [q2] at h8
  exact h8.trans_lt (half_lt_self hε)

/-- **Two runs with equal axes have the same rank at a bridge.** -/
theorem bridge_rank (S : Site c P x m t C e a v) (S' : Site c P' x' m' t C' e a v) (hC : C.1 = C'.1) {u u' : MosaicMarks}
    (hu : ∀ᶠ n in atTop, (m n).2 = u.2) (hu' : ∀ᶠ n in atTop, (m' n).2 = u'.2) {i : ℕ} {κ : ℚ}
    (hr : (reqs c)[i]? = some (.bridge e κ)) : u.2[i]?.getD 0 = u'.2[i]?.getD 0 := by
  obtain ⟨H, g, -⟩ := S.run.base
  obtain ⟨H', g', -⟩ := S'.run.base
  obtain ⟨I, τ, h1, h2, hA, hs, h3⟩ := bridge_limit S hu hr g
  obtain ⟨I', τ', h1', h2', hA', hs', h3'⟩ := bridge_limit S' hu' hr g'
  obtain rfl := jump_inj S h1 h1' h2 h2' (by rw [h3, h3', hC])
  exact le_antisymm (not_lt.1 (rank_not_lt S' S hr rfl rfl hs' hs (P1374.at_tendsto g' S'.node hA') g hA))
    (not_lt.1 (rank_not_lt S S' hr rfl rfl hs hs' (P1374.at_tendsto g S.node hA) g' hA'))

/-- The caller of a request stands at one address in both runs. -/
theorem sites (h : Run c P x m t C) (h' : Run c P' x' m' t C') {i : ℕ} {r : MosaicRequest} (hr : (reqs c)[i]? = some r) (hj : ¬ P874.IsCentral r) :
    ∃ a v, Site c P x m t C r.address a v ∧ Site c P' x' m' t C' r.address a v := by
  let H : ∀ j, P1159.Placement (P1694.mix x x' j) := fun j =>
    (P1694.mix_all (f' := x) (g' := x') (q := fun x _ => Nonempty (P1159.Placement x)) h.place h'.place j).some
  obtain ⟨g, -⟩ := P1159.SeqBase_of _ _ t H h.fine.good (mix_seq h h')
  obtain ⟨a, v, hv, hf⟩ := P1374.follow g r.address
    (P1694.mix_ev (f' := x) (g' := x') (q := fun x _ => ∃ d, mosaicCaller x r.address = some d)
      (.of_forall fun n => P865.caller_of (P1159.valid_at h.real hr n) hj) (.of_forall fun n => P865.caller_of (P1159.valid_at h'.real hr n) hj))
  obtain ⟨h1, h2⟩ := P1694.even_ev hf
  refine ⟨a, v, ⟨h, h1.mono fun n hn => ?_, hv⟩, ⟨h', h2.mono fun n hn => ?_, hv⟩⟩
  · have hn : mosaicCaller (P1694.mix x x' (2 * n)) r.address = finiteCaller (P1694.mix x x' (2 * n)) a := hn
    rwa [P1694.mix_even] at hn
  · have hn : mosaicCaller (P1694.mix x x' (2 * n + 1)) r.address = finiteCaller (P1694.mix x x' (2 * n + 1)) a := hn
    rwa [P1694.mix_odd] at hn

end CriticalFK.P593
