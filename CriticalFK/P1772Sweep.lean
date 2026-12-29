import CriticalFK.P1772Ranks
import CriticalFK.P1772Cut
import CriticalFK.P1772Window
import CriticalFK.P1819Unique

/-! P1772: along a run, every sweep of a block is a route with the entries which it cuts off. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1772
open I01 S08 P1153 P1159 P594 P560 P966 P1693

variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {t : S12.PrimaryInput} {m : MosaicMarks} {C : ChartCut c}

/-- The limit path of a sweep is a window of the path of its caller, before the end of the life. -/
theorem sweep_window (g : P1819.Track c P x t m) (h : Run c P x (fun _ => m) t C) {i n y z}
    (hr : (mosaicRequests c.key.requests)[i]? = some (.sweep n y z)) :
    ∃ a v, ∃ s u : ℝ≥0, t a = .inr v ∧ s < u ∧ (u : ℝ≥0∞) ≤ life v ∧
      C.1.2.1 (sweepRank (mosaicRequests c.key.requests) i) = ((u - s : ℝ≥0) : ℝ) ∧
      C.1.2.2 (sweepRank (mosaicRequests c.key.requests) i) = cutPath (path v) s u := by
  set H : ∀ j, Placement (x j) := fun j => (h.place j).some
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
  -- the duration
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
  have hle : (u : ℝ) ≤ (life v).toReal := by
    refine le_of_tendsto_of_tendsto (ht.tendsto g0 hv) hlen ?_
    filter_upwards [hf, hT.eventually_gt_atTop 0] with j h1 h2
    have h1 : mosaicCaller (x j) n = finiteCaller (x j) a := h1
    have h3 : k j ≤ (requestTrace (x j) a).length := by
      rw [← P1374.trace_same h1]
      exact state_le (valid_at h.real hr j).2.2.1
    exact div_le_div_of_nonneg_right (by exact_mod_cast h3) h2.le
  refine ⟨a, v, s, u, hv, hsu, ?_, ?_, ?_⟩
  · rw [← ENNReal.ofReal_toReal (g0.life a v hv), ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hle
  · rw [e1, NNReal.coe_sub hsu.le]
  -- the path
  · refine tendsto_nhds_unique c2 (window_limit g0 hv hs ht (hV.mono fun j hj => hj.1.le) ?_)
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

theorem normal_positive (e : EntryMode) (T : S12.PrimaryInput) : P1624.nodePositive (normalTree e T []) ↔ P1624.nodePositive (T []) := by
  unfold normalTree
  cases T [] with
  | inl _ => rfl
  | inr v => dsimp only; split_ifs <;> rfl

theorem normal_perimeter (e : EntryMode) (T : S12.PrimaryInput) (hT : 0 < perimOf (T [])) : P1624.nodePerimeter (normalTree e T []) = perimOf (T []) := by
  unfold normalTree
  cases h : T [] with
  | inl _ => rw [h] at hT; exact absurd hT (lt_irrefl _)
  | inr v => dsimp only; split_ifs <;> rfl

theorem root_node (l : S12.Address) (t : S12.PrimaryInput) : P1624.nodePositive (P1163.subtree l t []) ↔ P1624.nodePositive (t l) := by
  have h0 : P1163.below l [] = l := by unfold P1163.below; split_ifs with h <;> simp [h]
  rw [P1163.subtree, h0]
  cases t l <;> rfl

/-- The normalized trees of the entries of a block. -/
def entryTrees (C : ChartCut c) (b : Fin c.blocks) : TreeArray := (entryData c b C).2.2

/-- **Every sweep of a block is a route.** -/
theorem sweep_route (g : P1819.Track c P x t m) (h : Run c P x (fun _ => m) t C)
    (R : ∀ a v, t a = .inr v → Route (path v) (life v)) {b : Fin c.blocks} {k r : ℕ} (hk : (compiledLayout c b).sweeps[k]? = some r) :
    ∃ (ζ : ℝ≥0) (τ : ℕ → ℝ≥0) (σ : ℕ → Fin 2), C.1.2.1 r = (ζ : ℝ) ∧
      P1624.IsRoute 1 {i | Owned P x (fun _ => m) b k i} (P1624.rootPositive (entryTrees C b)) (P1624.rootPerimeter (entryTrees C b)) ζ
        (C.1.2.2 r) τ σ ∧ C.1.2.2 r 0 = 0 := by
  obtain ⟨i, n, y, z, hr, hrk⟩ := run_ranks h b r (List.mem_of_getElem? hk)
  obtain ⟨a, v, s, u, hv, hsu, hu, e1, e2⟩ := sweep_window g h hr
  rw [hrk] at e1 e2
  obtain ⟨H, g0, hF⟩ := h.base
  have hN := h.fine.nice a
  have hG : P1160.Good (P1311.start (t []), P1160.part v) := by
    have h1 := hN.good
    unfold P560.niceVal at h1
    rw [hv] at h1
    exact h1
  have hfin : life v ≠ ⊤ := hG.life_top
  have hur : (u : ℝ) ≤ (life v).toReal := by
    rw [← ENNReal.coe_toReal]; exact ENNReal.toReal_mono hfin hu
  have ties := h.fine.good.ties a v hv
  have pos_node : ∀ {i l w}, Stands t C b i l → t l = .inr w → (P1624.rootPositive (entryTrees C b) i ↔ w.2.1 = true) := fun {i l w} hi hl => by
    change P1624.nodePositive (normalTree _ (C.2.2 (some b) i) []) ↔ _
    rw [normal_positive, hi.tree h, root_node, hl]; rfl
  have per_node : ∀ {i l}, Stands t C b i l → P1624.rootPerimeter (entryTrees C b) i = perimOf (t l) := fun {i l} hi => by
    change P1624.nodePerimeter (normalTree _ (C.2.2 (some b) i) []) = _
    rw [normal_perimeter _ _ (by rw [hi.tree h, P1696.perimOf_root]; exact size_pos h l), hi.tree h, P1696.perimOf_root]
  -- the child at a jump
  have kid : ∀ τ < u, G (path v) τ ≠ 0 → ∃ q w, t (P873.child a q) = .inr w ∧ perimOf (t (P873.child a q)) = |G (path v) τ| ∧
      (w.2.1 = true ↔ 0 < G (path v) τ) := fun τ hτ h0 => by
    have htop : τ ≤ P1374.top v := by
      rw [← NNReal.coe_le_coe, P1374.top, Real.coe_toNNReal _ (by positivity)]
      have : (τ : ℝ) < u := hτ
      linarith
    obtain ⟨I, q, q1, q2, q3⟩ := kid_at h.fine.good h.seq g0 hv htop h0
    obtain ⟨w, hw, -⟩ := h.fine.good.node (P873.child a q)
    exact ⟨q, w, hw, q3, kid_positive g0 h.seq hv h0 q1 q2 hw⟩
  -- the time of an entry
  have time : ∀ i, ∃ τ, Owned P x (fun _ => m) b k i → ∃ l, Stands t C b i l ∧ (s < τ ∧ τ < u) ∧ G (path v) τ ≠ 0 ∧ perimOf (t l) = |G (path v) τ| ∧
      ((∃ q, l = P873.child a q) ∧ (P1624.rootPositive (entryTrees C b) i ↔ 0 < G (path v) τ)) := fun i => by
    by_cases ho : Owned P x (fun _ => m) b k i
    swap
    · exact ⟨0, fun h => absurd h ho⟩
    obtain ⟨l, hl⟩ := owned_stands h hk ho
    obtain ⟨⟨a', q', rfl⟩, θ, h1⟩ := (owned_iff h hk hl).1 ho
    rw [e2] at h1
    have h2 : G (cutPath (path v) s u) θ ≠ 0 := abs_pos.1 (h1 ▸ size_pos h _)
    obtain ⟨h3, h4, h5⟩ := cut_G h2
    rw [h5] at h1 h2
    obtain ⟨q, w, k1, k2, k3⟩ := kid _ h4 h2
    have h6 := child_apart h.fine.extra (k2.trans h1)
    exact ⟨s + θ, fun _ => ⟨_, hl, ⟨h3, h4⟩, h2, h1.symm, ⟨q, h6.symm⟩, (pos_node hl (h6 ▸ k1)).trans k3⟩⟩
  choose T hT using time
  refine ⟨u - s, fun i => T i - s, fun i => sideAt (path v) (T i), e1, ?_, ?_⟩
  swap
  · rw [e2, cut_in (by rwa [add_zero]), add_zero, sub_self]
  rw [e2]
  refine window_route (R a v hv) hsu hu (fun u' τ h1 h2 => ?_) ties (fun i hi => ?_) (fun i hi i' hi' he => ?_) (fun τ h1 h2 h0 => ?_)
  · exact hG.jumps h1 (le_trans (by exact_mod_cast h2) hur)
  · obtain ⟨l, h1, h2, h3, h4, -, h5⟩ := hT i hi
    exact ⟨h2, h3, (per_node h1).trans h4, h5⟩
  · obtain ⟨l, h1, -, -, h4, ⟨q, rfl⟩, -⟩ := hT i hi
    obtain ⟨l', h1', -, -, h4', ⟨q', rfl⟩, -⟩ := hT i' hi'
    have h5 := child_apart h.fine.extra (h4.trans ((by rw [he] : |G (path v) (T i)| = _).trans h4'.symm))
    rw [← h5] at h1'
    exact h1.inj h h1'
  · obtain ⟨q, w, -, k2, -⟩ := kid τ h2 h0
    have h3 : P873.child a q ∈ Own t (C.1.2.2 r) := ⟨⟨a, q, rfl⟩, τ - s, by rw [e2, cut_G' h1 h2, k2]⟩
    obtain ⟨i, hi⟩ := own_stands h (List.mem_of_getElem? hk) h3
    have ho := (owned_iff h hk hi).2 h3
    obtain ⟨l, h1, -, h5, h6, -⟩ := hT i ho
    obtain rfl := hi.unique h h1
    exact ⟨i, ho, ties _ _ h5 (h6.symm.trans k2)⟩

end CriticalFK.P1772
#print axioms CriticalFK.P1772.sweep_route
