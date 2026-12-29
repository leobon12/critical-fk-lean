import CriticalFK.P466Cut

/-! P466, deterministic: at the time of separation the component of the second target is a raw cut of the first path, with one access at the
pinch point; the second path is there at its own time of separation. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P466
open CriticalFK.S05 CriticalFK.S07 CriticalFK.S44

/-- The circle without a point is connected. -/
theorem circle_conn {P : ℂ} (hP : ‖P‖ = 1) : IsPreconnected (Metric.sphere (0 : ℂ) 1 \ {P}) := by
  obtain ⟨x, rfl⟩ := Lib.N49_3Fin.exists_cis hP
  have hi := Real.two_pi_pos
  have he : Metric.sphere (0 : ℂ) 1 \ {cis x} = cis '' Ioo x (x + 2 * Real.pi) := by
    ext z
    constructor
    · rintro ⟨hz, hne⟩
      obtain ⟨y, hy, rfl⟩ := P112.angle (mem_sphere_zero_iff_norm.1 hz) x
      exact ⟨y, ⟨lt_of_le_of_ne hy.1 fun k => hne (by rw [k]; rfl), hy.2⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨mem_sphere_zero_iff_norm.2 (Lib.N78_Dec.norm_cis _), fun k => ?_⟩
      have k' : cis y = cis x := k
      unfold cis at k'
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 k'
      have h1 : y = x + n * (2 * Real.pi) := by
        have := congrArg Complex.im hn
        simpa using this
      have h2 : (0 : ℝ) < n := by
        by_contra h; nlinarith [hy.1]
      have h3 : (n : ℝ) < 1 := by
        by_contra h; nlinarith [hy.2]
      have h4 : 0 < n := by exact_mod_cast h2
      have h5 : n < 1 := by exact_mod_cast h3
      omega
  rw [he]
  exact isPreconnected_Ioo.image _ (by unfold cis; fun_prop)

theorem probe_mem {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty) : rationalPoint (firstProbe U) ∈ U := by
  have h := P112.exists_probe hU hne
  unfold firstProbe
  rw [dite_eq_left h]
  exact Nat.find_spec h

namespace Fork
variable {x y y' : ℂ} {g g' : Geometry}

/-- The two paths agree up to the separation. -/
theorem same (F : Fork x y y' g g') : ∃ t, SameUntil x y y' g g' (sep x y y' g) t := by
  have hr : ∀ s < sep x y y' g, ∃ t, SameUntil x y y' g g' s t := fun s hs =>
    F.agree s ((collar_iff F.good F.good' F.ne F.tame F.zero F.miss s).2 fun r hr => F.sep_before r (hr.trans_lt hs))
  obtain ⟨φ, hφ⟩ := runs_glue F.pasts F.cont F.cont' F.sep_pos (fun s hs => by
    obtain ⟨t, h⟩ := hr s hs
    obtain ⟨φ, -, h'⟩ := runs_of_same h
    exact ⟨φ, h'⟩) (by
    rintro ⟨u, hu, hu'⟩
    exact F.miss _ (tendsto_nhds_unique hu' (F.far'.comp hu)))
  refine ⟨φ (sep x y y' g), φ, hφ.1, hφ.2.1, hφ.2.2.1, rfl, fun r hrs => ⟨hφ.2.2.2 r hrs, ?_⟩⟩
  rcases hrs.lt_or_eq with h | rfl
  · obtain ⟨t, ψ, h1, h2, h3, -, h5⟩ := hr r h
    have e : ψ r = φ r := Runs.unique F.pasts (φ := ψ) (s := r) ⟨h1, h2, h3, fun q hq => (h5 q hq).1⟩ hφ le_rfl hrs
    rw [← e]; exact (h5 r le_rfl).2
  · have h1 := arc_norm F.good.1 F.sep_mem
    have h2 := hφ.2.2.2 _ le_rfl
    exact iff_of_false (off_circle F.lt F.inner h1).1 (off_circle F.lt' F.inner' (by rw [h2]; exact h1)).1

/-- The second path is at its own time of separation. -/
theorem same_time (F : Fork x y y' g g') {t : ℝ≥0} (h : SameUntil x y y' g g' (sep x y y' g) t) : t = sep x y' y g' := by
  obtain ⟨φ, ht, h⟩ := runs_of_same h
  have h1 : parentTrace (geometricMarks x y') g' t ∈ arc x y' y := by
    rw [← ht, h.2.2.2 _ le_rfl, arc_comm]; exact F.sep_mem
  refine le_antisymm (le_csInf ⟨t, h1⟩ fun u hu => ?_) (csInf_le (OrderBot.bddBelow _) h1)
  by_contra hlt
  rw [not_le] at hlt
  have h2 : u ∈ φ '' Icc 0 (sep x y y' g) := by rw [h.image_time, ht]; exact ⟨zero_le, hlt.le⟩
  obtain ⟨r, hr, rfl⟩ := h2
  have h3 : r < sep x y y' g := lt_of_le_of_ne hr.2 fun k => by rw [k, ht] at hlt; exact lt_irrefl _ hlt
  refine F.sep_before r h3 ?_
  rw [← h.2.2.2 r hr.2, ← arc_comm]; exact hu

/-- **The raw cut.** -/
theorem raw (F : Fork x y y' g g') {t : ℝ≥0} (h : SameUntil x y y' g g' (sep x y y' g) t) :
    ∃ n ch, rawCut 2 (geometricMarks x y) g n = some ch ∧ ch.positive = false ∧ ch.time = sep x y y' g ∧
      ch.chart = restChart x y' g' t ∧ incomingPrime (geometricMarks x y) g ch = restTip x y' g' t := by
  obtain ⟨φ, ht, hφ⟩ := runs_of_same h
  set σ := sep x y y' g with hσ
  set d := geometricMarks x y
  set d' := geometricMarks x y'
  have hK : IsCompact (parentTrace d g '' Icc 0 σ) := isCompact_Icc.image F.cont
  have him : parentTrace d' g' '' Icc 0 t = parentTrace d g '' Icc 0 σ := by rw [← ht]; exact hφ.image
  have hcp : complementAt d' g' t = complementAt d g σ := by unfold complementAt; rw [him]
  set U := targetComponent d' g' t with hUdef
  have hU0 := P112.target_spec F.marks' F.tame' t
  have hU : IsComp (complementAt d g σ) U := hcp ▸ hU0.1
  have hUo : IsOpen U := P112.comp_open hK.isClosed hU
  have hT := P112.target_spec F.marks F.tame σ
  have hcol := collar_iff F.good F.good' F.ne F.tame F.zero F.miss
  have hne : U ≠ targetComponent d g σ := fun k => by
    have h1 : targetCollar (targetComponent d g σ) y' := k ▸ hU0.2
    exact (hcol σ).1 h1 σ le_rfl F.sep_mem
  set n := firstProbe U with hn
  have hq : rationalPoint n ∈ U := probe_mem hUo (P112.comp_ne hU)
  have hqD := P112.comp_sub hU hq
  have hbirth : birthTime d g (rationalPoint n) = σ := by
    refine le_antisymm (iInf_le_of_le ⟨σ, fun k => hne (P112.comp_eq hU hT.1 hq k)⟩ le_rfl) (le_iInf fun ⟨s, hs⟩ => ?_)
    by_contra hlt
    have hsσ : s < σ := ENNReal.coe_lt_coe.1 (not_le.1 hlt)
    have hTs := P112.target_spec F.marks F.tame s
    obtain ⟨e1, he1, h1⟩ := (hcol s).2 fun r hr => F.sep_before r (hr.trans_lt hsσ)
    obtain ⟨e2, he2, h2⟩ := hU0.2
    obtain ⟨r, hr1, hr2⟩ := exists_between (show max (max 0 (1 - e1)) (max 0 (1 - e2)) < 1 from
      max_lt (max_lt one_pos (by linarith)) (max_lt one_pos (by linarith)))
    refine hs (P112.comp_max hTs.1 (P112.comp_conn hU) ((P112.comp_sub hU).trans ?_)
      (h2 r ⟨(le_max_right _ _).trans_lt hr1, hr2⟩) (h1 r ⟨(le_max_left _ _).trans_lt hr1, hr2⟩) hq)
    exact sdiff_subset_sdiff_right (image_mono (Icc_subset_Icc_right hsσ.le))
  have hbt : (birthTime d g (rationalPoint n)).toNNReal = σ := by rw [hbirth, ENNReal.toNNReal_coe]
  have hborn : bornRegion d g (rationalPoint n) = U := by
    unfold bornRegion
    rw [hbt]
    exact P112.comp_eq (K := parentTrace d g '' Icc 0 σ) ⟨_, hqD, rfl⟩ hU (mem_connectedComponentIn hqD) hq
  have hex : ∃ ch, rawCut 2 d g n = some ch ∧ ch.time = (birthTime d g (rationalPoint n)).toNNReal ∧
      ch.chart = componentChart (bornRegion d g (rationalPoint n)) ∧
      ch.root = parentTrace d g (birthTime d g (rationalPoint n)).toNNReal ∧
      ch.positive = decide (isPositiveBirth g (birthTime d g (rationalPoint n)).toNNReal) := by
    refine ⟨_, ite_eq_left ⟨hqD.1, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl, rfl⟩
    · rw [hbirth]; exact ENNReal.coe_lt_top
    · rw [hborn]; exact hq
    · rw [hborn]
    · rw [hborn, hbt]; exact hne
  obtain ⟨ch, hraw, c1, c2, c3, c4⟩ := hex
  rw [hbt] at c1 c3 c4
  rw [hborn] at c2
  have hn1 := arc_norm F.good.1 F.sep_mem
  refine ⟨n, ch, hraw, ?_, c1, c2, ?_⟩
  · rw [c4]; exact decide_eq_false (off_circle F.lt F.inner hn1).2.2
  obtain ⟨-, -, p1, p2⟩ := P112.pinch_run F.marks F.tame F.zero hraw
  obtain ⟨q1, q2⟩ := tip_spec F.marks' F.gen' t
  have hch : P112.Cht U (componentChart U) := P114.comp_cht F.marks F.tame F.zero hU
  rw [c2, c3] at p2
  have hv : parentTrace d' g' t = parentTrace d g σ := by rw [← ht]; exact hφ.2.2.2 _ le_rfl
  refine hch.one hK hU (P := parentTrace d g σ) ?_ p1 q1 p2 (q2.trans hv)
  have hset : P112.rim (parentTrace d g '' Icc 0 σ) \ {parentTrace d g σ} =
      (Metric.sphere 0 1 \ {parentTrace d g σ}) ∪ parentTrace d g '' Iio σ := by
    ext z
    constructor
    · rintro ⟨hz | ⟨u, hu, rfl⟩, hne'⟩
      · exact Or.inl ⟨hz, hne'⟩
      · exact Or.inr ⟨u, lt_of_le_of_ne hu.2 fun k => hne' (by rw [k]; rfl), rfl⟩
    · rintro (hz | ⟨u, hu, rfl⟩)
      · exact ⟨Or.inl hz.1, hz.2⟩
      · refine ⟨Or.inr ⟨u, ⟨zero_le, le_of_lt hu⟩, rfl⟩, fun k => F.sep_before u hu ?_⟩
        rw [mem_singleton_iff.1 k]; exact F.sep_mem
  rw [hset]
  refine IsPreconnected.union (parentTrace d g 0) ⟨mem_sphere_zero_iff_norm.2 (P112.trace_zero F.marks F.tame F.zero), fun k => ?_⟩
    ⟨0, F.sep_pos, rfl⟩ (circle_conn hn1) (isPreconnected_Iio.image _ F.cont.continuousOn)
  exact F.sep_before 0 F.sep_pos (by rw [mem_singleton_iff.1 k]; exact F.sep_mem)

/-- **The deterministic fork.** -/
theorem fork (F : Fork x y y' g g') : ∃ n ch, rawCut 2 (geometricMarks x y) g n = some ch ∧ ch.positive = false ∧
    (ZeroGap g ch.time ∧ ¬ StartsTour g ch.time) ∧ SameUntil x y y' g g' ch.time (sep x y' y g') ∧
    ch.chart = restChart x y' g' (sep x y' y g') ∧
    incomingPrime (geometricMarks x y) g ch = restTip x y' g' (sep x y' y g') := by
  obtain ⟨t, h⟩ := F.same
  obtain ⟨n, ch, h1, h2, h3, h4, h5⟩ := F.raw h
  obtain rfl := F.same_time h
  have ho := off_circle F.lt F.inner (arc_norm F.good.1 F.sep_mem)
  exact ⟨n, ch, h1, h2, by rw [h3]; exact ⟨(F.gap _).2 ho.1, ho.2.1⟩, by rw [h3]; exact h, h4, h5⟩

end Fork
end CriticalFK.P466
