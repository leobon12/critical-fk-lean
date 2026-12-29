import CriticalFK.P1694Route
import CriticalFK.P1665Stop
import CriticalFK.P1693Lists
import CriticalFK.P1665Kids
import CriticalFK.P1159End

/-! P1694: the children of the entry of a terminal are the children of its caller which are cut off after the stop, in the same order. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1694
open S08 I01 P1153 P1159 P1163 P560 P1696

/-- The last disk of a stopped caller is the last disk of the caller. -/
theorem last_disk {k : ℕ} {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)} {z : PeelState (ST1.representative x.1.1)} (hc : P656.CallerValid c) {l : ℕ}
    (hz : P872.before (P872.start x c) (callerTrace x c) l = some z) {u : ℕ} (hd : (P1291.stopped c z).target x = some u)
    (hl : l < (callerTrace x c).length) {d} (h : terminalCaller x (P1291.stopped c z) = some d) : ∃ d', terminalCaller x c = some d' ∧ d'.disk = d.disk := by
  obtain ⟨hct, -⟩ := P1291.stopped_target hc hz hd
  obtain ⟨htr, -⟩ := P1291.stopped_trace hc hz hd
  have hlast : (callerTrace x (P1291.stopped c z)).getLast? = (callerTrace x c).getLast? := by
    rw [htr, List.getLast?_drop, ite_eq_right (by omega)]
  obtain ⟨e, he⟩ : ∃ e, (callerTrace x c).getLast? = some e := by
    rw [← Option.isSome_iff_exists, List.getLast?_isSome]
    exact List.ne_nil_of_length_pos (by omega)
  unfold terminalCaller at h ⊢
  simp only [hd, hct, hlast, he, Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.getD_some] at h ⊢
  split_ifs at h with h0
  have h1 : ¬ c.eligible.filter (fun v => decide (v ≠ u ∧ v ∈ e.after.disk.boundary)) = [] := fun h1 => h0 (List.filter_eq_nil_iff.2 fun v hv =>
    List.filter_eq_nil_iff.1 h1 v (List.mem_of_mem_filter hv))
  exact ⟨_, ite_eq_right h1, by cases h; rfl⟩

section
variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}
  {i : ℕ} {e a : S12.Address} {s : MosaicTime} {v : S12.PrimaryNode} {b : Option (Fin c.blocks)} {ι : ℕ} {θ : ℝ≥0}

/-- Infinitely many children are cut off after the stop. -/
theorem after_infinite (K : Site c P x m t C i e s a v b ι θ) : {k | After c P x m e s a k}.Infinite := by
  set J := {τ : ℝ≥0 | θ < τ ∧ (τ : ℝ) < (life v).toReal ∧ G (path v) τ ≠ 0}
  have hJ : J.Infinite := by
    intro hfin
    obtain ⟨τ₀, h1, h2⟩ := K.ctx.good.jumps (u := θ) (τ := (life v).toReal.toNNReal)
      (by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ENNReal.toReal_nonneg]; exact K.early) (by rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg]; exact le_rfl)
    have hl : ∀ {τ : ℝ≥0}, τ < (life v).toReal.toNNReal → (τ : ℝ) < (life v).toReal := fun h => by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ENNReal.toReal_nonneg] at h; exact h
    have hne : J.Nonempty := ⟨τ₀, h1.1, hl h1.2, h2⟩
    obtain ⟨τ, hτ, hmin⟩ := hfin.exists_minimal hne
    obtain ⟨σ, h3, h4⟩ := K.ctx.good.jumps hτ.1 hτ.2.1.le
    exact absurd (hmin (y := σ) ⟨h3.1, (NNReal.coe_lt_coe.2 h3.2).trans hτ.2.1, h4⟩ h3.2.le) (not_le.2 h3.2)
  have hk : ∀ τ : J, ∃ k, After c P x m e s a k ∧ P594.perimOf (t (P873.child a k)) = |G (path v) τ| := fun ⟨τ, h1, h2, h3⟩ => by
    obtain ⟨k, I, hI, -, h4⟩ := kid_of K.ctx h2 h3
    refine ⟨k, ?_, h4⟩
    by_contra h
    exact absurd ((after_time K.ctx K.time h3 h4).2 h) (not_le.2 h1)
  choose f hf1 hf2 using hk
  have : Infinite J := hJ.to_subtype
  refine (infinite_range_of_injective (f := f) fun τ σ h => Subtype.ext ?_).mono (range_subset_iff.2 hf1)
  exact K.ctx.run.fine.good.ties a v K.ctx.node _ _ τ.2.2.2 ((hf2 τ).symm.trans ((by rw [h] : _ = _).trans (hf2 σ)))

/-- **Child number r of the entry is child number (nth later) of the caller.** -/
theorem kid_ev (K : Site c P x m t C i e s a v b ι θ) (r : ℕ) : ∀ᶠ j in (V : Filter ℕ), ∃ ca z d, Stops c P x m e s b ι j ca z ∧
    (callerChildren (x j).2.1 (P1291.stopped (x := (x j).2.1) ca z))[r]? = some d ∧
      finiteCaller (x j) (P873.child a (Nat.nth (After c P x m e s a) r)) = some d := by
  obtain ⟨H, g, hF⟩ := K.ctx.run.base
  set A := After c P x m e s a with hA
  have hinf := after_infinite K
  set N := Nat.nth A r with hN
  have hmono : StrictMono (Nat.nth A) := Nat.nth_strictMono hinf
  have anti := perims_anti g hF K.ctx.run.fine a
  set p := fun k => P594.perimOf (t (P873.child a k)) with hp
  have hpos : ∀ k, 0 < p k := fun k => by
    obtain ⟨w, h1, -, h2, -⟩ := K.ctx.run.fine.good.node (P873.child a k)
    simp only [hp, h1]; exact h2
  set κ := (p N + p (N + 1)) / 2 with hκ
  have k1 : κ < p N := by have := anti (Nat.lt_succ_self N); simp only [hκ]; change p (N + 1) < p N at this; linarith
  have k2 : p (N + 1) < κ := by have := anti (Nat.lt_succ_self N); simp only [hκ]; change p (N + 1) < p N at this; linarith
  have k0 : 0 < κ := (hpos _).trans k2
  have cuts : ∀ k, ∃ I, Cuts x a k I := fun k => by obtain ⟨I, -, -, -, hI⟩ := P1483.kid_step g hF K.ctx.node k; exact ⟨I, hI⟩
  choose I hI using cuts
  -- sizes of the first children
  have big : ∀ᶠ j in atTop, ∀ k ≤ N, ∀ d, finiteCaller (x j) (P873.child a k) = some d → κ * P j < d.disk.filling.1 := by
    refine (Filter.eventually_all_finite (finite_Iic N)).2 fun k (hk : k ≤ N) => ?_
    filter_upwards [(perim_lim g K.ctx.run.fine (P873.child a k)).eventually_const_lt (k1.trans_le (anti.antitone hk)), K.ctx.run.seq.scale.eventually_gt_atTop 0]
      with j h1 h2 d hd
    simp only [P594.diskPerimeter, hd] at h1
    exact (lt_div_iff₀ h2).1 h1
  have small : ∀ᶠ j in atTop, ∀ d, finiteCaller (x j) (P873.child a (N + 1)) = some d → (d.disk.filling.1 : ℝ) < κ * P j := by
    filter_upwards [(perim_lim g K.ctx.run.fine (P873.child a (N + 1))).eventually_lt_const k2, K.ctx.run.seq.scale.eventually_gt_atTop 0] with j h1 h2 d hd
    simp only [P594.diskPerimeter, hd] at h1
    exact (div_lt_iff₀ h2).1 h1
  have strict : ∀ᶠ j in atTop, ∀ k ≤ N, ∀ k' ≤ N, k < k' → ∀ d d', finiteCaller (x j) (P873.child a k) = some d →
      finiteCaller (x j) (P873.child a k') = some d' → d'.disk.filling.1 < d.disk.filling.1 := by
    refine (Filter.eventually_all_finite (finite_Iic N)).2 fun k _ => (Filter.eventually_all_finite (finite_Iic N)).2 fun k' _ => ?_
    by_cases h : k < k'
    · filter_upwards [(perim_lim g K.ctx.run.fine (P873.child a k')).eventually_lt (perim_lim g K.ctx.run.fine (P873.child a k)) (anti h),
        K.ctx.run.seq.scale.eventually_gt_atTop 0] with j h1 h2 _ d d' hd hd'
      simp only [P594.diskPerimeter, hd, hd'] at h1
      exact_mod_cast (div_lt_div_iff_of_pos_right h2).1 h1
    · exact .of_forall fun _ h' => absurd h' h
  have side : ∀ᶠ j in (V : Filter ℕ), ∀ k ≤ N, (A k ↔ stp c P x m e s j ≤ I k j) := by
    refine (Filter.eventually_all_finite (finite_Iic N)).2 fun k _ => ?_
    rcases after_or K.ctx k (hI k) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2.mono fun j h => ⟨fun _ => h, fun _ => h1⟩
    · exact h2.mono fun j h => ⟨fun h' => absurd h' h1, fun h' => absurd h (not_lt.2 h')⟩
  have cut' : ∀ᶠ j in atTop, ∀ k ≤ N, ∃ ev d, (requestTrace (x j) a)[I k j]? = some ev ∧ finiteCaller (x j) a = some d ∧
      finiteCaller (x j) (P873.child a k) = some (detachedCaller (x j).2.1 d ev) := (Filter.eventually_all_finite (finite_Iic N)).2 fun k _ => hI k
  obtain ⟨B, hB⟩ := P1696.kids_bounded g K.ctx.node k0
  have last := survivor_small (p := seqData P x t H) (a := a) g.scale K.ctx.run.fine.good K.ctx.node (g.node a) k0
  obtain ⟨δ, hδ, tail⟩ := tail_ev K.ctx
  filter_upwards [K.stops, K.target, along tail, along K.ctx.spot, along big, along small, along strict, side, along cut', along hB, along last, along (hF (P873.child a (N + 1)))]
    with j ⟨ca, z, hs⟩ p1 ⟨d0, _, p2, p3⟩ q1 q2 q3 q4 q5 q6 q7 q8 ⟨d1, hd1, _⟩
  have hd1 : finiteCaller (x j) (P873.child a (N + 1)) = some d1 := hd1
  have hca : finiteCaller (x j) a = some ca := q1.symm.trans hs.1
  have htr : requestTrace (x j) a = callerTrace (x j).2.1 ca := trace_mosaic q1 hs.1
  obtain ⟨g1, g2, g3⟩ := P1579.stopped_all (hs.valid K.ctx.run) hs.2.1
  have g4 := P1579.stopped_tail (hs.valid K.ctx.run) hs.2.1
  obtain ⟨u, hu, -⟩ := p1 ca z hs
  have hlen : stp c P x m e s j < (callerTrace (x j).2.1 ca).length := by
    cases p2.symm.trans hs.1
    have h1 := P163.clock_pos (K.ctx.run.big j)
    have h2 : (stp c P x m e s j : ℝ) / F05.peelingTime (P j) < (callerTrace (x j).2.1 ca).length / F05.peelingTime (P j) := by linarith
    exact_mod_cast (div_lt_div_iff_of_pos_right h1).1 h2
  have hdisk := fun {d} => last_disk (hs.valid K.ctx.run) hs.2.1 hu hlen (d := d)
  set l := stp c P x m e s j
  set E := P1291.stopped (x := (x j).2.1) ca z
  have hκP : 0 < κ * P j := mul_pos k0 (zero_lt_one.trans (K.ctx.run.big j))
  -- the first children, as a list
  have hkid : ∀ k ≤ N, ∃ d, finiteCaller (x j) (P873.child a k) = some d := fun k hk => by obtain ⟨_, _, -, -, h⟩ := q6 k hk; exact ⟨_, h⟩
  have hnth : ∀ q ≤ r, Nat.nth A q ≤ N := fun q hq => hmono.monotone hq
  let f : ℕ → FanCaller (ST1.representative (x j).2.1.1.1) := fun k => (finiteCaller (x j) (P873.child a k)).getD E
  have hf : ∀ k ≤ N, finiteCaller (x j) (P873.child a k) = some (f k) := fun k hk => by obtain ⟨d, hd⟩ := hkid k hk; simp only [f, hd, Option.getD_some]
  let L := (List.range (r + 1)).map fun q => f (Nat.nth A q)
  have hLp : L.Pairwise fun u w => u.disk.filling.1 > w.disk.filling.1 := by
    refine List.pairwise_map.2 (List.pairwise_lt_range.imp_of_mem fun {q q'} hq hq' h => ?_)
    have hq := hnth q (by have := List.mem_range.1 hq; omega)
    have hq' := hnth q' (by have := List.mem_range.1 hq'; omega)
    exact q4 _ hq _ hq' (hmono h) _ _ (hf _ hq) (hf _ hq')
  -- large steps
  have uniq : ∀ {n n' : ℕ} {ev ev'}, (callerTrace (x j).2.1 ca)[n]? = some ev → (callerTrace (x j).2.1 ca)[n']? = some ev' →
      κ * P j < ((detachedCaller (x j).2.1 ca ev).disk.filling.1 : ℝ) → detachedCaller (x j).2.1 ca ev = detachedCaller (x j).2.1 ca ev' → n = n' := by
    intro n n' ev ev' h1 h2 h3 h4
    have h5 := congrArg FanCaller.disk h4
    rw [P505.detachedCaller_disk, P505.detachedCaller_disk] at h5
    rw [P505.detachedCaller_disk] at h3
    exact step_eq (htr ▸ h1) (htr ▸ h2) (by exact_mod_cast hκP.trans h3) subset_rfl (by rw [h5])
  have hperm : ((((callerTrace (x j).2.1 E).map (detachedCaller (x j).2.1 E)) ++ (terminalCaller (x j).2.1 E).toList).filter
      fun d => decide (κ * P j < (d.disk.filling.1 : ℝ))).Perm L := by
    have hterm : ((terminalCaller (x j).2.1 E).toList).filter (fun d => decide (κ * P j < (d.disk.filling.1 : ℝ))) = [] := by
      refine List.filter_eq_nil_iff.2 fun d hd => ?_
      rw [Option.mem_toList] at hd
      obtain ⟨d', h1, h2⟩ := hdisk hd
      have h3 : (d'.disk.filling.1 : ℝ) < κ * P j := q8 ca d' hca h1
      rw [h2] at h3
      simpa using h3.le
    rw [List.filter_append, hterm, List.append_nil]
    have hmap : (callerTrace (x j).2.1 E).map (detachedCaller (x j).2.1 E) = ((callerTrace (x j).2.1 ca).drop l).map (detachedCaller (x j).2.1 ca) := by
      rw [← g4]
      refine List.map_congr_left fun ev hev => ?_
      rw [g4] at hev
      obtain ⟨n, hn⟩ := List.getElem?_of_mem hev
      rw [List.getElem?_drop] at hn
      exact (g3 n ev hn).2
    rw [hmap]
    refine (List.perm_ext_iff_of_nodup ?_ (hLp.imp fun h h' => absurd h (by rw [h']; exact lt_irrefl _))).2 fun d => ?_
    · refine List.pairwise_filter.2 (List.pairwise_map.2 (List.pairwise_iff_getElem.2 fun n n' hn hn' hlt h1 _ h2 => ?_))
      have e1 := List.getElem?_eq_getElem hn
      have e2 := List.getElem?_eq_getElem hn'
      rw [List.getElem?_drop] at e1 e2
      have := uniq e1 e2 (of_decide_eq_true h1) h2
      omega
    · simp only [List.mem_filter, List.mem_map, decide_eq_true_eq, L, List.mem_range]
      constructor
      · rintro ⟨⟨ev, hev, rfl⟩, h1⟩
        obtain ⟨n, hn⟩ := List.getElem?_of_mem hev
        rw [List.getElem?_drop] at hn
        have hmem : detachedCaller (x j).2.1 ca ev ∈ callerChildren (x j).2.1 ca := by
          simp only [callerChildren, List.mem_mergeSort]
          exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_getElem? hn))
        obtain ⟨k, -, hk⟩ := q7 ca _ hca hmem h1.le
        have hkN : k ≤ N := by
          by_contra h
          have h2 := q3 d1 hd1
          have hd1' := hd1
          have hk' := hk
          rw [P873.finiteCaller_child, hca, Option.bind_some] at hk' hd1'
          have h3 := children_sorted _ ca (by omega : N + 1 ≤ k) hk' hd1'
          have h3 : ((detachedCaller (x j).2.1 ca ev).disk.filling.1 : ℝ) ≤ d1.disk.filling.1 := by exact_mod_cast h3
          linarith
        obtain ⟨ev', d', r1, r2, r3⟩ := q6 k hkN
        cases hca.symm.trans r2
        have h4 := uniq hn (htr ▸ r1) h1 (Option.some.inj (hk.symm.trans r3))
        have hAk : A k := (q5 k hkN).2 (by rw [← h4]; exact Nat.le_add_right _ _)
        obtain ⟨q, rfl⟩ : ∃ q, Nat.nth A q = k := by
          have : k ∈ range (Nat.nth A) := by rw [Nat.range_nth_of_infinite hinf]; exact hAk
          exact this
        exact ⟨q, Nat.lt_succ_of_le (hmono.le_iff_le.1 hkN), Option.some.inj ((hf _ hkN).symm.trans hk)⟩
      · rintro ⟨q, hq, rfl⟩
        have hqN := hnth q (by omega)
        obtain ⟨ev, d', r1, r2, r3⟩ := q6 _ hqN
        cases hca.symm.trans r2
        have h1 := Option.some.inj ((hf _ hqN).symm.trans r3)
        refine ⟨⟨ev, ?_, h1.symm⟩, q2 _ hqN _ (hf _ hqN)⟩
        have h2 : l ≤ I (Nat.nth A q) j := (q5 _ hqN).1 (Nat.nth_mem_of_infinite hinf q)
        refine List.mem_of_getElem? (i := I (Nat.nth A q) j - l) ?_
        rw [List.getElem?_drop, Nat.add_sub_cancel' h2, ← htr]; exact r1
  refine ⟨ca, z, f N, hs, ?_, hf N le_rfl⟩
  have := P1693.rank_eq (fun d : FanCaller (ST1.representative (x j).2.1.1.1) => d.disk.filling.1) (κ * P j) hperm (hLp.imp fun h => .inr h) (r := r) (by simp [L])
  refine this.trans ?_
  simp [L, hN]

/-- **`Gap3`.** -/
theorem kids (K : Site c P x m t C i e s a v b ι θ) (r : ℕ) :
    subtree [r] (C.2.2 b ι) = subtree (P873.child a (Nat.nth (After c P x m e s a) r)) t := by
  obtain ⟨H, g, -⟩ := K.ctx.run.base
  refine lim_sub g ?_ (((continuous_subtree [r]).tendsto _).comp (entry_lim K.ctx.run b ι))
  filter_upwards [kid_ev K r] with j ⟨ca, z, d, hs, h1, h2⟩
  refine ⟨d, h2, ?_⟩
  simp only [Function.comp, hs.2.2, Option.map_some, Option.getD_some]
  exact child_tree h1 _ _

end
end CriticalFK.P1694
#print axioms CriticalFK.P1694.kids
