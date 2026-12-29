import CriticalFK.P1694Kids
import CriticalFK.P1822Late

/-! P1471: a caller of the tree, stopped at an end f of a window with a limiting time before the lifetime. Child number r of the stopped caller is from
some size on the child of one fixed number (`Kept`). This is `P1694Kids` for a sequence of maps without a limit cut, and for the whole sequence. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1471
open S08 I01 P1153 P1159 P1163 P560 P1696

/-- The child number k is cut off after the step f. -/
def Kept (x : ℕ → PalmSample) (a : S12.Address) (f : ℕ → ℕ) (k : ℕ) : Prop := ∀ I, Cuts x a k I → ∀ᶠ j in atTop, f j ≤ I j

/-- Good maps with a fine limit tree, all large. -/
structure Good (P : ℕ → ℝ) (x : ℕ → PalmSample) (t : S12.PrimaryInput) (H : ∀ j, Placement (x j)) : Prop where
  base : P1374.Base (seqData P x t H) ()
  full : P1483.Full (seqData P x t H) ()
  fine : Fine t
  big : ∀ j, 1 < P j

section
variable {P : ℕ → ℝ} {x : ℕ → PalmSample} {t : S12.PrimaryInput} {H : ∀ j, Placement (x j)} {a : S12.Address} {v : S12.PrimaryNode}
  {f : ℕ → ℕ} {θ : ℝ≥0}

theorem Good.jumps (K : Good P x t H) (hv : t a = .inr v) : P1160.Good (P1311.start (t []), P1160.part v) := by
  have h := (K.fine.nice a).good
  have hpart : niceVal t a = (P1311.start (t []), P1160.part v) := by unfold niceVal; rw [hv]; rfl
  rwa [hpart] at h

theorem kept_or (K : Good P x t H) (hv : t a = .inr v) (hf : P1374.End (seqData P x t H) () a v f θ) (k : ℕ) {I : ℕ → ℕ} (hI : Cuts x a k I) :
    (Kept x a f k ∧ ∀ᶠ j in atTop, f j ≤ I j) ∨ (¬ Kept x a f k ∧ ∀ᶠ j in atTop, I j < f j) := by
  obtain ⟨I', τ, h0, hA, hI'⟩ := P1483.kid_step K.base K.full hv k
  have hI' : Cuts x a k I' := hI'
  have hs := P1694.cuts_same K.full hI' hI
  rcases P1483.side_ev K.base hv hf h0 hA with h | h
  · refine Or.inl ⟨fun J hJ => ?_, ?_⟩
    · filter_upwards [h, P1694.cuts_same K.full hI' hJ] with j h1 h2 using h2 ▸ h1
    · filter_upwards [h, hs] with j h1 h2 using h2 ▸ h1
  · refine Or.inr ⟨fun hk => ?_, ?_⟩
    · obtain ⟨j, h1, h2⟩ := (h.and (hk I' hI')).exists
      exact h1 h2
    · filter_upwards [h, hs] with j h1 h2 using h2 ▸ not_le.1 h1

/-- The child at a jump before or after the time of the stop. -/
theorem kept_time (K : Good P x t H) (hv : t a = .inr v) (hf : P1374.End (seqData P x t H) () a v f θ) {τ : ℝ≥0} (h0 : G (path v) τ ≠ 0) {k : ℕ}
    (hk : P594.perimOf (t (P873.child a k)) = |G (path v) τ|) : ¬ Kept x a f k → τ ≤ θ := by
  obtain ⟨I, σ, h1, hA, hI⟩ := P1483.kid_step K.base K.full hv k
  have hI : Cuts x a k I := hI
  obtain rfl : σ = τ := K.fine.good.ties a v hv σ τ h1 ((cuts_size K.base K.fine hv hA hI).symm.trans hk)
  have hT : Tendsto (fun j => F05.peelingTime (P j)) atTop atTop := T_atTop (p := seqData P x t H) K.base.scale
  intro h
  obtain ⟨h2, -⟩ | ⟨-, h3⟩ := kept_or K hv hf k hI
  · exact absurd h2 h
  refine NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto (P1374.at_tendsto K.base hv hA) (hf.tendsto K.base hv) ?_)
  filter_upwards [h3, hT.eventually_gt_atTop 0] with j h4 h5
  exact div_le_div_of_nonneg_right (by exact_mod_cast h4.le) h5.le

/-- Infinitely many children are cut off after the stop. -/
theorem kept_infinite (K : Good P x t H) (hv : t a = .inr v) (hf : P1374.End (seqData P x t H) () a v f θ) (early : (θ : ℝ) < (life v).toReal) :
    {k | Kept x a f k}.Infinite := by
  have G0 := K.jumps hv
  set J := {τ : ℝ≥0 | θ < τ ∧ (τ : ℝ) < (life v).toReal ∧ G (path v) τ ≠ 0}
  have hJ : J.Infinite := by
    intro hfin
    obtain ⟨τ₀, h1, h2⟩ := G0.jumps (u := θ) (τ := (life v).toReal.toNNReal)
      (by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ENNReal.toReal_nonneg]; exact early) (by rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg]; exact le_rfl)
    have hl : ∀ {τ : ℝ≥0}, τ < (life v).toReal.toNNReal → (τ : ℝ) < (life v).toReal := fun h => by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ENNReal.toReal_nonneg] at h; exact h
    have hne : J.Nonempty := ⟨τ₀, h1.1, hl h1.2, h2⟩
    obtain ⟨τ, hτ, hmin⟩ := hfin.exists_minimal hne
    obtain ⟨σ, h3, h4⟩ := G0.jumps hτ.1 hτ.2.1.le
    exact absurd (hmin (y := σ) ⟨h3.1, (NNReal.coe_lt_coe.2 h3.2).trans hτ.2.1, h4⟩ h3.2.le) (not_le.2 h3.2)
  have hk : ∀ τ : J, ∃ k, Kept x a f k ∧ P594.perimOf (t (P873.child a k)) = |G (path v) τ| := fun ⟨τ, h1, h2, h3⟩ => by
    obtain ⟨I, k, hA, hI⟩ := P1374.jump_kid K.base hv (P1160.top_of h2.le) h3
    have h4 := cuts_size K.base K.fine hv hA hI
    exact ⟨k, by_contra fun h => absurd (kept_time K hv hf h3 h4 h) (not_le.2 h1), h4⟩
  choose q hq1 hq2 using hk
  have : Infinite J := hJ.to_subtype
  refine (infinite_range_of_injective (f := q) fun τ σ h => Subtype.ext ?_).mono (range_subset_iff.2 hq1)
  exact K.fine.good.ties a v hv _ _ τ.2.2.2 ((hq2 τ).symm.trans ((by rw [h] : _ = _).trans (hq2 σ)))

/-- The stop is a time of order one before the last step. -/
theorem stop_early (K : Good P x t H) (hv : t a = .inr v) (hf : P1374.End (seqData P x t H) () a v f θ) (early : (θ : ℝ) < (life v).toReal) :
    ∀ᶠ j in atTop, f j < (requestTrace (x j) a).length := by
  obtain ⟨-, hlen, -⟩ := node_parts (p := seqData P x t H) (ω := ()) K.base.scale hv (K.base.node a) (K.base.life a v hv)
  exact P1374.lt_ev K.base tendsto_id (hf.tendsto K.base hv) hlen early

/-- **Child number r of the stopped caller is child number (nth later) of the caller.** -/
theorem kid_ev (K : Good P x t H) (hv : t a = .inr v) (hf : P1374.End (seqData P x t H) () a v f θ) (early : (θ : ℝ) < (life v).toReal) (r : ℕ) :
    ∀ᶠ j in atTop, ∀ ca z, finiteCaller (x j) a = some ca → P872.before (P872.start (x j).2.1 ca) (callerTrace (x j).2.1 ca) (f j) = some z →
      ∃ d, (callerChildren (x j).2.1 (P1291.stopped (x := (x j).2.1) ca z))[r]? = some d ∧
        finiteCaller (x j) (P873.child a (Nat.nth (Kept x a f) r)) = some d := by
  have g := K.base
  have hF := K.full
  set A := Kept x a f with hA
  have hinf := kept_infinite K hv hf early
  set N := Nat.nth A r with hN
  have hmono : StrictMono (Nat.nth A) := Nat.nth_strictMono hinf
  have anti := perims_anti g hF K.fine a
  set p := fun k => P594.perimOf (t (P873.child a k)) with hp
  have hpos : ∀ k, 0 < p k := fun k => by
    obtain ⟨w, h1, -, h2, -⟩ := K.fine.good.node (P873.child a k)
    simp only [hp, h1]; exact h2
  set κ := (p N + p (N + 1)) / 2 with hκ
  have k1 : κ < p N := by have := anti (Nat.lt_succ_self N); simp only [hκ]; change p (N + 1) < p N at this; linarith
  have k2 : p (N + 1) < κ := by have := anti (Nat.lt_succ_self N); simp only [hκ]; change p (N + 1) < p N at this; linarith
  have k0 : 0 < κ := (hpos _).trans k2
  have cuts : ∀ k, ∃ I, Cuts x a k I := fun k => by obtain ⟨I, -, -, -, hI⟩ := P1483.kid_step g hF hv k; exact ⟨I, hI⟩
  choose I hI using cuts
  -- sizes of the first children
  have big : ∀ᶠ j in atTop, ∀ k ≤ N, ∀ d, finiteCaller (x j) (P873.child a k) = some d → κ * P j < d.disk.filling.1 := by
    refine (Filter.eventually_all_finite (finite_Iic N)).2 fun k (hk : k ≤ N) => ?_
    filter_upwards [(perim_lim g K.fine (P873.child a k)).eventually_const_lt (k1.trans_le (anti.antitone hk)), (show Tendsto P atTop atTop from g.scale).eventually_gt_atTop 0]
      with j h1 h2 d hd
    simp only [P594.diskPerimeter, hd] at h1
    exact (lt_div_iff₀ h2).1 h1
  have small : ∀ᶠ j in atTop, ∀ d, finiteCaller (x j) (P873.child a (N + 1)) = some d → (d.disk.filling.1 : ℝ) < κ * P j := by
    filter_upwards [(perim_lim g K.fine (P873.child a (N + 1))).eventually_lt_const k2, (show Tendsto P atTop atTop from g.scale).eventually_gt_atTop 0] with j h1 h2 d hd
    simp only [P594.diskPerimeter, hd] at h1
    exact (div_lt_iff₀ h2).1 h1
  have strict : ∀ᶠ j in atTop, ∀ k ≤ N, ∀ k' ≤ N, k < k' → ∀ d d', finiteCaller (x j) (P873.child a k) = some d →
      finiteCaller (x j) (P873.child a k') = some d' → d'.disk.filling.1 < d.disk.filling.1 := by
    refine (Filter.eventually_all_finite (finite_Iic N)).2 fun k _ => (Filter.eventually_all_finite (finite_Iic N)).2 fun k' _ => ?_
    by_cases h : k < k'
    · filter_upwards [(perim_lim g K.fine (P873.child a k')).eventually_lt (perim_lim g K.fine (P873.child a k)) (anti h),
        (show Tendsto P atTop atTop from g.scale).eventually_gt_atTop 0] with j h1 h2 _ d d' hd hd'
      simp only [P594.diskPerimeter, hd, hd'] at h1
      exact_mod_cast (div_lt_div_iff_of_pos_right h2).1 h1
    · exact .of_forall fun _ h' => absurd h' h
  have side : ∀ᶠ j in atTop, ∀ k ≤ N, (A k ↔ f j ≤ I k j) := by
    refine (Filter.eventually_all_finite (finite_Iic N)).2 fun k _ => ?_
    rcases kept_or K hv hf k (hI k) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2.mono fun j h => ⟨fun _ => h, fun _ => h1⟩
    · exact h2.mono fun j h => ⟨fun h' => absurd h' h1, fun h' => absurd h (not_lt.2 h')⟩
  have cut' : ∀ᶠ j in atTop, ∀ k ≤ N, ∃ ev d, (requestTrace (x j) a)[I k j]? = some ev ∧ finiteCaller (x j) a = some d ∧
      finiteCaller (x j) (P873.child a k) = some (detachedCaller (x j).2.1 d ev) := (Filter.eventually_all_finite (finite_Iic N)).2 fun k _ => hI k
  obtain ⟨B, hB⟩ := P1696.kids_bounded g hv k0
  have last := survivor_small (p := seqData P x t H) (a := a) g.scale K.fine.good hv (g.node a) k0
  have tail := stop_early K hv hf early
  filter_upwards [tail, big, small, strict, side, cut', hB, last, hF (P873.child a (N + 1))]
    with j q0 q2 q3 q4 q5 q6 q7 q8 ⟨d1, hd1, _⟩ ca z hca hz
  have hd1 : finiteCaller (x j) (P873.child a (N + 1)) = some d1 := hd1
  have hcv := P964.finite_valid hca
  have htr : requestTrace (x j) a = callerTrace (x j).2.1 ca := by simp [requestTrace, hca]
  obtain ⟨g1, g2, g3⟩ := P1579.stopped_all hcv hz
  have g4 := P1579.stopped_tail hcv hz
  have hlen : f j < (callerTrace (x j).2.1 ca).length := htr ▸ q0
  obtain ⟨u, hu⟩ : ∃ u, (P1291.stopped (x := (x j).2.1) ca z).target (x j).2.1 = some u := by
    have h0 : ca.target (x j).2.1 ≠ none := fun h => by
      have h1 : callerTrace (x j).2.1 ca = [] := by simp [callerTrace, h]
      rw [h1] at hlen; simp at hlen
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 h0
    exact ⟨u, (g1 h0).trans hu⟩
  have hdisk := fun {d} => P1694.last_disk hcv hz hu hlen (d := d)
  set l := f j
  set E := P1291.stopped (x := (x j).2.1) ca z
  have hκP : 0 < κ * P j := mul_pos k0 (zero_lt_one.trans (K.big j))
  -- the first children, as a list
  have hkid : ∀ k ≤ N, ∃ d, finiteCaller (x j) (P873.child a k) = some d := fun k hk => by obtain ⟨_, _, -, -, h⟩ := q6 k hk; exact ⟨_, h⟩
  have hnth : ∀ q ≤ r, Nat.nth A q ≤ N := fun q hq => hmono.monotone hq
  let F : ℕ → FanCaller (ST1.representative (x j).2.1.1.1) := fun k => (finiteCaller (x j) (P873.child a k)).getD E
  have hf' : ∀ k ≤ N, finiteCaller (x j) (P873.child a k) = some (F k) := fun k hk => by obtain ⟨d, hd⟩ := hkid k hk; simp only [F, hd, Option.getD_some]
  let L := (List.range (r + 1)).map fun q => F (Nat.nth A q)
  have hLp : L.Pairwise fun u w => u.disk.filling.1 > w.disk.filling.1 := by
    refine List.pairwise_map.2 (List.pairwise_lt_range.imp_of_mem fun {q q'} hq hq' h => ?_)
    have hq := hnth q (by have := List.mem_range.1 hq; omega)
    have hq' := hnth q' (by have := List.mem_range.1 hq'; omega)
    exact q4 _ hq _ hq' (hmono h) _ _ (hf' _ hq) (hf' _ hq')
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
        exact ⟨q, Nat.lt_succ_of_le (hmono.le_iff_le.1 hkN), Option.some.inj ((hf' _ hkN).symm.trans hk)⟩
      · rintro ⟨q, hq, rfl⟩
        have hqN := hnth q (by omega)
        obtain ⟨ev, d', r1, r2, r3⟩ := q6 _ hqN
        cases hca.symm.trans r2
        have h1 := Option.some.inj ((hf' _ hqN).symm.trans r3)
        refine ⟨⟨ev, ?_, h1.symm⟩, q2 _ hqN _ (hf' _ hqN)⟩
        have h2 : l ≤ I (Nat.nth A q) j := (q5 _ hqN).1 (Nat.nth_mem_of_infinite hinf q)
        refine List.mem_of_getElem? (i := I (Nat.nth A q) j - l) ?_
        rw [List.getElem?_drop, Nat.add_sub_cancel' h2, ← htr]; exact r1
  refine ⟨F N, ?_, hf' N le_rfl⟩
  have := P1693.rank_eq (fun d : FanCaller (ST1.representative (x j).2.1.1.1) => d.disk.filling.1) (κ * P j) hperm (hLp.imp fun h => .inr h) (r := r) (by simp [L])
  refine this.trans ?_
  simp [L, hN]

end
end CriticalFK.P1471
#print axioms CriticalFK.P1471.kid_ev
