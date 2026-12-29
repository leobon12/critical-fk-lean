import CriticalFK.P2078Limits
import CriticalFK.P2067Defs

/-! P2078, part 2: what other pieces need besides the exact limits, at ONE good sample. Arbitrary steps (a jump may fall on an end: `window_loose`, `rest_loose`, with the lower bounds `window_lower`,
`rest_lower` of part 1), disks at time 0 (`rest_zero`, `caller_limit`), the point before a jump (`point_limit`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2078
open S08 I01 P1153 P1374 P1823 P1847
open P2036 (nd)
open P598 (core rest kid BornAt nodeAt lifeOf)
open P1587 (rawCore)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

theorem upper_mono {A B : ℕ → Set ST1.Sphere} (h : ∀ᶠ j in atTop, A j ⊆ B j) : spatialUpperLimit A ⊆ spatialUpperLimit B := by
  obtain ⟨n, hn⟩ := eventually_atTop.1 h
  refine fun z hz => mem_iInter.2 fun k => closure_mono (iUnion₂_subset fun j hj => ?_) (mem_iInter.1 hz (max k n))
  exact (hn j ((le_max_right _ _).trans hj)).trans (subset_biUnion_of_mem (u := B) (show j ∈ {j | j ≥ k} from (le_max_left _ _).trans hj))

theorem kidsRaw_mono (a : S12.Address) {Q Q' : ℝ≥0 → Prop} (h : ∀ σ, Q σ → Q' σ) : kidsRaw x ω a Q ⊆ kidsRaw x ω a Q' :=
  biUnion_subset_biUnion_left fun _ ⟨k, σ, b, b1⟩ => ⟨k, σ, b, h σ b1⟩

/-- Every time is a stop, in both roles. -/
theorem stop_exists (S : P1860.Fit x ω) (a : S12.Address) (r : ℕ) (s : ℝ≥0) : ∃ f : ℕ → ℕ, Stop x.primary ω a (nd (surfaceInput x ω) a) r f s := by
  have g := S.sam.fine.base
  have F := P2066.facts_of S
  have hv := F.tree.node a
  have hT := P1153.T_atTop g.scale
  by_cases h0 : G (path (nd (surfaceInput x ω) a)) s = 0
  · refine ⟨fun j => ⌊T x.primary j * s⌋₊, ?_, fun h => absurd h0 h⟩
    exact ((tendsto_nat_floor_mul_div_atTop (R := ℝ) s.2).comp hT).congr fun j => by simp [mul_comm]
  · obtain ⟨I, n, hI, -⟩ := jump_kid g hv (P2066.top_life (F.tree.top a) (F.tree.last a s h0)) h0
    refine ⟨fun j => I j + r, ?_, fun _ => ⟨I, hI, .of_forall fun j => rfl⟩⟩
    have h1 := (at_tendsto g hv hI).add ((tendsto_const_nhds (x := (r : ℝ))).div_atTop hT)
    rw [add_zero] at h1
    exact h1.congr fun j => by change (I j : ℝ) / T x.primary j + r / T x.primary j = _; rw [← add_div]; push_cast; rfl

/-- A stop before a sequence of steps (or time 0). -/
theorem stop_before (S : P1860.Fit x ω) (a : S12.Address) {f : ℕ → ℕ} {s : ℝ} (hf : Tendsto (fun j => (f j : ℝ) / F05.peelingTime (x.primary.scale j)) atTop (𝓝 s)) {s₀ : ℝ≥0}
    (h : (s₀ : ℝ) < s ∨ s₀ = 0) : ∃ f', Stop x.primary ω a (nd (surfaceInput x ω) a) 1 f' s₀ ∧ ∀ᶠ j in atTop, f' j ≤ f j := by
  rcases h with h | rfl
  · obtain ⟨f', hf'⟩ := stop_exists S a 1 s₀
    exact ⟨f', hf', (lt_ev S.sam.fine.base tendsto_id hf'.1 hf h).mono fun j h => h.le⟩
  · exact ⟨fun _ => 0, ⟨by simp, fun h => absurd (G_zero _) h⟩, .of_forall fun j => Nat.zero_le _⟩

/-- **Upper bound for windows, all steps**: the limit lies in the span of every larger interval. Then a jump may fall on an end, and `s = t` or `t < s` is allowed. -/
theorem window_loose (S : P1860.Fit x ω) {A : Parts x.primary ω} {a : S12.Address} {f h : ℕ → ℕ} {s t : ℝ} {s₀ t₀ : ℝ≥0} (h0 : s₀ < t₀)
    (hs : (s₀ : ℝ) < s ∨ s₀ = 0) (ht : t < t₀) (hl : (t₀ : ℝ≥0∞) ≤ life (nd (surfaceInput x ω) a))
    (hf : Tendsto (fun j => (f j : ℝ) / F05.peelingTime (x.primary.scale j)) atTop (𝓝 s)) (hh : Tendsto (fun j => (h j : ℝ) / F05.peelingTime (x.primary.scale j)) atTop (𝓝 t))
    (hA : ∀ᶠ j in atTop, A j ⊆ exploredCell (x.primary.finite j ω) a (f j) (h j)) :
    spatialUpperLimit (fun j => gaugePlacement .marks x ω j '' A j) ⊆ P1996.span (surfaceInput x ω) a s₀ t₀ := by
  obtain ⟨f', hf', c1⟩ := stop_before S a hf hs
  obtain ⟨h', hh'⟩ := stop_exists S a 0 t₀
  have c2 := lt_ev S.sam.fine.base tendsto_id hh hh'.1 ht
  refine window_upper S h0 (by have := ENNReal.toReal_mono ((P2066.facts_of S).tree.top a) hl; exact this) hf' hh' ?_
  filter_upwards [hA, c1, c2] with j r1 r2 r3
  rintro y hy
  obtain ⟨i, e, q1, q2, q3⟩ := r1 hy
  exact ⟨i, e, r2.trans q1, q2.trans r3, q3⟩

/-- An earlier state is there if a later one is. -/
theorem state_earlier {y : PalmSample} {a : S12.Address} {l i : ℕ} (hli : l ≤ i) {z} (hz : requestState y a i = some z) : ∃ w, requestState y a l = some w := by
  cases hc : finiteCaller y a with
  | none => simp [requestState, hc] at hz
  | some c =>
    rcases Nat.eq_zero_or_pos l with rfl | h0
    · exact ⟨P873.birth _ c, by simp [requestState, hc, P873.birth]⟩
    · simp only [requestState, hc, Option.bind_eq_bind, Option.bind_some, (h0.trans_le hli).ne', ite_false] at hz
      obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.1 hz
      have h1 := (List.getElem?_eq_some_iff.1 he).1
      have h2 : l - 1 < (callerTrace y.2.1 c).length := by omega
      exact ⟨((callerTrace y.2.1 c)[l-1]).after, by simp [requestState, hc, h0.ne', List.getElem?_eq_getElem h2]⟩

/-- **Upper bound for remaining cells, all steps.** -/
theorem rest_loose (S : P1860.Fit x ω) {A : Parts x.primary ω} {a : S12.Address} {f : ℕ → ℕ} {s : ℝ} {s₀ : ℝ≥0} (hs : (s₀ : ℝ) < s ∨ s₀ = 0) (hl : (s₀ : ℝ≥0∞) < life (nd (surfaceInput x ω) a))
    (hf : Tendsto (fun j => (f j : ℝ) / F05.peelingTime (x.primary.scale j)) atTop (𝓝 s))
    (hA : ∀ᶠ j in atTop, ∃ y, requestState (x.primary.finite j ω) a (f j) = some y ∧ A j ⊆ y.disk.cell) :
    spatialUpperLimit (fun j => gaugePlacement .marks x ω j '' A j) ⊆ rest .marks (surfaceInput x ω) a s₀ := by
  obtain ⟨f', hf', c1⟩ := stop_before S a hf hs
  obtain ⟨n, hn⟩ := P1640.name_exists (P1160.present_all S.sam.fine.good) S.sam.fine.requests a
  refine rest_upper S (by have := (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top ((P2066.facts_of S).tree.top a)).2 hl; exact this) hf' ?_
  filter_upwards [hA, c1, hn] with j ⟨y, r1, r1'⟩ r2 r3
  obtain ⟨w, hw⟩ := state_earlier r2 r1
  exact ⟨w, hw, r1'.trans (P1484.state_cover r3 r2 hw r1).1⟩

/-! ### Disks at time 0 -/

/-- The cells of a caller, in the chart `marks`, converge to the core. -/
theorem core_limit (S : P1860.Fit x ω) (a : S12.Address) :
    spatialUpperLimit (fun j => gaugePlacement .marks x ω j '' ((finiteCaller (x.primary.finite j ω) a).map (·.disk.cell)).getD ∅) = core .marks (surfaceInput x ω) a := by
  rw [P591.gaugePlacement_image, core_chart, ← cell_limit S a]
  congr 2
  funext j
  unfold finitePrimaryCell
  cases finiteCaller (x.primary.finite j ω) a with
  | none => exact image_empty _
  | some c => rfl

/-- **What is left of a caller at time 0 is its core.** -/
theorem rest_zero (S : P1860.Fit x ω) (a : S12.Address) : rest .marks (surfaceInput x ω) a 0 = core .marks (surfaceInput x ω) a := by
  rw [← core_limit S a]
  have F := P2066.facts_of S
  have hG := P1160.node_good S.sam.fine.good (F.tree.node a)
  refine ((limits_of S _ a 0 0).2 ⟨_, fun _ => 0, 0, F.tree.node a, rfl, ?_, ⟨by simp, fun h => absurd (G_zero _) h⟩, ?_⟩).symm
  · exact ENNReal.toReal_pos hG.life_pos.ne' hG.life_top
  · filter_upwards [S.sam.fine.full a] with j ⟨c, hc, _⟩
    refine ⟨P873.birth _ c, by simp [requestState, hc, P873.birth], ?_⟩
    rw [hc]; rfl

/-- **The disk of a named caller** (`P1995.callerAt`) converges to what is left of the tree address at time 0. -/
theorem caller_limit (S : P1860.Fit x ω) {A a : S12.Address} (hf : P873.Follows x.primary ω A a) : P1995.callerAt x ω A = rest .marks (surfaceInput x ω) a 0 := by
  rw [rest_zero S, ← core_limit S]
  have e : ∀ᶠ j in atTop, gaugePlacement .marks x ω j '' ((mosaicCaller (x.primary.finite j ω) A).map (·.disk.cell)).getD ∅ =
      gaugePlacement .marks x ω j '' ((finiteCaller (x.primary.finite j ω) a).map (·.disk.cell)).getD ∅ := hf.mono fun j hj => by rw [hj]
  exact (upper_mono (e.mono fun j h => h.le)).antisymm (upper_mono (e.mono fun j h => h.ge))

/-- **The disk behind the step of a birth** converges to what is left of the child at time 0. -/
theorem child_limit (S : P1860.Fit x ω) {A : Parts x.primary ω} {a : S12.Address} {i : ℕ} {k : Fin 2} {τ : ℝ≥0} (h : BornAt (surfaceInput x ω) a i k τ) {I : ℕ → ℕ}
    (hI : P1374.At x.primary ω a (nd (surfaceInput x ω) a) I τ) (hA : ∀ᶠ j in atTop, ∀ e, (requestTrace (x.primary.finite j ω) a)[I j]? = some e → A j = e.child.cell) :
    spatialUpperLimit (fun j => gaugePlacement .marks x ω j '' A j) = rest .marks (surfaceInput x ω) (kid a i) 0 := by
  obtain ⟨K, hK, hk⟩ := kid_of S h
  rw [rest_zero S, ← core_limit S, P2066.kid_child]
  have e : ∀ᶠ j in atTop, gaugePlacement .marks x ω j '' A j =
      gaugePlacement .marks x ω j '' ((finiteCaller (x.primary.finite j ω) (P873.child a i)).map (·.disk.cell)).getD ∅ := by
    filter_upwards [hA, hk, hI.same S.sam.fine.base ((P2066.facts_of S).tree.node a) hK] with j r1 ⟨e, c, q1, q2, q3⟩ r2
    rw [r1 e (r2 ▸ q1), q3]
    simp only [Option.map_some, Option.getD_some, P505.detachedCaller_disk]
  exact (upper_mono (e.mono fun j h => h.le)).antisymm (upper_mono (e.mono fun j h => h.ge))

theorem core_nonempty (S : P1860.Fit x ω) (a : S12.Address) : (rawCore (surfaceInput x ω) a).Nonempty := by
  rw [← cell_limit S a]
  refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ (fun k => ?_) (fun k => ?_) isClosed_closure.isCompact (fun k => isClosed_closure)
  · exact closure_mono (biUnion_subset_biUnion_left fun j (h : k + 1 ≤ j) => (Nat.le_succ k).trans h)
  · obtain ⟨j, ⟨c, hc, -⟩, hj⟩ := ((S.sam.fine.full a).and (eventually_ge_atTop k)).exists
    obtain ⟨q, hq⟩ := P1374.cell_nonempty c.disk
    exact Nonempty.closure ⟨x.primary.placement ω j q, mem_iUnion₂.2 ⟨j, hj, by show _ ∈ finitePrimaryCell x.primary ω j a; unfold finitePrimaryCell; rw [hc]; exact mem_image_of_mem _ hq⟩⟩

/-! ### The point before a jump -/

/-- **The active edge before a jump converges to the point `tip`**, without `LoopsFit`. -/
theorem point_limit (S : P1860.Fit x ω) {A : Parts x.primary ω} {a : S12.Address} {τ : ℝ≥0} (hF : FollowsPoint x.primary ω A a τ) :
    spatialUpperLimit (fun j => gaugePlacement .marks x ω j '' A j) = P2067.tip (surfaceInput x ω) a τ ∧ ∃ w, P2067.tip (surfaceInput x ω) a τ = {w} := by
  have F := P2066.facts_of S
  have hv := F.tree.node a
  obtain ⟨v, I, τ', hv', e1, hτ, h1, hI, hz⟩ := hF
  obtain rfl : τ = τ' := NNReal.eq e1
  obtain rfl : nd (surfaceInput x ω) a = v := Sum.inr.inj (hv.symm.trans hv')
  have H := S.sam.fine
  have h0 : 0 < τ := pos_iff_ne_zero.2 fun h => h1 (h ▸ G_zero _)
  obtain ⟨n, hn⟩ := P1640.name_exists (P1160.present_all H.good) H.requests a
  have hK := at_tendsto H.base hv hI
  have hT := T_atTop H.base.scale
  have touch : ∀ {σ : ℝ≥0} {K}, σ < τ → At x.primary ω a (nd (surfaceInput x ω) a) K σ → ∀ᶠ j in atTop, K j < I j ∧ ∀ z, requestState (x.primary.finite j ω) a (I j) = some z →
      ∃ y ∈ activeEdgeTrace z, y ∈ exploredCell (x.primary.finite j ω) a (K j) (I j) := by
    intro σ K hσ hKσ
    filter_upwards [hn, lt_ev H.base tendsto_id (at_tendsto H.base hv hKσ) hK (NNReal.coe_lt_coe.2 hσ)] with j hj hlt
    refine ⟨hlt, fun z hz => P1376.touch_run hj hlt ?_⟩
    simpa only [mosaicState, requestState, hj] using hz
  -- births just before the jump
  have births : ∀ u : ℝ, u < τ → ∃ i k σ, BornAt (surfaceInput x ω) a i k σ ∧ u < σ ∧ σ < τ := fun u hu => by
    obtain ⟨σ, h2, h3, h4⟩ := P1848.jump_before H hv h0 hτ.le hu
    obtain ⟨i, hi⟩ := F.tree.jump a σ h4
    obtain ⟨k, hk⟩ := F.born_of h4 hi
    exact ⟨i, k, σ, hk, h2, h3⟩
  have hne : ∀ᶠ j in atTop, (A j).Nonempty := by
    obtain ⟨i, k, σ, h2, -, h3⟩ := births (τ - 1) (by linarith)
    obtain ⟨K, hk⟩ := kid_of S h2
    filter_upwards [hz, touch h3 hk.1] with j ⟨z, z1, z2⟩ ⟨_, h4⟩
    obtain ⟨y, hy, -⟩ := h4 z z1
    exact ⟨y, z2 ▸ hy⟩
  let W : ℕ → Set ST1.Sphere := fun m => kidsRaw x ω a fun σ => (τ : ℝ) - 1 / ((m : ℝ) + 1) < σ ∧ σ < τ
  have hWanti : Antitone W := fun m m' h => biUnion_subset_biUnion_left fun i ⟨k, σ, b, b1, b2⟩ =>
    ⟨k, σ, b, lt_of_le_of_lt (by gcongr) b1, b2⟩
  obtain ⟨w, w1, w2⟩ := P1848.nest hWanti (fun m => by
      obtain ⟨i, k, σ, b, b1, b2⟩ := births (τ - 1 / ((m : ℝ) + 1)) (by have := Nat.one_div_pos_of_nat (α := ℝ) (n := m); linarith)
      obtain ⟨y, hy⟩ := core_nonempty S (kid a i)
      exact ⟨y, mem_iUnion₂.2 ⟨i, ⟨k, σ, b, b1, b2⟩, hy⟩⟩) (S := A) (f := fun j y => x.primary.placement ω j y) hne (by
    intro ε hε
    obtain ⟨δ, hδ, hrun⟩ := run_small H.base hv H.sweep (show 0 < ε / 4 by positivity) τ
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    refine ⟨m, fun z hz' => ?_⟩
    obtain ⟨i, ⟨k, σ, b, b1, b2⟩, hc⟩ := mem_iUnion₂.1 hz'
    obtain ⟨K, hKσ, hkid⟩ := kid_of S b
    have h5 := touch b2 hKσ
    have hd : |(σ : ℝ) - τ| < δ := by
      have := NNReal.coe_lt_coe.2 b2
      rw [abs_lt]; constructor <;> linarith
    have hprev : Tendsto (fun j => ((I j - 1 : ℕ) : ℝ) / T x.primary j) atTop (𝓝 (τ : ℝ)) := by
      have h6 := hK.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hT)
      rw [sub_zero] at h6
      refine h6.congr' (h5.mono fun j hj => ?_)
      have h7 : 1 ≤ I j := by have := hj.1; omega
      change _ = ((I j - 1 : ℕ) : ℝ) / T x.primary j
      rw [Nat.cast_sub h7, Nat.cast_one, sub_div]
    have h6 := hrun σ hd atTop id (fun j => I j - 1) K I tendsto_id hprev (at_tendsto H.base hv hKσ) (fun _ => hI)
      (h5.mono fun j hj _ => Or.inl (by have := hj.1; simp only [id]; omega))
    filter_upwards [h5, h6, hz, H.flags (ε / 8) (by positivity), hkid, core_near S _ hc (show 0 < ε / 4 by positivity)]
      with j ⟨h7, h8⟩ h9 ⟨z₀, z1, z2⟩ hfl ⟨e, c, q1, q2, q3⟩ ⟨y', r1, r2⟩ y hy
    obtain ⟨y₀, h10, h11⟩ := h8 z₀ z1
    have e1 : min (I j - 1) (K j) = K j := by omega
    have e2 : max (I j - 1) (K j) + 1 = I j := by omega
    simp only [id, e1, e2] at h9
    rw [z2] at hy
    rw [P2066.kid_child, kid_cell q3] at r1
    obtain ⟨p, hp, rfl⟩ := r1
    have d1 := P873.active_small (x.primary.placement ω j) (show 2 * (ε / 8) ≤ ε / 4 by linarith) hfl z₀ _ (mem_image_of_mem _ hy) _ (mem_image_of_mem _ h10)
    have d2 := h9 _ (mem_image_of_mem _ h11) _ (mem_image_of_mem _ (show p ∈ exploredCell (x.primary.finite j ω) a (K j) (I j) from
      ⟨K j, e, le_rfl, h7, q1, Or.inl hp⟩))
    rw [dist_comm] at r2
    linarith [dist_triangle4 (x.primary.placement ω j y) (x.primary.placement ω j y₀) (x.primary.placement ω j p) z])
  have htip : P2067.tip (surfaceInput x ω) a τ = {Φ x ω w} := by
    have e : ∀ s : ℝ≥0, P1996.span (surfaceInput x ω) a s τ = Φ x ω '' closure (kidsRaw x ω a fun σ => s < σ ∧ σ < τ) := fun s => kids_chart (x := x) a _
    have h2 : w ∈ ⋂ m, closure (W m) := w1 ▸ rfl
    ext z
    simp only [P2067.tip, mem_iInter, mem_singleton_iff]
    constructor
    · intro h
      have h3 : (Φ x ω).symm z ∈ ⋂ m, closure (W m) := mem_iInter.2 fun m => by
        have hlt : ((τ : ℝ) - 1 / ((m : ℝ) + 1)).toNNReal < τ := by
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal']
          exact max_lt (by have := Nat.one_div_pos_of_nat (α := ℝ) (n := m); linarith) (NNReal.coe_pos.2 h0)
        have h4 := h _ hlt
        rw [e] at h4
        obtain ⟨u, hu, rfl⟩ := h4
        rw [(Φ x ω).symm_apply_apply]
        exact closure_mono (kidsRaw_mono a fun σ b => ⟨(Real.le_coe_toNNReal _).trans_lt (NNReal.coe_lt_coe.2 b.1), b.2⟩) hu
      rw [w1] at h3
      rw [← mem_singleton_iff.1 h3, (Φ x ω).apply_symm_apply]
    · rintro rfl s (hs : s < τ)
      rw [e]
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 (NNReal.coe_lt_coe.2 hs))
      refine mem_image_of_mem _ (closure_mono (kidsRaw_mono a fun σ b => ⟨?_, b.2⟩) (mem_iInter.1 h2 m))
      rw [← NNReal.coe_lt_coe]; linarith [b.1]
  refine ⟨?_, _, htip⟩
  rw [htip, P591.gaugePlacement_image, ← image_singleton]
  congr 1
  refine Subset.antisymm (fun z hz' => ?_) (singleton_subset_iff.2 (mem_iInter.2 fun k => Metric.mem_closure_iff.2 fun ε hε => ?_))
  · refine mem_singleton_iff.2 (dist_le_zero.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (w2 (ε / 2) (half_pos hε))
    obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 (mem_iInter.1 hz' N) (ε / 2) (half_pos hε)
    simp only [mem_iUnion] at hy
    obtain ⟨j, hj, y, hy, rfl⟩ := hy
    linarith [dist_triangle z (x.primary.placement ω j y) w, hN j hj y hy]
  · obtain ⟨j, ⟨y, hy⟩, h3, h4⟩ := (hne.and ((w2 ε hε).and (eventually_ge_atTop k))).exists
    exact ⟨_, mem_iUnion₂.2 ⟨j, h4, mem_image_of_mem _ hy⟩, by rw [dist_comm]; exact h3 y hy⟩

end CriticalFK.P2078
#print axioms CriticalFK.P2078.window_loose
#print axioms CriticalFK.P2078.rest_loose
#print axioms CriticalFK.P2078.caller_limit
#print axioms CriticalFK.P2078.point_limit
#print axioms CriticalFK.P2078.child_limit
