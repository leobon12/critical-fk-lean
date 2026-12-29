import CriticalFK.P1732Geo
import CriticalFK.P1702Plan
import CriticalFK.P1479

/-! P1732: **`P1702.Gap5`**. Along an ultrafilter of sizes a loop which is neither central nor around a disk at a fixed positive address goes down from
each cell to one of its children: a step which is not at a jump of the limit takes off a small set, and so does everything after a late time. Cells of a
late generation are small. No hypotheses. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1732
open I01 S48 P1637 P1702 P1153 P1374

section one
variable {Ω Z Y : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Y] {T : TreeSpace Ω}
  {Φ : FanSpace T Z} {x : RawSurfaceData Y} {q : Y → Core Z} {e : Y → Bool → S08.SphereClosureMap} {y : Y}

/-- A placed loop in a small set is small. -/
theorem diam_le {j : ℕ} {c : P1655.Ring (x.primary.finite j y)} {S : Set _}
    (hS : ST1.interfaceTrace (P1655.rep (x.primary.finite j y)).1.val (P1655.rep (x.primary.finite j y)).2 c ⊆ S) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ u ∈ x.primary.placement y j '' S, ∀ v ∈ x.primary.placement y j '' S, dist u v ≤ ε) :
    (placedLoop x y j c).diameter ≤ ε := by
  unfold ST3.Loop.diameter placedLoop
  rw [ST3.trace_loopOf]
  refine (congrArg diam (P1656.loopH_range (x.primary.finite j y) (x.primary.placement y j) c)).trans_le ?_
  exact diam_le_of_forall_dist_le hε.le fun u hu v hv => h u (image_mono hS hu) v (image_mono hS hv)

/-- The loop runs in the disk at A. -/
def Inside (x : RawSurfaceData Y) (y : Y) (A : S12.Address) (j : ℕ) (c : P1655.Ring (x.primary.finite j y)) : Prop :=
  ∃ d, finiteCaller (x.primary.finite j y) A = some d ∧ In c d.disk

/-- **One generation.** -/
theorem go_down (h : Ready Φ x q e y) {ε : ℝ} (hε : 0 < ε) {V : Ultrafilter ℕ} {J : ℕ → ℕ} (hJ : Tendsto J V atTop)
    {c : ∀ N, P1655.Ring (x.primary.finite (J N) y)} (hbig : ∀ N, ε < (placedLoop x y (J N) (c N)).diameter)
    (hF : ∀ s a, a ≠ [] → Φ.positive ((q y).2.2 s) a = true →
      ∀ᶠ N in (V : Filter ℕ), c N ≠ around (x.primary.finite (J N) y) (sideAddress s a))
    {s : Bool} {a : List ℕ} (ha : ∀ᶠ N in (V : Filter ℕ), Inside x y (sideAddress s a) (J N) (c N)) :
    ∃ i, ∀ᶠ N in (V : Filter ℕ), Inside x y (sideAddress s (a ++ [i])) (J N) (c N) := by
  have g : Base (oneOf Φ x q e y) () := base_of h.start h.tame.typ h.seen h.mesh h.requests
  obtain ⟨hM, hE, -⟩ := P1179.one_mesh_iff.1 h.mesh
  have hT := T_atTop g.scale
  obtain ⟨v, hv⟩ : ∃ v, ((oneOf Φ x q e y).limit ()).tree (sideAddress s a) = .inr v :=
    present g ((h.placed.callers 1 one_pos s a).mono fun j ⟨d, hd, _⟩ => ⟨d, hd⟩).frequently
  obtain ⟨hfin, t, ht0, ht, hend⟩ := hE (sideAddress s a) ε hε v hv
  have ht' : t < (life v).toReal := (ENNReal.ofReal_lt_iff_lt_toReal ht0.le hfin).1 ht
  -- the loop is taken before the late time
  have hit : ∀ᶠ N in (V : Filter ℕ), ∃ i : ℕ, (i : ℝ) < t * P1153.T (oneOf Φ x q e y) (J N) ∧
      ∃ ev, (requestTrace (x.primary.finite (J N) y) (sideAddress s a))[i]? = some ev ∧ P872.Exact ev.child ∧
        Taken (x.primary.finite (J N) y) (sideAddress s a) (c N) i ev := by
    filter_upwards [ha, hJ.eventually hend, hJ.eventually (hT.eventually_gt_atTop 0),
      hJ.eventually ((node_parts g.scale hv (g.node _) (g.life _ v hv)).2.1.eventually_const_lt ht')] with N ⟨d, h1, h2⟩ h3 h4 h5
    rw [lt_div_iff₀ h4] at h5
    rcases follow h1 h2 ⌈t * P1153.T (oneOf Φ x q e y) (J N)⌉₊ with ⟨i, hi, h6⟩ | h6
    · exact ⟨i, Nat.lt_ceil.1 hi, h6⟩
    · exfalso
      obtain ⟨z, hz⟩ : ∃ z, requestState (x.primary.finite (J N) y) (sideAddress s a) ⌈t * P1153.T (oneOf Φ x q e y) (J N)⌉₊ = some z := by
        have h7 : ⌈t * P1153.T (oneOf Φ x q e y) (J N)⌉₊ ≤ (requestTrace (x.primary.finite (J N) y) (sideAddress s a)).length :=
          Nat.ceil_le.2 h5.le
        have h8 : 0 < ⌈t * P1153.T (oneOf Φ x q e y) (J N)⌉₊ := Nat.ceil_pos.2 (mul_pos ht0 h4)
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h8.ne'
        rw [hm] at h7 ⊢
        have h9 : requestState (x.primary.finite (J N) y) (sideAddress s a) (m + 1) =
            ((requestTrace (x.primary.finite (J N) y) (sideAddress s a))[m]?).map (·.after) := by simp [requestState, requestTrace, h1]
        exact ⟨_, by rw [h9, List.getElem?_eq_getElem (show m < _ from h7)]; rfl⟩
      obtain ⟨h7, h8⟩ := h6 z hz
      exact absurd (hbig N) (not_lt.2 (diam_le (trace_cell h7 h8) hε fun u hu v hv => (h3 _ z (Nat.le_ceil _) hz u hu v hv).le))
  have hex : ∀ N, ∃ i : ℕ, (∃ i : ℕ, (i : ℝ) < t * P1153.T (oneOf Φ x q e y) (J N) ∧
      ∃ ev, (requestTrace (x.primary.finite (J N) y) (sideAddress s a))[i]? = some ev ∧ P872.Exact ev.child ∧
        Taken (x.primary.finite (J N) y) (sideAddress s a) (c N) i ev) → (i : ℝ) < t * P1153.T (oneOf Φ x q e y) (J N) ∧
      ∃ ev, (requestTrace (x.primary.finite (J N) y) (sideAddress s a))[i]? = some ev ∧ P872.Exact ev.child ∧
        Taken (x.primary.finite (J N) y) (sideAddress s a) (c N) i ev := fun N => by
    by_cases hN : ∃ i : ℕ, (i : ℝ) < t * P1153.T (oneOf Φ x q e y) (J N) ∧
      ∃ ev, (requestTrace (x.primary.finite (J N) y) (sideAddress s a))[i]? = some ev ∧ P872.Exact ev.child ∧
        Taken (x.primary.finite (J N) y) (sideAddress s a) (c N) i ev
    · exact ⟨hN.choose, fun _ => hN.choose_spec⟩
    · exact ⟨0, fun h => absurd h hN⟩
  choose i hi using hex
  replace hit := hit.mono fun N hN => hi N hN
  -- its time in the limit
  obtain ⟨θ', hθ1, hθ⟩ : ∃ θ ∈ Icc (0:ℝ) t, Tendsto (fun N => (i N : ℝ) / P1153.T (oneOf Φ x q e y) (J N)) V (𝓝 θ) := by
    refine isCompact_Icc.ultrafilter_le_nhds (V.map fun N => (i N : ℝ) / P1153.T (oneOf Φ x q e y) (J N)) (le_principal_iff.2 ?_)
    change ∀ᶠ N in (V : Filter ℕ), _ ∈ Icc (0:ℝ) t
    filter_upwards [hit, hJ.eventually (hT.eventually_gt_atTop 0)] with N h1 h2
    exact ⟨by positivity, (div_le_iff₀ h2).2 h1.1.le⟩
  lift θ' to ℝ≥0 using hθ1.1 with θ
  have htop : θ ≤ top v := by
    rw [top, ← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
    linarith [hθ1.2]
  obtain ⟨I, n, hI, hn⟩ : ∃ (I : ℕ → ℕ) (n : ℕ), (G (path v) θ ≠ 0 → At (oneOf Φ x q e y) () (sideAddress s a) v I θ) ∧ (G (path v) θ ≠ 0 →
      ∀ᶠ j in atTop, ∃ ev d, (requestTrace (x.primary.finite j y) (sideAddress s a))[I j]? = some ev ∧
        finiteCaller (x.primary.finite j y) (sideAddress s a) = some d ∧
        finiteCaller (x.primary.finite j y) (P873.child (sideAddress s a) n) = some (detachedCaller (x.primary.finite j y).2.1 d ev)) := by
    by_cases h0 : G (path v) θ = 0
    · exact ⟨fun _ => 0, 0, fun h => absurd h0 h, fun h => absurd h0 h⟩
    · obtain ⟨I, n, h1, h2⟩ := jump_kid g hv htop h0
      exact ⟨I, n, fun _ => h1, fun _ => h2⟩
  by_cases hA : ∀ᶠ N in (V : Filter ℕ), G (path v) θ ≠ 0 ∧ i N = I (J N)
  · -- the step is the jump: the loop is in the child, for the ring is at a positive address
    have h0 : G (path v) θ ≠ 0 := hA.exists.choose_spec.1
    refine ⟨n, ?_⟩
    have hpos : ∀ᶠ N in (V : Filter ℕ), ∀ ev, (requestTrace (x.primary.finite (J N) y) (sideAddress s a))[I (J N)]? = some ev →
        0 < ev.child.filling.1 := hJ.eventually (kid_pos g hv (hI h0) h0)
    have hor : ∀ᶠ N in (V : Filter ℕ), Inside x y (sideAddress s (a ++ [n])) (J N) (c N) ∨
        (Φ.positive ((q y).2.2 s) (a ++ [n]) = true ∧ c N = around (x.primary.finite (J N) y) (sideAddress s (a ++ [n]))) := by
      filter_upwards [hit, hA, hJ.eventually (hn h0), hpos, hJ.eventually (h.placed.callers 1 one_pos s (a ++ [n]))]
        with N ⟨_, ev, h1, _, h2⟩ ⟨_, h3⟩ ⟨ev', d, h4, h5, h6⟩ h7 ⟨d', h8, h9⟩
      rw [h3] at h1
      cases h1.symm.trans h4
      rw [P1479.child_address] at h6
      have h8' : finiteCaller (x.primary.finite (J N) y) (sideAddress s (a ++ [n])) = some d' := h8
      rcases h2 with h2 | ⟨⟨r, runs, h2⟩, _, h10⟩
      · exact .inl ⟨_, h6, by rwa [P505.detachedCaller_disk]⟩
      · refine .inr ⟨?_, ?_⟩
        · have h11 : d'.positive = Φ.positive ((q y).2.2 s) (a ++ [n]) := h9.2.2.2.2.1
          rw [← h11, Option.some.inj (h8'.symm.trans h6)]
          simp [detachedCaller, h2, freshCaller]
        · unfold around
          rw [h6]
          simp only [P505.detachedCaller_disk]
          exact (h10 (h7 _ h4)).symm
    rcases Ultrafilter.eventually_or.1 hor with h1 | h1
    · exact h1
    · obtain ⟨N, h2, h3⟩ := (h1.and (hF s (a ++ [n]) (by simp) h1.exists.choose_spec.1)).exists
      exact absurd h2.2 h3
  · -- a step which is not a jump takes off a small set
    exfalso
    have hne := Ultrafilter.eventually_not.2 hA
    obtain ⟨δ, hδ, hrun⟩ := run_small g hv hM hε θ
    have hsmall := hrun θ (by rwa [sub_self, abs_zero]) V J i i I hJ hθ hθ hI (hne.mono fun N h1 h2 => by
      rw [max_self, min_self]
      exact lt_or_gt_of_ne fun h3 => h1 ⟨h2, h3⟩)
    obtain ⟨N, h1, -, ev, h2, h3, h4⟩ := (hsmall.and hit).exists
    rw [max_self, min_self] at h1
    exact absurd (hbig N) (not_lt.2 (diam_le (taken_cell h2 h3 h4) hε fun u hu v hv => (h1 u hu v hv).le))

/-- **No large loop escapes.** -/
theorem none_left (h : Ready Φ x q e y) {ε : ℝ} (hε : 0 < ε) {V : Ultrafilter ℕ} {J : ℕ → ℕ} (hJ : Tendsto J V atTop)
    {c : ∀ N, P1655.Ring (x.primary.finite (J N) y)} (hbig : ∀ N, ε < (placedLoop x y (J N) (c N)).diameter)
    (hc : ∀ N, c N ≠ (markedLoop (x.primary.finite (J N) y)).loop)
    (hF : ∀ s a, a ≠ [] → Φ.positive ((q y).2.2 s) a = true →
      ∀ᶠ N in (V : Filter ℕ), c N ≠ around (x.primary.finite (J N) y) (sideAddress s a)) : False := by
  have key : ∀ n : ℕ, ∃ (s : Bool) (a : List ℕ), a.length = n ∧ ∀ᶠ N in (V : Filter ℕ), Inside x y (sideAddress s a) (J N) (c N) := by
    intro n
    induction n with
    | zero =>
      have h1 : ∀ᶠ N in (V : Filter ℕ), Inside x y (sideAddress false []) (J N) (c N) ∨ Inside x y (sideAddress true []) (J N) (c N) :=
        Eventually.of_forall fun N => by
          obtain ⟨pair, hp⟩ := (h.finite (J N)).cut
          refine (in_root hp (hc N)).imp (fun h => ⟨freshCaller _ pair.1 true, ?_, h⟩) (fun h => ⟨freshCaller _ pair.2 true, ?_, h⟩)
          · rw [P1374.side_caller, hp]; rfl
          · rw [P1374.side_caller, hp]; rfl
      rcases Ultrafilter.eventually_or.1 h1 with h1 | h1
      · exact ⟨false, [], rfl, h1⟩
      · exact ⟨true, [], rfl, h1⟩
    | succ n ih =>
      obtain ⟨s, a, h1, h2⟩ := ih
      obtain ⟨i, h3⟩ := go_down h hε hJ hbig hF h2
      exact ⟨s, a ++ [i], by simp [h1], h3⟩
  obtain ⟨D, hD⟩ := h.small (show 0 < ε / 4 by positivity)
  obtain ⟨s, a, h1, h2⟩ := key D
  obtain ⟨N, ⟨d, h3, h4⟩, d', h5, h6⟩ := (h2.and (hJ.eventually (h.placed.callers (ε / 4) (by positivity) s a))).exists
  cases Option.some.inj (h3.symm.trans h5)
  have near : ∀ u ∈ x.primary.placement y (J N) '' d.disk.cell, ∃ w ∈ P1701.shown Φ (q y).2 (e y) s a, dist u w < ε / 4 := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨w, hw, h7⟩ := h6.2.2.1 p hp
    exact ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, h7⟩
  refine absurd (hbig N) (not_lt.2 (diam_le (trace_cell (P872.exact_caller _ _ h3) h4) hε fun u hu v hv => ?_))
  obtain ⟨u', a1, a2⟩ := near u hu
  obtain ⟨v', b1, b2⟩ := near v hv
  have h7 := hD s a h1.ge u' a1 v' b1
  have h8 := dist_triangle4_right u v u' v'
  linarith

end one

/-- **`P1702.Gap5`**, without hypotheses. -/
theorem Gap5_of : CriticalFK.P1702.Gap5 := by
  intro Ω Z Y _ _ _ T Φ x q e y h ε hε
  by_contra hcon
  push Not at hcon
  let F : ℕ → Finset (Bool × List ℕ) := fun N => ((Finset.range N).preimage Encodable.encode Encodable.encode_injective.injOn).filter
    fun i => i.2 ≠ [] ∧ Φ.positive ((q y).2.2 i.1) i.2 = true
  have h1 : ∀ N, ∃ j ≥ N, ∃ c : P1655.Ring (x.primary.finite j y), c ≠ (markedLoop (x.primary.finite j y)).loop ∧
      (∀ i ∈ F N, c ≠ around (x.primary.finite j y) (sideAddress i.1 i.2)) ∧ ε < (placedLoop x y j c).diameter := fun N => by
    obtain ⟨j, hj, h2⟩ := frequently_atTop.1 (hcon (F N) fun i hi => (Finset.mem_filter.1 hi).2) N
    exact ⟨j, hj, h2⟩
  choose J hJ c hc h2 h3 using h1
  let V : Ultrafilter ℕ := Ultrafilter.of atTop
  have hV : (V : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  refine none_left h hε (V := V) ((tendsto_atTop_mono hJ tendsto_id).mono_left hV) h3 hc fun s a h4 h5 => ?_
  filter_upwards [hV (eventually_gt_atTop (Encodable.encode (s, a)))] with N hN
  exact h2 N (s, a) (Finset.mem_filter.2 ⟨by simpa using hN, h4, h5⟩)

end CriticalFK.P1732
#print axioms CriticalFK.P1732.Gap5_of
