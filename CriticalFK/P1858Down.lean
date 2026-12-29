import CriticalFK.P1858Root
import CriticalFK.P1732

/-! P1858: a loop which stays large goes down from each cell to one of its children, or it is the ring of a child. The proof is the one of
`P1732.go_down`, for the primary data of any surface. -/
noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1858
open I01 S48 P1637 P1153 P1374 P1587 P1761 P1732

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

/-- The place of a loop of the finite map. -/
def spot (x : RawSurfaceData Ω) (ω : Ω) (j : ℕ) (c : P1655.Ring (x.primary.finite j ω)) : Set ST1.Sphere :=
  x.primary.placement ω j '' ST1.interfaceTrace (P1655.rep (x.primary.finite j ω)).1.val (P1655.rep (x.primary.finite j ω)).2 c

/-- Two points of the loop have distance more than ε. -/
def Big (x : RawSurfaceData Ω) (ω : Ω) (ε : ℝ) (j : ℕ) (c : P1655.Ring (x.primary.finite j ω)) : Prop :=
  ∃ u ∈ spot x ω j c, ∃ v ∈ spot x ω j c, ε < dist u v

/-- The loop runs in the disk at A. -/
def Inside (x : RawSurfaceData Ω) (ω : Ω) (A : S12.Address) (j : ℕ) (c : P1655.Ring (x.primary.finite j ω)) : Prop :=
  ∃ d, finiteCaller (x.primary.finite j ω) A = some d ∧ In c d.disk

theorem Big.not_small {j : ℕ} {c : P1655.Ring (x.primary.finite j ω)} {ε : ℝ} (hb : Big x ω ε j c) {S : Set _}
    (hS : ST1.interfaceTrace (P1655.rep (x.primary.finite j ω)).1.val (P1655.rep (x.primary.finite j ω)).2 c ⊆ S)
    (h : ∀ u ∈ x.primary.placement ω j '' S, ∀ v ∈ x.primary.placement ω j '' S, dist u v < ε) : False := by
  obtain ⟨u, hu, v, hv, hd⟩ := hb
  exact absurd (h u (image_mono hS hu) v (image_mono hS hv)) (not_lt.2 hd.le)

/-- **One generation.** -/
theorem go_down (H : Fine x.primary ω) (hbit : ∀ j, (x.primary.finite j ω).2.2.2 = false) {ε : ℝ} (hε : 0 < ε) {V : Ultrafilter ℕ}
    (hV : (V : Filter ℕ) ≤ atTop) {c : ∀ N, P1655.Ring (x.primary.finite N ω)} (hbig : ∀ᶠ N in (V : Filter ℕ), Big x ω ε N (c N))
    (hF : ∀ a, ∀ᶠ N in (V : Filter ℕ), ∀ d, finiteCaller (x.primary.finite N ω) a = some d → d.positive = true → ¬ Ringed d.disk (c N))
    {a : S12.Address} (ha : ∀ᶠ N in (V : Filter ℕ), Inside x ω a N (c N)) :
    ∃ i, ∀ᶠ N in (V : Filter ℕ), Inside x ω (P873.child a i) N (c N) := by
  have hJ : Tendsto (fun N : ℕ => N) V atTop := hV
  have g := H.base
  have hM := H.sweep
  have hE := H.stop
  have hT := T_atTop g.scale
  obtain ⟨v, hv⟩ : ∃ v, (x.primary.limit ω).tree a = .inr v := P1160.present_all H.good a
  obtain ⟨hfin, t, ht0, ht, hend⟩ := hE a ε hε v hv
  have ht' : t < (life v).toReal := (ENNReal.ofReal_lt_iff_lt_toReal ht0.le hfin).1 ht
  -- the loop is taken before the late time
  have hit : ∀ᶠ N in (V : Filter ℕ), ∃ i : ℕ, (i : ℝ) < t * P1153.T x.primary N ∧
      ∃ ev, (requestTrace (x.primary.finite N ω) a)[i]? = some ev ∧ P872.Exact ev.child ∧
        Taken (x.primary.finite N ω) a (c N) i ev := by
    filter_upwards [ha, hJ.eventually hend, hJ.eventually (hT.eventually_gt_atTop 0), hbig,
      hJ.eventually ((node_parts g.scale hv (g.node _) (g.life _ v hv)).2.1.eventually_const_lt ht')] with N ⟨d, h1, h2⟩ h3 h4 hb h5
    rw [lt_div_iff₀ h4] at h5
    rcases follow h1 h2 ⌈t * P1153.T x.primary N⌉₊ with ⟨i, hi, h6⟩ | h6
    · exact ⟨i, Nat.lt_ceil.1 hi, h6⟩
    · exfalso
      obtain ⟨z, hz⟩ : ∃ z, requestState (x.primary.finite N ω) a ⌈t * P1153.T x.primary N⌉₊ = some z := by
        have h7 : ⌈t * P1153.T x.primary N⌉₊ ≤ (requestTrace (x.primary.finite N ω) a).length :=
          Nat.ceil_le.2 h5.le
        have h8 : 0 < ⌈t * P1153.T x.primary N⌉₊ := Nat.ceil_pos.2 (mul_pos ht0 h4)
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h8.ne'
        rw [hm] at h7 ⊢
        have h9 : requestState (x.primary.finite N ω) a (m + 1) =
            ((requestTrace (x.primary.finite N ω) a)[m]?).map (·.after) := by simp [requestState, requestTrace, h1]
        exact ⟨_, by rw [h9, List.getElem?_eq_getElem (show m < _ from h7)]; rfl⟩
      obtain ⟨h7, h8⟩ := h6 z hz
      exact hb.not_small (trace_cell h7 h8) fun u hu v hv => h3 _ z (Nat.le_ceil _) hz u hu v hv
  have hex : ∀ N, ∃ i : ℕ, (∃ i : ℕ, (i : ℝ) < t * P1153.T x.primary N ∧
      ∃ ev, (requestTrace (x.primary.finite N ω) a)[i]? = some ev ∧ P872.Exact ev.child ∧
        Taken (x.primary.finite N ω) a (c N) i ev) → (i : ℝ) < t * P1153.T x.primary N ∧
      ∃ ev, (requestTrace (x.primary.finite N ω) a)[i]? = some ev ∧ P872.Exact ev.child ∧
        Taken (x.primary.finite N ω) a (c N) i ev := fun N => by
    by_cases hN : ∃ i : ℕ, (i : ℝ) < t * P1153.T x.primary N ∧
      ∃ ev, (requestTrace (x.primary.finite N ω) a)[i]? = some ev ∧ P872.Exact ev.child ∧
        Taken (x.primary.finite N ω) a (c N) i ev
    · exact ⟨hN.choose, fun _ => hN.choose_spec⟩
    · exact ⟨0, fun h => absurd h hN⟩
  choose i hi using hex
  replace hit := hit.mono fun N hN => hi N hN
  -- its time in the limit
  obtain ⟨θ', hθ1, hθ⟩ : ∃ θ ∈ Icc (0:ℝ) t, Tendsto (fun N => (i N : ℝ) / P1153.T x.primary N) V (𝓝 θ) := by
    refine isCompact_Icc.ultrafilter_le_nhds (V.map fun N => (i N : ℝ) / P1153.T x.primary N) (le_principal_iff.2 ?_)
    change ∀ᶠ N in (V : Filter ℕ), _ ∈ Icc (0:ℝ) t
    filter_upwards [hit, hJ.eventually (hT.eventually_gt_atTop 0)] with N h1 h2
    exact ⟨by positivity, (div_le_iff₀ h2).2 h1.1.le⟩
  lift θ' to ℝ≥0 using hθ1.1 with θ
  have htop : θ ≤ top v := by
    rw [top, ← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
    linarith [hθ1.2]
  obtain ⟨I, n, hI, hn⟩ : ∃ (I : ℕ → ℕ) (n : ℕ), (G (path v) θ ≠ 0 → At x.primary ω a v I θ) ∧ (G (path v) θ ≠ 0 →
      ∀ᶠ j in atTop, ∃ ev d, (requestTrace (x.primary.finite j ω) a)[I j]? = some ev ∧
        finiteCaller (x.primary.finite j ω) a = some d ∧
        finiteCaller (x.primary.finite j ω) (P873.child a n) = some (detachedCaller (x.primary.finite j ω).2.1 d ev)) := by
    by_cases h0 : G (path v) θ = 0
    · exact ⟨fun _ => 0, 0, fun h => absurd h0 h, fun h => absurd h0 h⟩
    · obtain ⟨I, n, h1, h2⟩ := jump_kid g hv htop h0
      exact ⟨I, n, fun _ => h1, fun _ => h2⟩
  by_cases hA : ∀ᶠ N in (V : Filter ℕ), G (path v) θ ≠ 0 ∧ i N = I N
  · -- the step is the jump: the loop is in the child, for it is not its ring
    have h0 : G (path v) θ ≠ 0 := hA.exists.choose_spec.1
    refine ⟨n, ?_⟩
    have hpos : ∀ᶠ N in (V : Filter ℕ), ∀ ev, (requestTrace (x.primary.finite N ω) a)[I N]? = some ev →
        0 < ev.child.filling.1 := hJ.eventually (kid_pos g hv (hI h0) h0)
    filter_upwards [hit, hA, hJ.eventually (hn h0), hpos, hF (P873.child a n)]
        with N ⟨_, ev, h1, _, h2⟩ ⟨_, h3⟩ ⟨ev', d, h4, h5, h6⟩ h7 h8
    rw [h3] at h1
    cases h1.symm.trans h4
    rcases h2 with h2 | ⟨⟨r, runs, h2⟩, _, h10⟩
    · exact ⟨_, h6, by rwa [P505.detachedCaller_disk]⟩
    · exfalso
      have hs : (detachedCaller (x.primary.finite N ω).2.1 d ev).positive = true := by simp [detachedCaller, h2, freshCaller]
      have hp : 0 < (detachedCaller (x.primary.finite N ω).2.1 d ev).disk.filling.1 := by
        rw [P505.detachedCaller_disk]; exact h7 _ h4
      obtain ⟨L, hL⟩ := any_ringed (hbit N) _ h6 hs hp
      have h11 := outer_flag hL
      simp only [P505.detachedCaller_disk] at h11
      have h12 : c N = L := (h10 (h7 _ h4)).symm.trans h11
      exact h8 _ h6 hs (h12 ▸ hL)
  · -- a step which is not a jump takes off a small set
    exfalso
    have hne := Ultrafilter.eventually_not.2 hA
    obtain ⟨δ, hδ, hrun⟩ := run_small g hv hM hε θ
    have hsmall := hrun θ (by rwa [sub_self, abs_zero]) V (fun N => N) i i I hJ hθ hθ hI (hne.mono fun N h1 h2 => by
      rw [max_self, min_self]
      exact lt_or_gt_of_ne fun h3 => h1 ⟨h2, h3⟩)
    obtain ⟨N, ⟨h1, hb⟩, -, ev, h2, h3, h4⟩ := ((hsmall.and hbig).and hit).exists
    rw [max_self, min_self] at h1
    exact hb.not_small (taken_cell h2 h3 h4) fun u hu v hv => h1 u hu v hv

end CriticalFK.P1858
#print axioms CriticalFK.P1858.go_down
