import CriticalFK.P1732Geo
import CriticalFK.P1374Main
import CriticalFK.P1374Window
import CriticalFK.P1587Descend
import CriticalFK.P1160Small
import CriticalFK.P1587Ring

/-! P1761: along an ultrafilter of sizes, a loop which stays large and is not the marked one is the ring of the disk at one fixed address.
The descent is the one of `P1732.go_down`, here for the extraction of a surface (`P1587.Fine`) in place of a fan with places. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1761
open I01 S08 P1587 P1153 P1374 P1160 P1732

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- The placed trace of a loop. -/
def shown (p : PrimaryData Ω) (ω : Ω) (j : ℕ) (c : P1655.Ring (p.finite j ω)) : Set ST1.Sphere :=
  p.placement ω j '' ST1.interfaceTrace (ST1.representative (p.finite j ω).2.1.1.1).1.val (ST1.representative (p.finite j ω).2.1.1.1).2 c

/-- The loop runs in the disk at a. -/
def Runs (p : PrimaryData Ω) (ω : Ω) (a : S12.Address) (j : ℕ) (c : P1655.Ring (p.finite j ω)) : Prop :=
  ∃ d, finiteCaller (p.finite j ω) a = some d ∧ In c d.disk

/-- The loop goes around the positive disk at a. -/
def Around (p : PrimaryData Ω) (ω : Ω) (a : S12.Address) (j : ℕ) (c : P1655.Ring (p.finite j ω)) : Prop :=
  ∃ d, finiteCaller (p.finite j ω) a = some d ∧ d.positive = true ∧ 0 < d.disk.filling.1 ∧
    lp (ST1.representative (p.finite j ω).2.1.1.1) d.disk.outerFlag = c

theorem not_small {j : ℕ} {c : P1655.Ring (p.finite j ω)} {ε : ℝ} (hbig : ¬ Small ε (shown p ω j c)) {S : Set _}
    (hS : ST1.interfaceTrace (ST1.representative (p.finite j ω).2.1.1.1).1.val (ST1.representative (p.finite j ω).2.1.1.1).2 c ⊆ S) :
    ¬ Small ε (p.placement ω j '' S) :=
  fun h => hbig fun u hu v hv => h u (image_mono hS hu) v (image_mono hS hv)

theorem child_ne (a : S12.Address) (n : ℕ) : P873.child a n ≠ [] ∧ P873.child a n ≠ [0] ∧ a.length < (P873.child a n).length := by
  unfold P873.child
  split_ifs with h
  · subst h; simp
  · refine ⟨by simp, fun e => h ?_, by simp⟩
    have := congrArg List.length e
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    exact List.length_eq_zero_iff.1 (by omega)

/-- **One generation.** -/
theorem go_down (H : P1587.Fine p ω) {ε : ℝ} (hε : 0 < ε) {V : Ultrafilter ℕ} {J : ℕ → ℕ} (hJ : Tendsto J V atTop)
    {c : ∀ N, P1655.Ring (p.finite (J N) ω)} (hbig : ∀ᶠ N in (V : Filter ℕ), ¬ Small ε (shown p ω (J N) (c N)))
    (hF : ∀ a, a ≠ [] → a ≠ [0] → ¬ ∀ᶠ N in (V : Filter ℕ), Around p ω a (J N) (c N))
    {a : S12.Address} (ha : ∀ᶠ N in (V : Filter ℕ), Runs p ω a (J N) (c N)) :
    ∃ i, ∀ᶠ N in (V : Filter ℕ), Runs p ω (P873.child a i) (J N) (c N) := by
  have g := H.base
  have hT := T_atTop g.scale
  obtain ⟨v, hv⟩ := present_all H.good a
  obtain ⟨hfin, t, ht0, ht, hend⟩ := H.stop a ε hε v hv
  have ht' : t < (life v).toReal := (ENNReal.ofReal_lt_iff_lt_toReal ht0.le hfin).1 ht
  -- the loop is taken before the late time
  have hit : ∀ᶠ N in (V : Filter ℕ), ∃ i : ℕ, (i : ℝ) < t * P1153.T p (J N) ∧
      ∃ ev, (requestTrace (p.finite (J N) ω) a)[i]? = some ev ∧ P872.Exact ev.child ∧ Taken (p.finite (J N) ω) a (c N) i ev := by
    filter_upwards [ha, hJ.eventually hend, hJ.eventually (hT.eventually_gt_atTop 0), hbig,
      hJ.eventually ((node_parts g.scale hv (g.node _) (g.life _ v hv)).2.1.eventually_const_lt ht')] with N ⟨d, h1, h2⟩ h3 h4 hb h5
    rw [lt_div_iff₀ h4] at h5
    rcases follow h1 h2 ⌈t * P1153.T p (J N)⌉₊ with ⟨i, hi, h6⟩ | h6
    · exact ⟨i, Nat.lt_ceil.1 hi, h6⟩
    · exfalso
      obtain ⟨z, hz⟩ : ∃ z, requestState (p.finite (J N) ω) a ⌈t * P1153.T p (J N)⌉₊ = some z := by
        have h7 : ⌈t * P1153.T p (J N)⌉₊ ≤ (requestTrace (p.finite (J N) ω) a).length := Nat.ceil_le.2 h5.le
        have h8 : 0 < ⌈t * P1153.T p (J N)⌉₊ := Nat.ceil_pos.2 (mul_pos ht0 h4)
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h8.ne'
        rw [hm] at h7 ⊢
        have h9 : requestState (p.finite (J N) ω) a (m + 1) = ((requestTrace (p.finite (J N) ω) a)[m]?).map (·.after) := by
          simp [requestState, requestTrace, h1]
        exact ⟨_, by rw [h9, List.getElem?_eq_getElem (show m < _ from h7)]; rfl⟩
      obtain ⟨h7, h8⟩ := h6 z hz
      exact not_small hb (trace_cell h7 h8) (h3 _ z (Nat.le_ceil _) hz)
  have hex : ∀ N, ∃ i : ℕ, (∃ i : ℕ, (i : ℝ) < t * P1153.T p (J N) ∧
      ∃ ev, (requestTrace (p.finite (J N) ω) a)[i]? = some ev ∧ P872.Exact ev.child ∧ Taken (p.finite (J N) ω) a (c N) i ev) →
      (i : ℝ) < t * P1153.T p (J N) ∧
      ∃ ev, (requestTrace (p.finite (J N) ω) a)[i]? = some ev ∧ P872.Exact ev.child ∧ Taken (p.finite (J N) ω) a (c N) i ev := fun N => by
    by_cases hN : ∃ i : ℕ, (i : ℝ) < t * P1153.T p (J N) ∧
      ∃ ev, (requestTrace (p.finite (J N) ω) a)[i]? = some ev ∧ P872.Exact ev.child ∧ Taken (p.finite (J N) ω) a (c N) i ev
    · exact ⟨hN.choose, fun _ => hN.choose_spec⟩
    · exact ⟨0, fun h => absurd h hN⟩
  choose i hi using hex
  replace hit := hit.mono fun N hN => hi N hN
  -- its time in the limit
  obtain ⟨θ', hθ1, hθ⟩ : ∃ θ ∈ Icc (0:ℝ) t, Tendsto (fun N => (i N : ℝ) / P1153.T p (J N)) V (𝓝 θ) := by
    refine isCompact_Icc.ultrafilter_le_nhds (V.map fun N => (i N : ℝ) / P1153.T p (J N)) (le_principal_iff.2 ?_)
    change ∀ᶠ N in (V : Filter ℕ), _ ∈ Icc (0:ℝ) t
    filter_upwards [hit, hJ.eventually (hT.eventually_gt_atTop 0)] with N h1 h2
    exact ⟨by positivity, (div_le_iff₀ h2).2 h1.1.le⟩
  lift θ' to ℝ≥0 using hθ1.1 with θ
  have htop : θ ≤ top v := by
    rw [top, ← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
    linarith [hθ1.2]
  obtain ⟨I, n, hI, hn⟩ : ∃ (I : ℕ → ℕ) (n : ℕ), (G (path v) θ ≠ 0 → At p ω a v I θ) ∧ (G (path v) θ ≠ 0 →
      ∀ᶠ j in atTop, ∃ ev d, (requestTrace (p.finite j ω) a)[I j]? = some ev ∧ finiteCaller (p.finite j ω) a = some d ∧
        finiteCaller (p.finite j ω) (P873.child a n) = some (detachedCaller (p.finite j ω).2.1 d ev)) := by
    by_cases h0 : G (path v) θ = 0
    · exact ⟨fun _ => 0, 0, fun h => absurd h0 h, fun h => absurd h0 h⟩
    · obtain ⟨I, n, h1, h2⟩ := jump_kid g hv htop h0
      exact ⟨I, n, fun _ => h1, fun _ => h2⟩
  by_cases hA : ∀ᶠ N in (V : Filter ℕ), G (path v) θ ≠ 0 ∧ i N = I (J N)
  · -- the step is the jump: the loop is in the child, or it is the ring around it
    have h0 : G (path v) θ ≠ 0 := hA.exists.choose_spec.1
    refine ⟨n, ?_⟩
    have hor : ∀ᶠ N in (V : Filter ℕ), Runs p ω (P873.child a n) (J N) (c N) ∨ Around p ω (P873.child a n) (J N) (c N) := by
      filter_upwards [hit, hA, hJ.eventually (hn h0), hJ.eventually (kid_pos g hv (hI h0) h0)]
        with N ⟨_, ev, h1, _, h2⟩ ⟨_, h3⟩ ⟨ev', d, h4, h5, h6⟩ h7
      rw [h3] at h1
      cases h1.symm.trans h4
      rcases h2 with h2 | ⟨⟨r, runs, h2⟩, _, h10⟩
      · exact .inl ⟨_, h6, by rwa [P505.detachedCaller_disk]⟩
      · refine .inr ⟨_, h6, by simp [detachedCaller, h2, freshCaller], ?_, ?_⟩
        · rw [P505.detachedCaller_disk]; exact h7 _ h4
        · rw [P505.detachedCaller_disk]; exact h10 (h7 _ h4)
    rcases Ultrafilter.eventually_or.1 hor with h1 | h1
    · exact h1
    · exact absurd h1 (hF _ (child_ne a n).1 (child_ne a n).2.1)
  · -- a step which is not a jump takes off a small set
    exfalso
    have hne := Ultrafilter.eventually_not.2 hA
    obtain ⟨δ, hδ, hrun⟩ := run_small g hv H.sweep hε θ
    have hsmall := hrun θ (by rwa [sub_self, abs_zero]) V J i i I hJ hθ hθ hI (hne.mono fun N h1 h2 => by
      rw [max_self, min_self]
      exact lt_or_gt_of_ne fun h3 => h1 ⟨h2, h3⟩)
    obtain ⟨N, h1, ⟨-, ev, h2, h3, h4⟩, hb⟩ := (hsmall.and (hit.and hbig)).exists
    rw [max_self, min_self] at h1
    exact not_small hb (taken_cell h2 h3 h4) h1

/-- **A large loop is found**: it is the ring of the positive disk at one address. -/
theorem found (H : P1587.Fine p ω) (hm : S12.UniformCellMeshExact ((primaryExperiment p).cell ω) ((primaryExperiment p).remaining ω))
    (hc : ∀ a ε, 0 < ε → ∀ᶠ j in atTop, ∀ z ∈ finitePrimaryCell p ω j a, ∃ w ∈ (p.limit ω).cell a, dist z w < ε)
    {ε : ℝ} (hε : 0 < ε) {V : Ultrafilter ℕ} {J : ℕ → ℕ} (hJ : Tendsto J V atTop)
    {c : ∀ N, P1655.Ring (p.finite (J N) ω)} (hbig : ∀ᶠ N in (V : Filter ℕ), ¬ Small ε (shown p ω (J N) (c N)))
    (hmark : ∀ᶠ N in (V : Filter ℕ), c N ≠ (markedLoop (p.finite (J N) ω)).loop) :
    ∃ a, a ≠ [] ∧ a ≠ [0] ∧ ∀ᶠ N in (V : Filter ℕ), Around p ω a (J N) (c N) := by
  by_contra hF
  have hF' : ∀ a, a ≠ [] → a ≠ [0] → ¬ ∀ᶠ N in (V : Filter ℕ), Around p ω a (J N) (c N) := fun a h1 h2 h3 => hF ⟨a, h1, h2, h3⟩
  have key : ∀ n : ℕ, ∃ a : S12.Address, n ≤ a.length ∧ ∀ᶠ N in (V : Filter ℕ), Runs p ω a (J N) (c N) := by
    intro n
    induction n with
    | zero =>
      have h1 : ∀ᶠ N in (V : Filter ℕ), Runs p ω [] (J N) (c N) ∨ Runs p ω [0] (J N) (c N) := by
        filter_upwards [hJ.eventually (H.full []), hmark] with N ⟨d, hd, _⟩ hN
        have hd' := hd
        unfold finiteCaller at hd'
        obtain ⟨pair, hp, -⟩ := Option.bind_eq_some_iff.1 hd'
        refine (in_root hp hN).imp (fun h => ⟨freshCaller _ pair.1 true, ?_, h⟩) (fun h => ⟨freshCaller _ pair.2 true, ?_, h⟩)
        · simp [finiteCaller, hp]
        · simp [finiteCaller, hp, descendCaller]
      rcases Ultrafilter.eventually_or.1 h1 with h1 | h1
      · exact ⟨[], Nat.zero_le _, h1⟩
      · exact ⟨[0], Nat.zero_le _, h1⟩
    | succ n ih =>
      obtain ⟨a, h1, h2⟩ := ih
      obtain ⟨i, h3⟩ := go_down H hε hJ hbig hF' h2
      exact ⟨_, Nat.succ_le_of_lt (h1.trans_lt (child_ne a i).2.2), h3⟩
  obtain ⟨A, hA⟩ := hm (ε / 4) (by positivity)
  obtain ⟨a, h1, h2⟩ := key (A.sup List.length + 1)
  have haA : a ∉ A := fun h => by have := Finset.le_sup (f := List.length) h; omega
  have hsm := hA a ⟨haA, present_all H.good a⟩
  obtain ⟨N, ⟨d, h3, h4⟩, h5, h6⟩ := (h2.and ((hJ.eventually (hc a (ε / 4) (by positivity))).and hbig)).exists
  refine not_small h6 (trace_cell (P872.exact_caller _ _ h3) h4) fun u hu v hv => ?_
  have e : finitePrimaryCell p ω (J N) a = p.placement ω (J N) '' d.disk.cell := by unfold finitePrimaryCell; rw [h3]
  obtain ⟨u', a1, a2⟩ := h5 u (e ▸ hu)
  obtain ⟨v', b1, b2⟩ := h5 v (e ▸ hv)
  have h7 : dist u' v' < ε / 4 := hsm u' a1 v' b1
  have h8 := dist_triangle4_right u v u' v'
  linarith

/-- The loop around a positive disk is its ring in the sense of `P1587.Ringed`. -/
theorem Around.ringed {a : S12.Address} (h1 : a ≠ []) (h2 : a ≠ [0]) {j : ℕ} {c : P1655.Ring (p.finite j ω)}
    (hbit : (p.finite j ω).2.2.2 = false) (h : Around p ω a j c) :
    ∃ d, finiteCaller (p.finite j ω) a = some d ∧ Ringed d.disk c := by
  obtain ⟨d, hd, hs, hp, he⟩ := h
  obtain ⟨L, hL⟩ := caller_ringed hbit h1 h2 hd hs hp
  refine ⟨d, hd, ?_⟩
  suffices e : L = c from e ▸ hL
  have hsl := P656.slotDart_spec d.disk hp 0
  set b := P656.slotDart d.disk hp 0
  obtain ⟨t, h3, h4⟩ := hL.near b ⟨_, hsl⟩
  have hb : ¬ ∃ t, d.disk.dart b = .inl t := fun ⟨t, ht⟩ => hL.crossed ht ⟨_, hsl⟩
  rw [← h4, ← he]
  cases hq : d.disk.dart b with
  | inl t => exact absurd ⟨t, hq⟩ hb
  | inr q =>
    have hof : d.disk.outerFlag = S03.triangleFlag _ q := by
      unfold EmbeddedDisk.outerFlag
      rw [hsl]; dsimp only; rw [hq]
    rw [hq] at h3
    have h6 : S03.tutteNext (ST1.representative (p.finite j ω).2.1.1.1) (.inr q) = .inl (S03.triangleFlag _ q) := rfl
    rw [hof, ← Sum.inl.inj (h6.symm.trans h3)]

end CriticalFK.P1761
#print axioms CriticalFK.P1761.found
#print axioms CriticalFK.P1761.Around.ringed
