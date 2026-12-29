import CriticalFK.P1787Times
import CriticalFK.P1694Side

/-! P1787: no gap between the sweeps. In a time interval without sweeps and before the stop each step of the caller is designated or a bridge and
cuts off a tiny disk or a named caller (`Tiling`). But jumps are dense, the disks at jumps are large, and there are finitely many named callers. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1787
open S08 I01 P1153 P1159 P1163 P560 P1695 P1694
open P1696 hiding reqs

variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}
  {e a : S12.Address} {v : S12.PrimaryNode} {val : MosaicTime → ℝ≥0}

theorem good (S : Spot c P x m t C e a v) : P1160.Good (P1311.start (t []), P1160.part v) := by
  have h := (S.run.run.fine.nice a).good
  have hpart : niceVal t a = (P1311.start (t []), P1160.part v) := by unfold niceVal; rw [S.node]; rfl
  rwa [hpart] at h

/-- A jump outside of the sweeps and before the stop cuts off a named caller. -/
theorem gap_named (h1 : Tiling) (S : Spot c P x m t C e a v) (T : Times c P x m e val) {τ : ℝ≥0} (hτ : (τ : ℝ) ≤ (life v).toReal)
    (h0 : G (path v) τ ≠ 0) (hs : ∀ (n : ℕ) y z, (reqs c)[n]? = some (.sweep e y z) → val z < τ ∨ τ < val y)
    (ht : ∀ (i : ℕ) s, (reqs c)[i]? = some (.terminal e s) → τ < val s) :
    ∃ f ∈ names c, ∃ k, P594.perimOf (t (P873.child a k)) = |G (path v) τ| ∧
      ∀ᶠ j in (V : Filter ℕ), mosaicCaller (x j) f = finiteCaller (x j) (P873.child a k) := by
  obtain ⟨H, g, -⟩ := S.run.run.base
  have hT := clock S
  obtain ⟨I, k, hA, hI, hk⟩ := P1693.kid_at S.run.run.fine.good S.run.run.seq g S.node (P1160.top_of hτ) h0
  have hlim : Tendsto (fun j => (I j : ℝ) / F05.peelingTime (P j)) atTop (𝓝 (τ : ℝ)) := P1374.at_tendsto g S.node hA
  -- not in a sweep, not after a stop
  have q1 : ∀ᶠ j in atTop, ∀ n ∈ Finset.range (reqs c).length, ∀ y z, (reqs c)[n]? = some (.sweep e y z) →
      ¬ (at_ c P x m e y j ≤ I j ∧ I j < at_ c P x m e z j) := by
    refine (eventually_all_finset _).2 fun n _ => ?_
    by_cases h : ∃ y z, (reqs c)[n]? = some (.sweep e y z)
    · obtain ⟨y, z, h⟩ := h
      rcases hs n y z h with h2 | h2
      · filter_upwards [steps_lt hT (T z (uses_right h)) hlim (NNReal.coe_lt_coe.2 h2)] with j h3 y' z' h4
        cases h.symm.trans h4; exact fun h5 => absurd h5.2 (not_lt.2 h3.le)
      · filter_upwards [steps_lt hT hlim (T y (uses_left h)) (NNReal.coe_lt_coe.2 h2)] with j h3 y' z' h4
        cases h.symm.trans h4; exact fun h5 => absurd h5.1 (not_le.2 h3)
    · exact .of_forall fun j y z h' => absurd ⟨y, z, h'⟩ h
  have q2 : ∀ᶠ j in atTop, ∀ i ∈ Finset.range (reqs c).length, ∀ s, (reqs c)[i]? = some (.terminal e s) → I j < at_ c P x m e s j := by
    refine (eventually_all_finset _).2 fun i _ => ?_
    by_cases h : ∃ s, (reqs c)[i]? = some (.terminal e s)
    · obtain ⟨s, h⟩ := h
      filter_upwards [steps_lt hT hlim (T s (.inr (.inr (List.mem_of_getElem? h)))) (NNReal.coe_lt_coe.2 (ht i s h))] with j h3 s' h4
      cases h.symm.trans h4; exact h3
    · exact .of_forall fun j s h' => absurd ⟨s, h'⟩ h
  have key : ∀ᶠ j in (V : Filter ℕ), ∃ f ∈ (names c : Set S12.Address), mosaicCaller (x j) f = finiteCaller (x j) (P873.child a k) := by
    filter_upwards [holds_ev S.run.run S.mem, along q1, along q2, along hI, along S.spot,
      along (volume_big g S.run.run.fine (P873.child a k) (8 * (mosaicRequests c.key.requests).length))] with j w1 w2 w3 ⟨ev, d, w4, w5, w6⟩ w7 w8
    obtain ⟨d', hd', h2⟩ := h1 c (x j) (P j) (m j) (S.run.run.big j) (S.run.run.weight j) (S.run.run.real j) e S.mem w1
    obtain rfl : d' = d := Option.some.inj (hd'.symm.trans (w7.trans w5))
    rcases h2 (I j) ev (by rw [P1374.trace_same w7]; exact w4) with ⟨p, hp, y, z, h3, h4, h5⟩ | ⟨p, hp, s, h3, h4⟩ | ⟨-, h3 | ⟨f, hf, -, -, h3⟩⟩
    · exfalso
      obtain ⟨n, hn⟩ := List.getElem?_of_mem hp
      obtain ⟨r, hr, rfl⟩ := piece_request hn
      rw [P562.readMosaicPiece_request] at h3
      subst h3
      exact w2 n (Finset.mem_range.2 (List.getElem?_eq_some_iff.1 hr).1) y z hr ⟨h4, h5⟩
    · exfalso
      obtain ⟨n, hn⟩ := List.getElem?_of_mem hp
      obtain ⟨r, hr, rfl⟩ := piece_request hn
      rw [P562.readMosaicPiece_request] at h3
      subst h3
      have h5 := w3 n (Finset.mem_range.2 (List.getElem?_eq_some_iff.1 hr).1) s hr
      exact absurd (show at_ c P x m e s j ≤ I j from h4) (not_le.2 h5)
    · exfalso
      have h4 := w8 _ w6
      rw [P505.detachedCaller_disk] at h4
      omega
    · exact ⟨f, hf, h3.trans w6.symm⟩
  obtain ⟨f, hf, h⟩ := pick (names c).finite_toSet key
  exact ⟨f, hf, k, hk, h⟩

/-- **There is no gap.** -/
theorem no_gap (h1 : Tiling) (S : Spot c P x m t C e a v) (T : Times c P x m e val) {ρ β : ℝ≥0} (hρ : ρ < β) (hβ : (β : ℝ) ≤ (life v).toReal)
    (hs : ∀ (n : ℕ) y z, (reqs c)[n]? = some (.sweep e y z) → val z ≤ ρ ∨ β ≤ val y)
    (ht : ∀ (i : ℕ) s, (reqs c)[i]? = some (.terminal e s) → β ≤ val s) : False := by
  obtain ⟨H, g, hF⟩ := S.run.run.base
  have hinf := P1693.dense_infinite (good S) hρ hβ
  have key : ∀ τ, ∃ f k, τ ∈ {τ | (ρ < τ ∧ τ < β) ∧ G (path v) τ ≠ 0} → f ∈ names c ∧ P594.perimOf (t (P873.child a k)) = |G (path v) τ| ∧
      ∀ᶠ j in (V : Filter ℕ), mosaicCaller (x j) f = finiteCaller (x j) (P873.child a k) := fun τ => by
    by_cases h : τ ∈ {τ | (ρ < τ ∧ τ < β) ∧ G (path v) τ ≠ 0}
    · obtain ⟨⟨h2, h3⟩, h4⟩ := h
      obtain ⟨f, hf, k, hk, hj⟩ := gap_named h1 S T ((NNReal.coe_le_coe.2 h3.le).trans hβ) h4
        (fun n y z hn => (hs n y z hn).imp (fun h => h.trans_lt h2) fun h => h3.trans_le h) fun i s hi => h3.trans_le (ht i s hi)
      exact ⟨f, k, fun _ => ⟨hf, hk, hj⟩⟩
    · exact ⟨[], 0, fun h' => absurd h' h⟩
  choose f k hfk using key
  obtain ⟨τ, hτ, τ', hτ', hne, heq⟩ := hinf.exists_ne_map_eq_of_mapsTo (t := (names c : Set S12.Address)) (f := f) (fun τ hτ => (hfk τ hτ).1)
    (names c).finite_toSet
  obtain ⟨-, h2, h3⟩ := hfk τ hτ
  obtain ⟨-, h2', h3'⟩ := hfk τ' hτ'
  obtain ⟨j, h4, h5, h6, d, h7, -⟩ := (h3.and (h3'.and ((along (P1483.names_ev hF (P873.child a (k τ)))).and
    (along (hF (P873.child a (k τ))))))).exists
  have h7 : finiteCaller (x j) (P873.child a (k τ)) = some d := h7
  have h8 : finiteCaller (x j) (P873.child a (k τ')) = some d := by rw [← h5, ← heq, h4, h7]
  have h9 := h6 _ d h7 h8
  refine hne (S.run.run.fine.good.ties a v S.node τ τ' hτ.2 ?_)
  rw [← h2, ← h2', h9]

/-- **The sweeps fill the time up to the stop.** -/
theorem covered (h1 : Tiling) (S : Spot c P x m t C e a v) (T : Times c P x m e val) {i : ℕ} {s : MosaicTime}
    (hi : (reqs c)[i]? = some (.terminal e s)) (hl : (val s : ℝ) ≤ (life v).toReal) {ρ : ℝ≥0} (hρ : ρ < val s) :
    ∃ (n : ℕ) (y z : _), (reqs c)[n]? = some (.sweep e y z) ∧ val y ≤ ρ ∧ ρ < val z := by
  by_contra hno
  push Not at hno
  -- the next beginning after ρ
  obtain ⟨β, h2, h3, h4⟩ : ∃ β, ρ < β ∧ β ≤ val s ∧ ∀ n ∈ Finset.range (reqs c).length, ∀ y z, (reqs c)[n]? = some (.sweep e y z) →
      ρ < val y → β ≤ val y := by
    generalize Finset.range (reqs c).length = F
    induction F using Finset.induction_on with
    | empty => exact ⟨val s, hρ, le_rfl, by simp⟩
    | insert n F _ ih =>
      obtain ⟨β, h2, h3, h4⟩ := ih
      by_cases h : ∃ y z, (reqs c)[n]? = some (.sweep e y z) ∧ ρ < val y
      · obtain ⟨y, z, h5, h6⟩ := h
        refine ⟨min β (val y), lt_min h2 h6, (min_le_left _ _).trans h3, fun n' hn' y' z' h7 h8 => ?_⟩
        rcases Finset.mem_insert.1 hn' with rfl | hn'
        · cases h5.symm.trans h7; exact min_le_right _ _
        · exact (min_le_left _ _).trans (h4 n' hn' y' z' h7 h8)
      · refine ⟨β, h2, h3, fun n' hn' y' z' h7 h8 => ?_⟩
        rcases Finset.mem_insert.1 hn' with rfl | hn'
        · exact absurd ⟨y', z', h7, h8⟩ h
        · exact h4 n' hn' y' z' h7 h8
  refine no_gap h1 S T h2 ((NNReal.coe_le_coe.2 h3).trans hl) (fun n y z hn => ?_) fun i' s' hi' => ?_
  · rcases le_or_gt (val y) ρ with h5 | h5
    · exact .inl (hno n y z hn h5)
    · exact .inr (h4 n (Finset.mem_range.2 (List.getElem?_eq_some_iff.1 hn).1) y z hn h5)
  · obtain rfl := one_terminal (S.run.run.real 0) hi hi'
    cases hi.symm.trans hi'
    exact h3

theorem time_le_life (S : Spot c P x m t C e a v) (T : Times c P x m e val) {y : MosaicTime} (hy : Uses (reqs c) e y)
    (h : ∀ j, at_ c P x m e y j ≤ (mosaicTrace (x j) e).length) : (val y : ℝ) ≤ (life v).toReal := by
  obtain ⟨H, g, -⟩ := S.run.run.base
  obtain ⟨-, hlen, -⟩ := node_parts (p := seqData P x t H) (ω := ()) g.scale S.node (g.node a) (g.life a v S.node)
  have hlen : Tendsto (fun j => ((requestTrace (x j) a).length : ℝ) / F05.peelingTime (P j)) atTop (𝓝 (life v).toReal) := hlen
  refine le_of_tendsto_of_tendsto (T y hy) hlen ?_
  filter_upwards [S.spot, (clock S).eventually_gt_atTop 0] with j h1 h2
  refine div_le_div_of_nonneg_right ?_ h2.le
  rw [← P1374.trace_same h1]; exact_mod_cast h j

/-- **There is a terminal.** -/
theorem terminal_exists (h1 : Tiling) (S : Spot c P x m t C e a v) (T : Times c P x m e val) :
    ∃ (i : ℕ) (s : _), (reqs c)[i]? = some (.terminal e s) := by
  by_contra hno
  push Not at hno
  have hG := good S
  obtain ⟨ρ, h2, h3⟩ : ∃ ρ : ℝ≥0, (ρ : ℝ) < (life v).toReal ∧ ∀ n ∈ Finset.range (reqs c).length, ∀ y z, (reqs c)[n]? = some (.sweep e y z) →
      val z ≤ ρ := by
    generalize Finset.range (reqs c).length = F
    induction F using Finset.induction_on with
    | empty => exact ⟨0, ENNReal.toReal_pos hG.life_pos.ne' hG.life_top, by simp⟩
    | insert n F _ ih =>
      obtain ⟨ρ, h2, h3⟩ := ih
      by_cases h : ∃ y z, (reqs c)[n]? = some (.sweep e y z)
      · obtain ⟨y, z, h5⟩ := h
        have h6 := time_life S T (uses_right h5) (time_le_life S T (uses_right h5) fun j => (sweep_lt (S.run.run.real j) h5).2) hG
        refine ⟨max ρ (val z), ?_, fun n' hn' y' z' h7 => ?_⟩
        · rw [NNReal.coe_max]; exact max_lt h2 h6
        · rcases Finset.mem_insert.1 hn' with rfl | hn'
          · cases h5.symm.trans h7; exact le_max_right _ _
          · exact (h3 n' hn' y' z' h7).trans (le_max_left _ _)
      · refine ⟨ρ, h2, fun n' hn' y' z' h7 => ?_⟩
        rcases Finset.mem_insert.1 hn' with rfl | hn'
        · exact absurd ⟨y', z', h7⟩ h
        · exact h3 n' hn' y' z' h7
  exact no_gap h1 S T (ρ := ρ) (β := (life v).toNNReal) (NNReal.coe_lt_coe.1 h2) le_rfl
    (fun n y z hn => .inl (h3 n (Finset.mem_range.2 (List.getElem?_eq_some_iff.1 hn).1) y z hn)) fun i s hi => absurd hi (hno i s)

end CriticalFK.P1787
#print axioms CriticalFK.P1787.covered
#print axioms CriticalFK.P1787.terminal_exists
