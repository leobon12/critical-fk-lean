import CriticalFK.P1925Plan
import CriticalFK.P2020Code

/-! P2020: `P1925.Gap7`, places off a countable set are settled. -/
noncomputable section
open Set Filter Topology
open scoped Classical NNReal BigOperators
namespace CriticalFK.P2020
open I01 P1402 P1893 P1649 P1925
open P1302 (callers)
open P1751 (rimLen)
open P1986 (Run)

variable {c : FiniteChartCode} {bound : ℕ} {P : ℕ → ℝ} {ok : ℕ → RawChartKey c → Prop} {s : ChartScales} {σ : List (List F14.Side)}

/-- **What settles along each run is settled at all usual keys near s.** -/
theorem near_of_runs (hc : c.Separable) (hP : ∀ j, 1 < P j) (hlim : Tendsto P atTop atTop) (hs : Generic c s)
    (hK : ∃ V, IsOpen V ∧ s ∈ V ∧ ∃ n₀ : ℕ, ∀ j ≥ n₀, ∀ j' ≥ n₀, ∀ k k', KeyFine c (P j) k → ok j k → keyScales c (P j) k ∈ V →
      KeyFine c (P j') k' → ok j' k' → keyScales c (P j') k' ∈ V → ∀ σ m x m' x', Good c bound (P j) k m σ x → Good c bound (P j') k' m' σ x' →
        SameKind c (P j) m x (P j') m' x')
    {H A : ℕ → MosaicMarks → PalmSample → Prop}
    (h : ∀ (J : ℕ → ℕ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample), Run c (fun i => P (J i)) M X s → (∀ i, H (J i) (M i) (X i)) → Settles fun i => A (J i) (M i) (X i)) :
    ∃ r : Prop, NearAt c P ok s fun j k => ∀ m x, Good c bound (P j) k m σ x → H j m x → (A j m x ↔ r) := by
  obtain ⟨V0, hV0, hs0, n0, h0⟩ := hK
  by_contra hno
  obtain ⟨B, hB⟩ := (𝓝 s).exists_antitone_basis
  have key : ∀ n : ℕ, ∃ (j : ℕ) (k : RawChartKey c) (m : MosaicMarks) (x : PalmSample), n ≤ j ∧ n0 ≤ j ∧ KeyFine c (P j) k ∧ ok j k ∧
      keyScales c (P j) k ∈ B n ∧ keyScales c (P j) k ∈ V0 ∧ Good c bound (P j) k m σ x ∧ H j m x ∧ ¬ (A j m x ↔ n % 2 = 0) := by
    intro n
    by_contra hn
    push Not at hn
    refine hno ⟨n % 2 = 0, interior (B n) ∩ V0, isOpen_interior.inter hV0, ⟨mem_interior_iff_mem_nhds.2 (hB.1.mem_of_mem trivial), hs0⟩, max n n0,
      fun j hj k f o hk m x hg hH => ?_⟩
    exact hn j k m x (le_trans (le_max_left _ _) hj) (le_trans (le_max_right _ _) hj) f o (interior_subset hk.1) hk.2 hg hH
  choose J K M X k1 k2 k3 k4 k5 k6 k7 k8 k9 using key
  have R : Run c (fun i => P (J i)) M X s := by
    refine ⟨hc, hlim.comp (tendsto_atTop_mono k1 tendsto_id), fun i => hP _, fun i => (k7 i).draft, fun i i' =>
      h0 _ (k2 i) _ (k2 i') _ _ (k3 i) (k4 i) (k6 i) (k3 i') (k4 i') (k6 i') σ _ _ _ _ (k7 i) (k7 i'), fun i => ?_, hs, ?_⟩
    · rw [(k7 i).key]; exact (k3 i).2
    · exact (hB.tendsto k5).congr fun i => by rw [(k7 i).key]
  rcases h J M X R k8 with h1 | h1
  · obtain ⟨n, hn⟩ := eventually_atTop.1 h1
    exact k9 (2 * n) (iff_of_true (hn (2 * n) (by omega)) (by omega))
  · obtain ⟨n, hn⟩ := eventually_atTop.1 h1
    exact k9 (2 * n + 1) (iff_of_false (hn (2 * n + 1) (by omega)) (by omega))

theorem places_fixed (hO : OneKind) (hp : PortsSettle) (ht : TransportsSettle) : PlacesFixed := by
  intro c hc bound P hP hlim
  obtain ⟨ok, h1, h2⟩ := hO c hc bound P hP hlim
  refine ⟨ok, h1, fun s hs σ => ⟨Sums c s, sums_countable c s, fun θ h0 hθ a ha => ?_, fun θ hθ => ?_⟩⟩
  · exact near_of_runs hc hP hlim hs (h2 s hs) (H := fun j _ x => ⌊θ * P j⌋₊ < rimLen x (poolBirth x a))
      (A := fun j _ x => May x (poolBirth x a) a ⌊θ * P j⌋₊) fun J M X R hH => may_settles R ha h0 hθ hH
  · refine near_of_runs hc hP hlim hs (h2 s hs) (H := fun j _ x => Fits c x fun a => ⌊θ a * P j⌋₊)
      (A := fun j m x => codeWith c (P j) m x (fun a => ⌊θ a * P j⌋₊) = c) fun J M X R hH => ?_
    obtain ⟨t, h⟩ := code_fixed hp ht R hθ hH
    by_cases hc' : t = c
    · exact .inl (h.mono fun j h => h.trans hc')
    · exact .inr (h.mono fun j h h' => hc' (h.symm.trans h'))

/-- **`P1925.Gap7`.** -/
theorem Gap7_of : CriticalFK.P1925.Gap7 := fun hO _ _ _ hp ht => places_fixed hO hp ht

end CriticalFK.P2020
#print axioms CriticalFK.P2020.Gap7_of
