import CriticalFK.P618Layer
import CriticalFK.P618Loop
import CriticalFK.P38RoundDisks
import CriticalFK.P38NestedContainment
import CriticalFK.S49DefsCut

/-! P618, the first loop around 0 of the nested collection of the unit disk. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open scoped ENNReal

namespace CriticalFK.P618
open S10 P38 S49
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior)

theorem two_gap : 2 * heightGap = Real.pi := by unfold heightGap; ring

theorem node_conn {U : Window} {c : ℝ} {h : Fld U} {s : List ℕ} (hs : s ≠ []) (ha : P38.ActiveNode U c h s) :
    IsConnected (points (P38.nodeState U c h s).1) := by
  cases s with
  | nil => exact absurd rfl hs
  | cons n s =>
    have hi := ha.2
    show IsConnected (points (cell (P38.nodeState U c h s).1 (P38.nodeLayer U c h s) n))
    rw [P202.points_cell hi]
    exact isConnected_connectedComponentIn_iff.2 hi.1

theorem coupling_root (h : S43.U6_1a) {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    TwoValuedCoupling U c Real.pi Real.pi ((gffLaw U fun _ => c).map fun h => (h, rootLayer U c h)) := by
  have := (rootLayer_map h.1 hU c).2
  rwa [two_gap] at this

theorem measurable_root (h : S43.U6_1a) {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    Measurable (rootLayer U c) := (rootLayer_map h.1 hU c).1

/-- The law of the drop, for the selected layer. -/
theorem exit_root (h : S43.U6_1a) {U : Window} (hU : S43.BoundedDisk U) (h0 : (0 : ℂ) ∈ points U) (c : ℝ) :
    ExitLaw ((gffLaw U fun _ => c).map fun k => drop U (rootLayer U c k)) := by
  have h1 := exit_of_coupling hU h0 (coupling_root h hU c)
  have hm := measurable_root h hU c
  have hp : Measurable fun k : Fld U => ((k, rootLayer U c k) : Fld U × Layer) := measurable_id.prodMk hm
  have hd : Measurable fun x : Fld U × Layer => drop U x.2 := (measurable_drop_right U).comp measurable_snd
  rwa [Measure.map_map hd hp] at h1

theorem good_root (h : S43.U6_1a) {U : Window} (hU : S43.BoundedDisk U) (h0 : (0 : ℂ) ∈ points U) (c : ℝ) :
    ∀ᵐ k ∂gffLaw U fun _ => c, ∃ n, CellIndex U (rootLayer U c k) n ∧ (0 : ℂ) ∈ points (cell U (rootLayer U c k) n) ∧
      cell U (rootLayer U c k) n = cell0 U (rootLayer U c k) ∧ S43.BoundedDisk (cell0 U (rootLayer U c k)) := by
  have h1 := good_cell hU h0 (coupling_root h hU c)
  have hm := measurable_root h hU c
  have hp : Measurable fun k : Fld U => ((k, rootLayer U c k) : Fld U × Layer) := measurable_id.prodMk hm
  filter_upwards [ae_of_ae_map hp.aemeasurable h1] with k hk
  obtain ⟨n, a, b, d, e, -⟩ := hk
  exact ⟨n, a, b, d, e⟩

theorem lcr_round {r : ℝ} (hr : 0 < r) : lcr (roundWindow r) = Real.log r := by
  have h0 : (0 : ℂ) ∈ points (roundWindow r) := mem_ball_self hr
  have hD := dsk_of (roundWindow_boundedDisk hr) h0
  have hn : MoT.S05M2.IsNorm (roundWindow r) 0 (fun z : ℂ => (r : ℂ) * z) := by
    have h1 := round_dilation_bijection (r := 1) hr
    rw [mul_one] at h1
    refine ⟨by rw [hD.cpt_eq]; exact h1, by simp, ?_⟩
    rw [deriv_const_mul_field, deriv_id'', mul_one]
    exact_mod_cast hr
  have he := MoT.S05M2.rmap_unique hD.disky hn
  have h2 : (fun z : ℂ => (r : ℂ) * z) =ᶠ[𝓝 0] MoT.S05M2.rmap (roundWindow r) 0 :=
    he.eventuallyEq_of_mem (ball_mem_nhds 0 one_pos)
  unfold lcr
  rw [← h2.deriv_eq, deriv_const_mul_field, deriv_id'', mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]

/-- The first loop around 0 is counted once, by `aroundAt 0`. -/
theorem first_loop {U : Window} (hU : Bornology.IsBounded (points U)) {c : ℝ} {k : Fld U} {Γ : LoopCollection}
    (hΓ : S43.IsNestedReadout U c k Γ) {n : ℕ} (hn : CellIndex U (rootLayer U c k) n)
    (h0 : (0 : ℂ) ∈ points (cell U (rootLayer U c k) n)) {L : Loop}
    (hL : counting (aroundAt 0) Γ = Measure.dirac L) : S08.logRadius L = lcr (cell U (rootLayer U c k) n) := by
  rw [s43_readout_iff] at hΓ
  obtain ⟨⟨e, he⟩, hsimp⟩ := hΓ
  have ha : P38.ActiveNode U c k [n] := ⟨trivial, by
    show CellIndex U (rootLayer U c (restrictField U k)) n
    rw [P202.restrict_self]; exact hn⟩
  let s₀ : {s : List ℕ // s ≠ [] ∧ P38.ActiveNode U c k s} := ⟨[n], by simp, ha⟩
  have hbd : ∀ s, Bornology.IsBounded (points (P38.nodeState U c k s).1) := node_domain_bounded hU c k
  set i₀ := e s₀ with hi₀
  have hD : (P38.nodeState U c k [n]).1 = cell U (rootLayer U c k) n := by
    show cell U (rootLayer U c (restrictField U k)) n = _
    rw [P202.restrict_self]
  have ht₀ : (occurrenceLoop i₀).trace = frontier (onSphere (cell U (rootLayer U c k) n)) := by
    rw [hi₀, he s₀, ← hD]
  have hb₀ := hbd [n]
  have hc₀ := node_conn (by simp) ha
  rw [hD] at hb₀ hc₀
  have hs₀ : S08.surroundsZero (occurrenceLoop i₀) := (surroundsZero_iff (hsimp i₀) hb₀ hc₀ ht₀).2 h0
  have hdepth : depth Γ (occurrenceLoop i₀) = 0 := by
    unfold depth
    rw [encard_eq_zero, eq_empty_iff_forall_notMem]
    rintro i ⟨hi, hsub⟩
    obtain ⟨s, rfl⟩ := e.surjective i
    have hcs := node_conn s.2.1 s.2.2
    have hz := (surroundsZero_iff (hsimp (e s)) (hbd s) hcs (he s)).1 hi
    rw [loopInterior_eq (hsimp (e s)) (hbd s) hcs (he s)] at hsub
    obtain ⟨s, hs, has⟩ := s
    obtain ⟨t, m, rfl⟩ : ∃ t m, s = t ++ [m] := ⟨_, _, (List.dropLast_append_getLast hs).symm⟩
    have h1 : points (P38.nodeState U c k (t ++ [m])).1 ⊆ points (P38.nodeState U c k [m]).1 := by
      rw [P38.nodeState_append]; exact node_domain_subset_root _ _ _ _
    have hDm : (P38.nodeState U c k [m]).1 = cell U (rootLayer U c k) m := by
      show cell U (rootLayer U c (restrictField U k)) m = _
      rw [P202.restrict_self]
    rw [hDm] at h1
    have hmn : m = n := P202.cell_unique (h1 hz) h0
    subst hmn
    obtain ⟨x, hx⟩ : (occurrenceLoop i₀).trace.Nonempty := range_nonempty _
    have hx1 := hsub hx
    rw [ht₀] at hx
    have hx2 : x ∈ onSphere (cell U (rootLayer U c k) m) := image_mono h1 hx1
    rw [(P202.isOpen_onSphere _).frontier_eq] at hx
    exact hx.2 hx2
  have h1 : (1 : ℝ≥0∞) ≤ counting (aroundAt 0) Γ {occurrenceLoop i₀} := by
    unfold counting
    rw [Measure.restrict_apply (measurableSet_singleton _), inter_eq_left.2
      (singleton_subset_iff.2 (show occurrenceLoop i₀ ∈ {L | (Γ, L) ∈ aroundAt 0} from ⟨hs₀, hdepth⟩))]
    unfold S08.loopCounting
    rw [Measure.sum_apply _ (measurableSet_singleton _)]
    refine le_trans ?_ (ENNReal.le_tsum i₀)
    simp
  rw [hL, Measure.dirac_apply' _ (measurableSet_singleton _)] at h1
  have h2 : L = occurrenceLoop i₀ := by
    by_contra hne
    rw [indicator_of_notMem (by simpa using hne)] at h1
    simp at h1
  rw [h2]
  exact logRadius_eq (hsimp i₀) hb₀ hc₀ ht₀ h0

#print axioms first_loop
end CriticalFK.P618
