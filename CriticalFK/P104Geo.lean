import CriticalFK.P104Chart
import CriticalFK.P103Run
import CriticalFK.P101Chart
import CriticalFK.P112Parent

/-! P104: the component of the target, for times which decrease to a limit. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT Metric
open scoped NNReal ENNReal ComplexOrder
namespace CriticalFK.P104
open S05
open P103 (Tame parentTrace_continuous)

/-- **The trace never reaches the target.** -/
theorem trace_ne {d : MarkedD} {g : Geometry} (hg : Tame g) (hx : ‖d.1.2‖ = 1) (hy : ‖d.2‖ = 1) (h : d.1.2 ≠ d.2) (s : ℝ≥0) :
    parentTrace d g s ≠ d.2 := by
  have hw := hg.2 s
  have e1 := P101.unitChart_eq (d := d) hx hy h hw
  have e2 : unitParentChart d (S04.cayley (g.full s)) = parentTrace d g s := by
    unfold unitParentChart parentTrace
    rw [ite_eq_right (P101.cayley_ne_one _), P101.uncayley_cayley hw]
  rw [← e2, e1]
  intro h0
  have hs := P101.mid_sq (x := d.1.2) (y := d.2) hx hy
  have hm := P101.mid_im (x := d.1.2) (y := d.2) hx hy h
  have hm1 := P101.mid_norm d.1.2 d.2
  set m := P101.mid d.1.2 d.2
  have hd := P110.mo_den hm hw
  have hx0 : d.1.2 ≠ 0 := fun h => by rw [h, norm_zero] at hx; exact zero_ne_one hx
  have hm0 : m ≠ 0 := fun h => by rw [h, norm_zero] at hm1; exact zero_ne_one hm1
  have h2 : P110.Mo d.1.2 m (g.full s) = d.1.2 * m ^ 2 := h0.trans hs.symm
  unfold P110.Mo at h2
  rw [div_eq_iff hd] at h2
  have h3 : m * g.full s + 1 = m * (g.full s + m) := mul_left_cancel₀ (mul_ne_zero hx0 hm0) (by rw [h2]; ring)
  have h4 : m ^ 2 = 1 := by linear_combination -h3
  have h5 : (m - 1) * (m + 1) = 0 := by linear_combination h4
  rcases mul_eq_zero.1 h5 with h6 | h6
  · rw [sub_eq_zero.1 h6] at hm; simp at hm
  · rw [eq_neg_of_add_eq_zero_left h6] at hm; simp at hm

section Sets
variable {d : MarkedD} {g : Geometry}

theorem trace_closed (hg : Tame g) (s : ℝ≥0) : IsClosed (parentTrace d g '' Icc 0 s) :=
  (isCompact_Icc.image (parentTrace_continuous d hg)).isClosed

/-- Points off the trace stay off for times a little later, uniformly on closed sets. -/
theorem trace_later (hg : Tame g) {s : ℝ≥0} {C : Set ℂ} (hC : IsClosed C) (h : Disjoint C (parentTrace d g '' Icc 0 s)) :
    ∀ᶠ u in 𝓝 s, Disjoint C (parentTrace d g '' Icc 0 u) := by
  have h0 : parentTrace d g s ∉ C := fun h1 => disjoint_left.1 h h1 ⟨s, ⟨zero_le, le_rfl⟩, rfl⟩
  have h1 : ∀ᶠ v in 𝓝 s, parentTrace d g v ∉ C := (parentTrace_continuous d hg).continuousAt.eventually (hC.isOpen_compl.mem_nhds h0)
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  filter_upwards [Metric.ball_mem_nhds s hδ] with u hu
  refine disjoint_left.2 fun z hz => ?_
  rintro ⟨v, hv, rfl⟩
  by_cases hvs : v ≤ s
  · exact disjoint_left.1 h hz ⟨v, ⟨zero_le, hvs⟩, rfl⟩
  · push Not at hvs
    refine h2 (lt_of_le_of_lt ?_ (mem_ball.1 hu)) hz
    rw [NNReal.dist_eq, NNReal.dist_eq, abs_of_pos (sub_pos.2 (NNReal.coe_lt_coe.2 hvs)),
      abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 (hvs.le.trans hv.2)))]
    exact sub_le_sub_right (NNReal.coe_le_coe.2 hv.2) _

theorem cap_sub_disk {q : ℂ} {ε : ℝ} : cap q ε ⊆ IGBlueprint.D := inter_subset_left

theorem comp_sub {s : ℝ≥0} {U : Set ℂ} (hU : IsComp (complementAt d g s) U) {S : Set ℂ} (hS : IsPreconnected S) (h1 : S ⊆ complementAt d g s)
    (h2 : (S ∩ U).Nonempty) : S ⊆ U := by
  obtain ⟨z, hz, rfl⟩ := hU
  obtain ⟨p, hp, hpU⟩ := h2
  rw [connectedComponentIn_eq hpU]
  exact hS.subset_connectedComponentIn hp h1

theorem radial_cap {q : ℂ} (hq : ‖q‖ = 1) {ε : ℝ} (_ : 0 < ε) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (h2 : 1 - ε < r) : (r : ℂ) * q ∈ cap q ε := by
  constructor
  · rw [mem_ball_zero_iff, norm_mul, hq, mul_one, Complex.norm_real, Real.norm_of_nonneg h0]; exact h1
  · rw [mem_ball_iff_norm, show (r : ℂ) * q - q = ((r - 1 : ℝ) : ℂ) * q by push_cast; ring, norm_mul, hq, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith)]; linarith

/-- A cap off the trace lies in the component of the target. -/
theorem cap_sub {s : ℝ≥0} (hy : ‖d.2‖ = 1) {U : Set ℂ} (hU : IsTargetComponent d g s U) {ε : ℝ} (hε : 0 < ε)
    (h : cap d.2 ε ⊆ complementAt d g s) : cap d.2 ε ⊆ U := by
  obtain ⟨h1, δ, hδ, h2⟩ := hU
  refine comp_sub h1 (cap_convex _ _).isPreconnected h ?_
  have hlt : max (max 0 (1 - ε)) (max 0 (1 - δ)) < 1 := max_lt (max_lt one_pos (by linarith)) (max_lt one_pos (by linarith))
  obtain ⟨r, hr, hr1⟩ := exists_between hlt
  have a1 := (le_max_left _ _).trans_lt hr
  have a2 := (le_max_right _ _).trans_lt hr
  exact ⟨(r : ℂ) * d.2, radial_cap hy hε ((le_max_left _ _).trans a1.le) hr1 ((le_max_right _ _).trans_lt a1), h2 r ⟨a2, hr1⟩⟩

theorem disj_compl {s : ℝ≥0} {S C : Set ℂ} (hS : S ⊆ IGBlueprint.D) (h : S ⊆ C) (hd : Disjoint C (parentTrace d g '' Icc 0 s)) :
    S ⊆ complementAt d g s := fun _ hz => ⟨hS hz, disjoint_left.1 hd (h hz)⟩

theorem target_open (hg : Tame g) {s : ℝ≥0} {U : Set ℂ} (hU : IsComp (complementAt d g s) U) :
    IsOpen U ∧ IsConnected U ∧ U ⊆ complementAt d g s :=
  P103.comp_facts (isCompact_Icc.image (parentTrace_continuous d hg)) hU

/-- **Filling.** The components of the target at slightly later times contain a fixed cap at the target and exhaust the component. -/
theorem fill (hg : Tame g) (hx : ‖d.1.2‖ = 1) (hy : ‖d.2‖ = 1) (hxy : d.1.2 ≠ d.2) {s : ℝ≥0} {sn : ℕ → ℝ≥0} (hs : Tendsto sn atTop (𝓝 s))
    {U : Set ℂ} (hU : IsTargetComponent d g s U) {Un : ℕ → Set ℂ} (hUn : ∀ n, IsTargetComponent d g (sn n) (Un n)) :
    (∃ ε : ℝ, 0 < ε ∧ cap d.2 ε ⊆ U ∧ ∀ᶠ n in atTop, cap d.2 ε ⊆ Un n) ∧ ∀ p ∈ U, ∃ V ∈ 𝓝 p, ∀ᶠ n in atTop, V ⊆ Un n := by
  have hd : d.2 ∉ parentTrace d g '' Icc 0 s := by rintro ⟨u, -, h⟩; exact trace_ne hg hx hy hxy u h
  obtain ⟨r, hr, hrd⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((trace_closed hg s).isOpen_compl.mem_nhds hd)
  have hdis : Disjoint (closedBall d.2 r) (parentTrace d g '' Icc 0 s) := disjoint_left.2 fun z hz h => hrd hz h
  have hcb : cap d.2 r ⊆ closedBall d.2 r := inter_subset_right.trans ball_subset_closedBall
  have a1 : cap d.2 r ⊆ U := cap_sub hy hU hr (disj_compl cap_sub_disk hcb hdis)
  have a2 : ∀ᶠ n in atTop, cap d.2 r ⊆ Un n := (hs.eventually (trace_later hg isClosed_closedBall hdis)).mono fun n hn =>
    cap_sub hy (hUn n) hr (disj_compl cap_sub_disk hcb hn)
  refine ⟨⟨r, hr, a1, a2⟩, fun p hp => ?_⟩
  obtain ⟨o1, o2, o3⟩ := target_open hg hU.1
  have hq : (((1 - min r 1 / 2 : ℝ) : ℂ) * d.2) ∈ cap d.2 r := by
    have h1 : 0 < min r 1 := lt_min hr one_pos
    have h2 := min_le_left r 1
    have h3 := min_le_right r 1
    exact radial_cap hy hr (by linarith) (by linarith) (by linarith)
  set q := ((1 - min r 1 / 2 : ℝ) : ℂ) * d.2
  obtain ⟨γ, hγ⟩ := (o1.isConnected_iff_isPathConnected.1 o2).joinedIn p hp q (a1 hq)
  obtain ⟨ρ, hρ, hρU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (o1.mem_nhds hp)
  set C : Set ℂ := closedBall p ρ ∪ range γ with hC
  have hCc : IsClosed C := isClosed_closedBall.union (isCompact_range γ.continuous).isClosed
  have hCU : C ⊆ U := union_subset hρU (by rintro _ ⟨t, rfl⟩; exact hγ t)
  have hCp : IsPreconnected C := IsPreconnected.union p (mem_closedBall_self hρ.le) ⟨0, γ.source⟩ (convex_closedBall _ _).isPreconnected
    (isPreconnected_range γ.continuous)
  have hCd : Disjoint C (parentTrace d g '' Icc 0 s) := disjoint_left.2 fun z hz h => (o3 (hCU hz)).2 h
  refine ⟨closedBall p ρ, closedBall_mem_nhds p hρ, ?_⟩
  filter_upwards [a2, hs.eventually (trace_later hg hCc hCd)] with n h1 h2
  refine subset_union_left.trans (comp_sub (hUn n).1 hCp ?_ ⟨q, Or.inr ⟨1, γ.target⟩, h1 hq⟩)
  exact disj_compl (fun z hz => (o3 (hCU hz)).1) Subset.rfl h2

end Sets

/-! ### The normalized chart -/

theorem probe_eq {U V : Set ℂ} (hVU : V ⊆ U) (hU : ∃ n, rationalPoint n ∈ U) (h : rationalPoint (firstProbe U) ∈ V) : firstProbe V = firstProbe U := by
  classical
  have hV : ∃ n, rationalPoint n ∈ V := ⟨_, h⟩
  have e1 : firstProbe V = Nat.find hV := dite_eq_left hV
  have e2 : firstProbe U = Nat.find hU := dite_eq_left hU
  refine le_antisymm ?_ ?_
  · rw [e1]; exact Nat.find_min' hV h
  · rw [e1, e2]; exact Nat.find_min' hU (hVU (Nat.find_spec hV))

theorem probe_mem {U : Set ℂ} (hU : ∃ n, rationalPoint n ∈ U) : rationalPoint (firstProbe U) ∈ U := by
  classical
  have e2 : firstProbe U = Nat.find hU := dite_eq_left hU
  rw [e2]; exact Nat.find_spec hU

theorem inverse_diff {f : ℂ → ℂ} {U : Set ℂ} (h : IsComponentChart U f) : DifferentiableOn ℂ (inverseChart f) U := by
  have hO : IsOpen U := h.2.image_eq ▸ QuantumZipper.CA.isOpen_image_of_injOn isOpen_ball h.1 h.2.injOn isOpen_ball Subset.rfl
  have hc : ContinuousOn (inverseChart f) U := by
    refine continuousOn_iff'.2 fun O hOo => ⟨f '' (O ∩ IGBlueprint.D), QuantumZipper.CA.isOpen_image_of_injOn isOpen_ball h.1 h.2.injOn
      (hOo.inter isOpen_ball) inter_subset_right, ?_⟩
    ext p; constructor
    · rintro ⟨h1, hp⟩
      obtain ⟨h2, h3⟩ := P103.inverseChart_spec h.2 hp
      exact ⟨⟨_, ⟨h1, h2⟩, h3⟩, hp⟩
    · rintro ⟨⟨z, ⟨hz, hzD⟩, rfl⟩, hp⟩
      obtain ⟨h2, h3⟩ := P103.inverseChart_spec h.2 hp
      exact ⟨by show inverseChart f (f z) ∈ O; rw [h.2.injOn h2 hzD h3]; exact hz, hp⟩
  intro p hp
  obtain ⟨h2, h3⟩ := P103.inverseChart_spec h.2 hp
  have hd := (h.1.differentiableAt (isOpen_ball.mem_nhds h2)).hasDerivAt
  have hne := QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball h.1 h.2.injOn h2
  refine (HasDerivAt.of_local_left_inverse (hc.continuousAt (hO.mem_nhds hp)) hd hne ?_).differentiableAt.differentiableWithinAt
  filter_upwards [hO.mem_nhds hp] with w hw using (P103.inverseChart_spec h.2 hw).2

/-- The selected chart is normalized, and continuous on the closed disk. -/
theorem chart_normal {U : Set ℂ} (hU : P103.Good U) (h : IsComponentChart U (componentChart U)) :
    NChart (componentChart U) (inverseChart (componentChart U)) U (rationalPoint (firstProbe U)) ∧
      ContinuousOn (componentChart U) (closedBall 0 1) := by
  have h0 : (0 : ℂ) ∈ IGBlueprint.D := mem_ball_self one_pos
  have hne : ¬ componentChart U = fun _ => 0 := fun h1 => by
    rw [h1] at h
    have := h.2.injOn h0 (show (1 / 2 : ℂ) ∈ IGBlueprint.D by rw [IGBlueprint.D, mem_ball_zero_iff]; norm_num) rfl
    norm_num at this
  have hc : ContinuousOn (componentChart U) (closedBall 0 1) := by
    rcases P103.componentChart_cases hU with h1 | h1
    · exact h1.2.2.2.1
    · exact absurd h1 hne
  have hex : ∃ f : ℂ → ℂ, IsComponentChart U f ∧ f 0 = rationalPoint (firstProbe U) ∧ (deriv f 0).im = 0 ∧ 0 < (deriv f 0).re := by
    by_contra h1; exact hne (dite_eq_right h1)
  have e : componentChart U = radialExtension hex.choose := dite_eq_left hex
  obtain ⟨-, h2, h3, h4⟩ := hex.choose_spec
  have heq : EqOn (componentChart U) hex.choose IGBlueprint.D := fun z hz => by rw [e]; exact P103.radial_inside hz
  have hd : deriv (componentChart U) 0 = deriv hex.choose 0 := heq.deriv isOpen_ball h0
  exact ⟨⟨h.1, h.2, by rw [heq h0, h2], by rw [hd]; exact Complex.lt_def.2 ⟨h4, h3.symm⟩,
    fun z hz => by
      obtain ⟨h5, h6⟩ := P103.inverseChart_spec h.2 (h.2.mapsTo hz)
      exact h.2.injOn h5 hz h6, inverse_diff h⟩, hc⟩

end CriticalFK.P104
