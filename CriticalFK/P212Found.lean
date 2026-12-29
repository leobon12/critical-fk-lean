import CriticalFK.P212Stable
import CriticalFK.P212Pair
import CriticalFK.P211Crosscuts
import CriticalFK.P211Sides

/-! P212: the found sets of two lines to different targets are separated off their common part. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint Metric
open scoped Classical
namespace CriticalFK.P212
open S10 P211

/-- A cell is open. -/
theorem cell_int (U : Window) (A : Layer) (n : ℕ) : interior (points (cell U A n)) = points (cell U A n) :=
  (cell U A n).isOpen.interior_eq

theorem split_after {a p : Curve} (h : a.Prefix p) : ∃ τ ∈ Icc (0 : ℝ) 1,
    a.trace = p.run '' Icc 0 τ ∧ (p.after a).trace = p.run '' Icc τ 1 := by
  obtain ⟨τ₀, h0, h1⟩ := h
  have hex : ∃ c, ∃ t ∈ unitInterval, p.part 0 t = a ∧ p.part t 1 = c := ⟨_, τ₀, h0, h1, rfl⟩
  obtain ⟨τ, hτ, h2, h3⟩ := Classical.epsilon_spec hex
  refine ⟨τ, hτ, ?_, ?_⟩
  · rw [← h2, Lib.N15_1.trace_part _ le_rfl hτ.1 hτ.2]
  · have h4 : p.after a = p.part τ 1 := h3.symm
    rw [h4, Lib.N15_1.trace_part _ hτ.1 hτ.2 le_rfl]

/-- A component of the disk off a closed set contains the disk near its closure points. -/
theorem comp_catch {a V : Set Sph} (ha : IsClosed a) (hV : IsComp (onSphere dWin \ a) V) {z : ℂ}
    (hza : pt z ∉ a) (hz : pt z ∈ closure V) : ∃ r > 0, pt '' (ball z r ∩ D) ⊆ V := by
  have ho : IsOpenEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (ha.isOpen_compl.preimage cont_pt) z hza
  refine ⟨r, hr, ?_⟩
  obtain ⟨u, hu, rfl⟩ := hV
  obtain ⟨w, ⟨v, hv, rfl⟩, hw⟩ := mem_closure_iff.1 hz _ (ho.isOpenMap _ isOpen_ball) (mem_image_of_mem pt (mem_ball_self hr))
  obtain ⟨v', hv', e⟩ := (connectedComponentIn_subset _ _ hw).1
  rw [pD] at hv'
  rw [connectedComponentIn_eq hw]
  refine IsPreconnected.subset_connectedComponentIn
    (((convex_ball z r).inter (convex_ball 0 1)).isPreconnected.image _ cont_pt.continuousOn)
    ⟨v, ⟨hv, inj_pt e ▸ hv'⟩, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨⟨w, pD ▸ hw.2, rfl⟩, hb hw.1⟩

/-- Two components with a common closure point agree. -/
theorem comp_near {a V W : Set Sph} (ha : IsClosed a) (hV : IsComp (onSphere dWin \ a) V)
    (hW : IsComp (onSphere dWin \ a) W) {z : ℂ} (hz : ‖z‖ ≤ 1) (hza : pt z ∉ a) (h1 : pt z ∈ closure V)
    (h2 : pt z ∈ closure W) : V = W := by
  obtain ⟨r, hr, h3⟩ := comp_catch ha hV hza h1
  obtain ⟨s, hs, h4⟩ := comp_catch ha hW hza h2
  have hzc : z ∈ closure D := by
    show z ∈ closure (ball (0 : ℂ) 1)
    rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.2 hz
  obtain ⟨w, hw, hwD⟩ := Metric.mem_closure_iff.1 hzc (min r s) (lt_min hr hs)
  have hw' : dist w z < min r s := by rw [dist_comm]; exact hwD
  have h5 := h3 ⟨w, ⟨mem_ball.2 (hw'.trans_le (min_le_left _ _)), hw⟩, rfl⟩
  have h6 := h4 ⟨w, ⟨mem_ball.2 (hw'.trans_le (min_le_right _ _)), hw⟩, rfl⟩
  obtain ⟨x, hx, rfl⟩ := hV
  obtain ⟨y, hy, rfl⟩ := hW
  rw [connectedComponentIn_eq h5, connectedComponentIn_eq h6]

variable {c : ℝ} {h : Fld dWin}

/-- The loops are disjoint and inside. -/
structure Loops (c : ℝ) (h : Fld dWin) : Prop where
  dis : ∀ n m, CellIndex dWin (fullLayer dWin c h) n → CellIndex dWin (fullLayer dWin c h) m → n ≠ m →
    Disjoint (closure (points (cell dWin (fullLayer dWin c h) n))) (closure (points (cell dWin (fullLayer dWin c h) m)))
  ins : ∀ n, CellIndex dWin (fullLayer dWin c h) n → closure (points (cell dWin (fullLayer dWin c h) n)) ⊆ D

/-- The line stays on the layer. -/
def OnLayer (c : ℝ) (h : Fld dWin) (p : Curve) : Prop :=
  p.trace ⊆ closure disc ∧ ∀ z ∈ D, pt z ∈ p.trace → z ∈ (fullLayer dWin c h).trace

theorem loop_off {p : Curve} (hp : OnLayer c h p) (H : Loops c h) {n : ℕ} (hn : CellIndex dWin (fullLayer dWin c h) n)
    (hm : n ∉ metLoops dWin (fullLayer dWin c h) p.trace) {z : ℂ}
    (hz : z ∈ closure (points (cell dWin (fullLayer dWin c h) n))) : pt z ∉ p.trace := by
  intro hzp
  by_cases h1 : z ∈ points (cell dWin (fullLayer dWin c h) n)
  · exact (P214.cell_subset _ _ _ h1).2 (hp.2 z (H.ins n hn hz) hzp)
  · refine hm ⟨hn, pt z, ⟨z, ⟨hz, ?_⟩, rfl⟩, hzp⟩
    rwa [cell_int]

theorem norm_le_of_mem {p : Curve} (hp : p.trace ⊆ closure disc) {z : ℂ} (hz : pt z ∈ p.trace) : ‖z‖ ≤ 1 := by
  have h1 := hp hz
  rw [disc, P103.closure_disk] at h1
  obtain ⟨w, hw, e⟩ := h1
  rw [← inj_pt e]; exact mem_closedBall_zero_iff.1 hw

/-- The rim or inside of a loop found by `p` only lies on the side of `p`. -/
theorem loop_free {q : Curve} (hq : OnLayer c h q) (H : Loops c h) {n : ℕ}
    (hn : CellIndex dWin (fullLayer dWin c h) n) (hm : n ∉ metLoops dWin (fullLayer dWin c h) q.trace) :
    closure (points (cell dWin (fullLayer dWin c h) n)) ⊆ D \ found c h q := by
  refine fun z hz => ⟨H.ins n hn hz, ?_⟩
  rintro (k | k)
  · exact loop_off hq H hn hm hz k
  · obtain ⟨m, hm', k⟩ := mem_iUnion₂.1 k
    refine disjoint_left.1 (H.dis n m hn hm'.1 ?_) hz (frontier_subset_closure k)
    rintro rfl; exact hm hm'

theorem apart_found {p q : Curve} (hp : OnLayer c h p) (hq : OnLayer c h q) (H : Loops c h)
    (hs : TargetSeparation dWin p q) : ∃ a V W, Apart (found c h p) (found c h q) a V W := by
  obtain ⟨a, hap, haq, V, W, hV, hW, hne, hV', hW'⟩ := hs
  obtain ⟨τ, hτ, hτ1, hτ2⟩ := split_after hap
  obtain ⟨σ, hσ, hσ1, hσ2⟩ := split_after haq
  have hac := closed_trace a
  have cover : ∀ {p : Curve} {τ : ℝ}, τ ∈ Icc (0 : ℝ) 1 → a.trace = p.run '' Icc 0 τ →
      (p.after a).trace = p.run '' Icc τ 1 → p.trace = a.trace ∪ (p.after a).trace := by
    intro p τ hτ e1 e2
    rw [e1, e2, ← image_union, Icc_union_Icc_eq_Icc hτ.1 hτ.2]; rfl
  have ep := cover hτ hτ1 hτ2
  have eq := cover hσ hσ1 hσ2
  have keep : ∀ {V : Set Sph}, IsComp (onSphere dWin \ a.trace) V → ∀ C : Set ℂ, IsPreconnected C →
      C ⊆ D \ pt ⁻¹' a.trace → (C ∩ pt ⁻¹' V).Nonempty → C ⊆ pt ⁻¹' V := by
    rintro _ ⟨u, hu, rfl⟩ C hC hCD ⟨x, hx, hxV⟩ z hz
    change pt z ∈ connectedComponentIn (onSphere dWin \ a.trace) u
    rw [connectedComponentIn_eq hxV]
    refine (hC.image _ cont_pt.continuousOn).subset_connectedComponentIn (mem_image_of_mem pt hx) ?_ (mem_image_of_mem pt hz)
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨⟨w, pD ▸ (hCD hw).1, rfl⟩, (hCD hw).2⟩
  have side : ∀ {p q : Curve} {V : Set Sph}, OnLayer c h p → OnLayer c h q → IsComp (onSphere dWin \ a.trace) V →
      p.trace = a.trace ∪ (p.after a).trace → q.trace = a.trace ∪ (q.after a).trace →
      (p.after a).trace ⊆ closure V → (found c h p ∩ D) \ found c h q ⊆ pt ⁻¹' V := by
    intro p q V hp hq hV ep eq hpV
    have pin : ∀ z ∈ D, pt z ∈ p.trace → pt z ∉ a.trace → pt z ∈ V := by
      intro z hz hzp hza
      rw [ep] at hzp
      obtain ⟨r, hr, hrV⟩ := comp_catch hac hV hza (hpV (hzp.resolve_left hza))
      exact hrV ⟨z, ⟨mem_ball_self hr, hz⟩, rfl⟩
    rintro z ⟨⟨hzp | hzp, hzD⟩, hzq⟩
    · exact pin z hzD hzp fun k => hzq (Or.inl (by show pt z ∈ q.trace; rw [eq]; exact Or.inl k))
    · obtain ⟨n, hn, hzn⟩ := mem_iUnion₂.1 hzp
      have hnq : n ∉ metLoops dWin (fullLayer dWin c h) q.trace := fun k => hzq (Or.inr (mem_iUnion₂.2 ⟨n, k, hzn⟩))
      have hfree := loop_free hq H hn.1 hnq
      obtain ⟨-, _, ⟨w, hw, rfl⟩, hwp⟩ := hn
      have hwc := frontier_subset_closure hw
      refine keep hV (closure (points (cell dWin (fullLayer dWin c h) n))) (P211.cell_preconn _ _ _).closure
        (fun v hv => ⟨(hfree hv).1, fun k => (hfree hv).2 (Or.inl (by show pt v ∈ q.trace; rw [eq]; exact Or.inl k))⟩)
        ⟨w, hwc, pin w (hfree hwc).1 hwp fun k => (hfree hwc).2 (Or.inl (by show pt w ∈ q.trace; rw [eq]; exact Or.inl k))⟩
        (frontier_subset_closure hzn)
  refine ⟨pt ⁻¹' a.trace, pt ⁻¹' V, pt ⁻¹' W, ?_, ?_, ?_, keep hV, keep hW, side hp hq hV ep eq hV', side hq hp hW eq ep hW'⟩
  · exact fun z hz => Or.inl (by show pt z ∈ p.trace; rw [ep]; exact Or.inl hz)
  · exact fun z hz => Or.inl (by show pt z ∈ q.trace; rw [eq]; exact Or.inl hz)
  · refine disjoint_left.2 fun z hz hz' => hne ?_
    obtain ⟨x, hx, rfl⟩ := hV
    obtain ⟨y, hy, rfl⟩ := hW
    rw [connectedComponentIn_eq hz, connectedComponentIn_eq hz']

/-- After leaving `q` the line `p` does not come back to it. -/
theorem tail_off {p q : Curve} (hp : p.trace ⊆ closure disc) (hs : TargetSeparation dWin p q) (hi : p.Simple)
    {t₀ t : ℝ} (h0 : 0 ≤ t₀) (ht : t₀ ≤ t) (h1 : t ≤ 1) (hq : p.run t₀ ∉ q.trace) : p.run t ∉ q.trace := by
  intro hc
  obtain ⟨a, hap, haq, V, W, hV, hW, hne, hV', hW'⟩ := hs
  obtain ⟨τ, hτ, hτ1, hτ2⟩ := split_after hap
  obtain ⟨σ, hσ, hσ1, hσ2⟩ := split_after haq
  have hac := closed_trace a
  have eq : q.trace = a.trace ∪ (q.after a).trace := by
    rw [hσ1, hσ2, ← image_union, Icc_union_Icc_eq_Icc hσ.1 hσ.2]; rfl
  have h2 : τ < t₀ := by
    by_contra k
    exact hq (by rw [eq, hτ1]; exact Or.inl ⟨t₀, ⟨h0, not_lt.1 k⟩, rfl⟩)
  have hta : p.run t ∉ a.trace := by
    rw [hτ1]; rintro ⟨s, hs, e⟩
    have := hi ⟨hs.1, hs.2.trans hτ.2⟩ ⟨h0.trans ht, h1⟩ e
    linarith [hs.2]
  have hm : p.run t ∈ p.trace := ⟨t, ⟨h0.trans ht, h1⟩, rfl⟩
  have h3 : p.run t ∈ closure disc := hp hm
  rw [disc, P103.closure_disk] at h3
  obtain ⟨z, hz, e⟩ := h3
  rw [← e] at hta hc
  refine hne (comp_near hac hV hW (mem_closedBall_zero_iff.1 hz) hta (hV' ?_) (hW' ?_))
  · rw [hτ2, e]; exact ⟨t, ⟨by linarith, h1⟩, rfl⟩
  · rw [eq] at hc; exact hc.resolve_left hta

end CriticalFK.P212
