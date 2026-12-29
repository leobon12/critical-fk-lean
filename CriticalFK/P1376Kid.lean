import CriticalFK.P1376Node
import CriticalFK.P1376Touch

/-! P1376: each jump of a limit node has its own child; before a jump there are jumps with small
children. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1376
open S08 I01 P1153

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode}

/-- The step which any fine matching gives to the time `σ` detaches the child number `m`. -/
def KidOf (p : PrimaryData Ω) (ω : Ω) (a : S12.Address) (v : S12.PrimaryNode) (σ : ℝ≥0) (m : ℕ) : Prop :=
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ᶠ j in atTop, ∀ ε ≤ ε₁, ∀ R,
    Matched (p.finite j ω) a (p.scale j) (G (path v)) (upTo v) ε R → ∃ i e c, R i σ ∧
      (requestTrace (p.finite j ω) a)[i]? = some e ∧ finiteCaller (p.finite j ω) a = some c ∧
      finiteCaller (p.finite j ω) (P873.child a m) = some (detachedCaller (p.finite j ω).2.1 c e) ∧
      0 < e.child.filling.1

theorem kid_of (g : Good p ω) (hv : (p.limit ω).tree a = .inr v) {σ : ℝ≥0} (hσ : σ ≤ upTo v)
    (h0 : G (path v) σ ≠ 0) : ∃ m, KidOf p ω a v σ m := by
  have h1 : 0 < |G (path v) σ| := abs_pos.2 h0
  obtain ⟨κ, hκ, k1, k2⟩ := cutoff_exists (Good.big v) (show 0 < |G (path v) σ| / 2 by positivity)
  obtain ⟨J, ε₀, C⟩ := ctx g hv hκ k2
  have hκ' : (0:ℝ) < κ := by exact_mod_cast hκ
  have hJ : σ ∈ J := ((C.sep ε₀ le_rfl).mem σ).2 ⟨hσ, by linarith⟩
  obtain ⟨m, hm⟩ := kid g hv hκ C hJ
  refine ⟨m, ε₀, C.pos, ?_⟩
  filter_upwards [hm, C.scale.eventually_gt_atTop 0, g.ring a (κ / 2) (by positivity)]
    with j ⟨i, e, c, q1, q2, q3, q4⟩ hP hr ε hε R M
  have S := C.sep ε hε
  obtain ⟨σ', h2, h3, h4, h5⟩ := of_rank M S hP q1
  obtain rfl := rk_inj h2 hJ h4 h5
  refine ⟨i, e, c, h3, q2, q3, q4, ?_⟩
  have h6 := (big_iff M S hP h3 q2).2 h2
  have ht : requestTrace (p.finite j ω) a = callerTrace (p.finite j ω).2.1 c := by simp [requestTrace, q3]
  have he := List.mem_of_getElem? q2
  have h7 := (child_size (δ := κ / 2 * p.scale j) (ht ▸ he) (by positivity) (hr e he)).2
  have h8 : (0:ℝ) < e.child.filling.1 := by nlinarith [mul_pos hκ' hP]
  exact_mod_cast h8

theorem kid_inj (g : Good p ω) (hv : (p.limit ω).tree a = .inr v) {σ σ' : ℝ≥0} {m : ℕ}
    (h : KidOf p ω a v σ m) (h' : KidOf p ω a v σ' m) : σ = σ' := by
  obtain ⟨ε₁, h1, h2⟩ := h
  obtain ⟨ε₂, h3, h4⟩ := h'
  obtain ⟨j, h2, h4, R, M⟩ := (h2.and (h4.and
    (matched_ev g.scale hv (g.node a) (g.life a v hv) g.ring (lt_min h1 h3)))).exists
  obtain ⟨i, e, c, q1, q2, q3, q4, q5⟩ := h2 _ (min_le_left _ _) R M
  obtain ⟨i', e', c', r1, r2, r3, r4, r5⟩ := h4 _ (min_le_right _ _) R M
  cases q3.symm.trans r3
  have ht : requestTrace (p.finite j ω) a = callerTrace (p.finite j ω).2.1 c := by simp [requestTrace, q3]
  rw [ht] at q2 r2
  obtain rfl := step_unique q2 r2 q5 (Option.some.inj (q4.symm.trans r4))
  exact M.left q1 r1

theorem cell_nonempty {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M} (h : 0 < D.filling.1) :
    D.cell.Nonempty := by
  obtain ⟨d, -⟩ := P487.bd_exists D.filling.2 h 0
  exact ⟨_, P872.mem_edge d (P506.sideOrigin_mem_trace M _)⟩

/-- Jump times accumulate at each jump time from below. -/
theorem jumps_infinite (g : Good p ω) (hv : (p.limit ω).tree a = .inr v) {u τ : ℝ≥0} (hu : u < τ)
    (hτ : G (path v) τ ≠ 0) : {σ | σ ∈ Ioo u τ ∧ G (path v) σ ≠ 0}.Infinite := by
  intro hf
  obtain ⟨σ, h1, h2⟩ := g.dense a v hv u τ hu hτ
  obtain ⟨s, hs, hmin⟩ := hf.exists_minimalFor id _ ⟨σ, h1, h2⟩
  obtain ⟨w, hw, h3⟩ := g.dense a v hv u s hs.1.1 hs.2
  exact (not_le_of_gt hw.2) (hmin ⟨⟨hw.1, hw.2.trans hs.1.2⟩, h3⟩ hw.2.le)

/-- **A jump just before `τ` with a small child.** -/
theorem small_before (g : Good p ω) (hv : (p.limit ω).tree a = .inr v) {u τ : ℝ≥0} (hu : u < τ)
    (hK : τ ≤ upTo v) (hτ : G (path v) τ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ ∈ Ioo u τ, ∃ m, KidOf p ω a v σ m ∧ Small ε ((p.limit ω).cell (P873.child a m)) := by
  by_contra hn
  push Not at hn
  have hk : ∀ σ ∈ {σ | σ ∈ Ioo u τ ∧ G (path v) σ ≠ 0}, ∃ m, KidOf p ω a v σ m := fun σ hσ =>
    kid_of g hv (hσ.1.2.le.trans hK) hσ.2
  choose! m hm using hk
  refine jumps_infinite g hv hu hτ (Finite.of_finite_image (f := m) ((g.small a ε hε).subset ?_) ?_)
  · rintro _ ⟨σ, hσ, rfl⟩
    exact hn σ hσ.1 _ (hm σ hσ)
  · intro σ hσ σ' hσ' h
    exact kid_inj g hv (hm σ hσ) (h ▸ hm σ' hσ')

/-- The active edge after a run touches what the run has taken off. -/
theorem touch_run {x : PalmSample} {n : S12.Address} (hf : mosaicCaller x n = finiteCaller x a) {l i : ℕ}
    (hl : l < i) {z} (hz : mosaicState x n i = some z) :
    ∃ y ∈ activeEdgeTrace z, y ∈ exploredCell x a l i := by
  obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp hz
  have ht : mosaicTrace x n = callerTrace x.2.1 c := by simp [mosaicTrace, hc]
  rw [ite_eq_right (Nat.succ_ne_zero i), Nat.add_sub_cancel, ← ht] at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨z', h1, h2, h3, -⟩ := P872.step_data hc he
  obtain ⟨y, hy, hy'⟩ := touch h3 (vert_state h1) h2
  refine ⟨y, hy, i, e, by omega, by omega, ?_, Or.inr ⟨z', ?_, hy'⟩⟩
  · have hs : mosaicTrace x n = requestTrace x a := by simp only [mosaicTrace, requestTrace, hf]
    rw [← hs]; exact he
  · simpa only [mosaicState, requestState, hf] using h1

end CriticalFK.P1376
#print axioms CriticalFK.P1376.small_before
#print axioms CriticalFK.P1376.touch_run
