import CriticalFK.P1823Plan
import CriticalFK.P1822Kids
import CriticalFK.P1587Descend
import CriticalFK.P1697Trees
import CriticalFK.P1479Finite

/-! P1848: germs. If the children which are cut off just before a time come near to a finite set, then the germ at this time is one point,
and the finite sets converge to it. One surface, one sample, no chart. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1848
open I01 P1153 P701 P1823 P1374
open P560 (LabelFine)

variable {Ω : Type} [MeasurableSpace Ω]

/-- What is used of one sample. -/
structure Sam (x : RawSurfaceData Ω) (ω : Ω) : Prop where
  fine : P1587.Fine x.primary ω
  typ : P1697.Typ x.primary ω
  tree : P1159.TreeGood (x.primary.limit ω).tree
  labels : LabelFine (x.primary.limit ω).tree
  kid : ∀ a, ∃ n w, (x.primary.limit ω).tree (P873.child a n) = .inr w ∧ w.2.1 = true

/-- Nested sets which come near to finite sets have one common limit point. -/
theorem nest {X : Type*} [MetricSpace X] [CompactSpace X] {W : ℕ → Set X} (hW : Antitone W) (h0 : ∀ m, (W m).Nonempty)
    {Y : ℕ → Type*} {S : ∀ j, Set (Y j)} {f : ∀ j, Y j → X} (hS : ∀ᶠ j in atTop, (S j).Nonempty)
    (h : ∀ ε : ℝ, 0 < ε → ∃ m, ∀ z ∈ W m, ∀ᶠ j in atTop, ∀ y ∈ S j, dist (f j y) z < ε) :
    ∃ w, (⋂ m, closure (W m)) = {w} ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ y ∈ S j, dist (f j y) w < ε := by
  obtain ⟨w, hw⟩ : (⋂ m, closure (W m)).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ (fun m => closure_mono (hW (Nat.le_succ m)))
      (fun m => (h0 m).closure) isClosed_closure.isCompact fun m => isClosed_closure
  have near : ∀ ε : ℝ, 0 < ε → ∀ w ∈ ⋂ m, closure (W m), ∀ᶠ j in atTop, ∀ y ∈ S j, dist (f j y) w < ε := by
    intro ε hε w hw
    obtain ⟨m, hm⟩ := h (ε / 2) (half_pos hε)
    obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.1 (mem_iInter.1 hw m) (ε / 2) (half_pos hε)
    filter_upwards [hm z hz] with j hj y hy
    rw [dist_comm] at hd
    linarith [dist_triangle (f j y) z w, hj y hy]
  refine ⟨w, Subset.antisymm (fun w' hw' => ?_) (singleton_subset_iff.2 hw), fun ε hε => near ε hε w hw⟩
  by_contra hne
  have hd : 0 < dist w' w := dist_pos.2 hne
  obtain ⟨j, ⟨y, hy⟩, h1, h2⟩ := (hS.and ((near _ (half_pos hd) w hw).and (near _ (half_pos hd) w' hw'))).exists
  linarith [dist_triangle_left w' w (f j y), h1 y hy, h2 y hy]

section node
variable {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode}

/-- The perimeter of a child is the size of its jump. -/
theorem kid_perim (H : P1587.Fine p ω) (hv : (p.limit ω).tree a = .inr v) {n : ℕ} {I : ℕ → ℕ} {τ : ℝ≥0} (hI : At p ω a v I τ)
    (hk : ∀ᶠ j in atTop, ∃ e c, (requestTrace (p.finite j ω) a)[I j]? = some e ∧ finiteCaller (p.finite j ω) a = some c ∧
      finiteCaller (p.finite j ω) (P873.child a n) = some (detachedCaller (p.finite j ω).2.1 c e)) :
    |G (path v) τ| = P594.perimOf ((p.limit ω).tree (P873.child a n)) := by
  obtain ⟨w, hw⟩ := P1160.present_all H.good (P873.child a n)
  have hl := P874.length_limit H.base.scale hw (H.base.node _) (F := fun j => (P594.diskPerimeter (P873.child a n) (p.finite j ω) : ℝ) / p.scale j)
    (.of_forall fun j d hd => by simp [P594.diskPerimeter, hd])
  rw [P594.perimeter_eq] at hl
  refine eq_of_forall_dist_le fun ε hε => ?_
  rw [Real.dist_eq]
  have h3 : 0 < ε / 3 := by positivity
  obtain ⟨j, ⟨e, c, q1, q2, q3⟩, h1, h2, h4, hP⟩ := (hk.and ((hI.size H.base hv h3).and ((H.base.ring a (ε / 3) h3).and
    ((Metric.tendsto_nhds.1 hl _ h3).and (H.base.scale.eventually_gt_atTop 0))))).exists
  have ht : requestTrace (p.finite j ω) a = callerTrace (p.finite j ω).2.1 c := by simp [requestTrace, q2]
  have he := List.mem_of_getElem? q1
  obtain ⟨h5, h6⟩ := child_size (ht ▸ he) (by positivity : 0 ≤ ε / 3 * p.scale j) (h2 e he)
  have h7 : (P594.diskPerimeter (P873.child a n) (p.finite j ω) : ℝ) = e.child.filling.1 := by
    simp [P594.diskPerimeter, q3, P505.detachedCaller_disk]
  rw [h7, Real.dist_eq] at h4
  have h8 := abs_le.1 (h1 e q1)
  have h9 := abs_lt.1 h4
  have h10 := div_le_div_of_nonneg_right h5 hP.le
  have h11 := div_le_div_of_nonneg_right h6 hP.le
  rw [sub_div, mul_div_cancel_right₀ _ hP.ne'] at h11
  rw [abs_le]; constructor <;> linarith [h8.1, h8.2, h9.1, h9.2]

theorem le_top_of_life {τ : ℝ≥0} (h : (τ : ℝ) ≤ (life v).toReal) : τ ≤ top v := by
  rw [← NNReal.coe_le_coe, top, Real.coe_toNNReal _ (by positivity)]; linarith

/-- Jumps just before a time. -/
theorem jump_before (H : P1587.Fine p ω) (hv : (p.limit ω).tree a = .inr v) {τ : ℝ≥0} (h0 : 0 < τ) (hτ : (τ : ℝ) ≤ (life v).toReal)
    {u : ℝ} (hu : u < τ) : ∃ σ : ℝ≥0, u < σ ∧ σ < τ ∧ G (path v) σ ≠ 0 := by
  have hu' : u.toNNReal < τ := by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal']; exact max_lt hu (NNReal.coe_pos.2 h0)
  obtain ⟨σ, ⟨h1, h2⟩, h3⟩ := (P1160.node_good H.good hv).jumps hu' hτ
  exact ⟨σ, (Real.le_coe_toNNReal u).trans_lt (NNReal.coe_lt_coe.2 h1), h2, h3⟩

end node

theorem child_ne (a b : S12.Address) (n : ℕ) : childAddress a n ++ b ≠ [] ∧ childAddress a n ++ b ≠ [0] := by
  unfold childAddress
  split_ifs with h
  · simp
  · obtain ⟨i, l, rfl⟩ := List.exists_cons_of_ne_nil h
    simp

theorem below_child (a b : S12.Address) (n : ℕ) : P598.below' (childAddress a n) b = childAddress a n ++ b := by
  have h : childAddress a n ≠ [] := by unfold childAddress; split_ifs <;> simp
  unfold P598.below'
  rw [ite_eq_right h]

theorem trace_nonempty (η : ST3.Loop) : η.trace.Nonempty := range_nonempty _

/-- **The germ at a time is one point**, and sets near to the children cut off just before converge to it. -/
theorem germ_point {x : RawSurfaceData Ω} {ω : Ω} (S : Sam x ω) (hL : LoopsFit x ω) {a : S12.Address} {v : S12.PrimaryNode}
    (hv : (x.primary.limit ω).tree a = .inr v) {τ : ℝ≥0} (h0 : 0 < τ) (hτ : (τ : ℝ) ≤ (life v).toReal) {A : Parts x.primary ω}
    (hA : ∀ᶠ j in atTop, (A j).Nonempty)
    (h : ∀ ε : ℝ, 0 < ε → ∃ u : ℝ, u < τ ∧ ∀ σ : ℝ≥0, u < σ → σ < τ → G (path v) σ ≠ 0 → ∀ K, At x.primary ω a v K σ →
      ∀ᶠ j in atTop, ∀ e, (requestTrace (x.primary.finite j ω) a)[K j]? = some e → ∀ y ∈ A j, ∀ y' ∈ e.child.cell,
        dist (x.primary.placement ω j y) (x.primary.placement ω j y') < ε) :
    ∃ w, germ (treeView x ω) a τ = {w} ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ y ∈ A j, dist (gaugePlacement .marks x ω j y) w < ε := by
  have H := S.fine
  have hjump : ∀ σ : ℝ≥0, jumpAt (treeView x ω).2 a σ = G (path v) σ := fun σ => by
    change ((x.primary.limit ω).tree a).elim _ _ = _; rw [hv]; rfl
  refine nest (W := fun m : ℕ => windowRaw (treeView x ω) a (Ioo ((τ : ℝ) - 1 / ((m : ℝ) + 1)) τ)) ?_ ?_ hA ?_
  · intro m m' hm
    refine iUnion_mono fun n => iUnion_subset fun ⟨σ, h1, h2⟩ => subset_iUnion_of_subset ⟨σ, ⟨lt_of_le_of_lt ?_ h1.1, h1.2⟩, h2⟩ subset_rfl
    have : (m : ℝ) ≤ m' := by exact_mod_cast hm
    have := one_div_le_one_div_of_le (show (0 : ℝ) < (m : ℝ) + 1 by positivity) (show (m : ℝ) + 1 ≤ m' + 1 by linarith)
    linarith
  · intro m
    obtain ⟨σ, h1, h2, h3⟩ := jump_before H hv h0 hτ (show (τ : ℝ) - 1 / ((m : ℝ) + 1) < τ by
      have : 0 < 1 / ((m : ℝ) + 1) := by positivity
      linarith)
    obtain ⟨K, n, hK, hn⟩ := jump_kid H.base hv (le_top_of_life ((NNReal.coe_le_coe.2 h2.le).trans hτ)) h3
    have hp := kid_perim H hv hK hn
    obtain ⟨k, w, hw, hw'⟩ := S.kid (P873.child a n)
    have hc : P873.child (P873.child a n) k = childAddress a n ++ [k] := by
      change childAddress (childAddress a n) k = _
      have : childAddress a n ≠ [] := by simpa using (child_ne a [] n).1
      rw [childAddress, ite_eq_right this]
    rw [hc] at hw
    obtain ⟨i, hi⟩ := (hL _ (child_ne a [k] n).1 (child_ne a [k] n).2 (by unfold SignAt; rw [hw]; exact hw')).1
    obtain ⟨z, hz⟩ := trace_nonempty (ST3.occurrenceLoop i)
    refine ⟨z, mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨⟨σ, ⟨h1, NNReal.coe_lt_coe.2 h2⟩, by rwa [hjump], by rw [hjump]; exact hp⟩,
      mem_iUnion.2 ⟨[k], mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨hi, hz⟩⟩⟩⟩⟩⟩
  · intro ε hε
    obtain ⟨δ, hδ, hg⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous (gaugeMap .marks (x.sphere ω).1).continuous) (ε / 2) (half_pos hε)
    obtain ⟨u, hu, hnear⟩ := h δ hδ
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hu)
    refine ⟨m, fun z hz => ?_⟩
    obtain ⟨n, hz⟩ := mem_iUnion.1 hz
    obtain ⟨⟨σ, hσ, h1, h2⟩, hz⟩ := mem_iUnion.1 hz
    obtain ⟨b, hz⟩ := mem_iUnion.1 hz
    rw [hjump] at h1 h2
    obtain ⟨K, σ', h3, hK, hn⟩ := P1483.kid_step H.base H.full hv n
    obtain rfl : σ = σ' := S.tree.ties a v hv σ σ' h1 (h2.trans (kid_perim H hv hK hn).symm)
    have hs : SignAt (treeView x ω).2 (childAddress a n ++ b) := by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hz
      obtain ⟨hi, -⟩ := mem_iUnion.1 hi
      exact hi.1
    have hz' := (hL _ (child_ne a b n).1 (child_ne a b n).2 hs).2 z hz (ε / 2) (half_pos hε)
    filter_upwards [hn, hz', hnear σ (by linarith [hσ.1]) (NNReal.coe_lt_coe.1 hσ.2) h1 K hK] with j ⟨e, c, q1, q2, q3⟩ ⟨d, r1, q, r2, r3⟩ h4 y hy
    have h5 : x.primary.placement ω j q ∈ finitePrimaryCell x.primary ω j (P598.below' (childAddress a n) b) := by
      rw [below_child]; unfold finitePrimaryCell; rw [r1]; exact mem_image_of_mem _ r2
    have h6 := P1587.cell_below x.primary ω j (childAddress a n) b h5
    change _ ∈ finitePrimaryCell x.primary ω j (P873.child a n) at h6
    rw [kid_cell q3] at h6
    obtain ⟨q', hq', e1⟩ := h6
    have h7 := h4 e q1 y hy q' hq'
    rw [e1] at h7
    have h8 : dist (gaugePlacement .marks x ω j y) (gaugePlacement .marks x ω j q) < ε / 2 := hg h7
    linarith [dist_triangle (gaugePlacement .marks x ω j y) (gaugePlacement .marks x ω j q) z]

end CriticalFK.P1848
#print axioms CriticalFK.P1848.germ_point
