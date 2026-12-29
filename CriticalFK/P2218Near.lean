import CriticalFK.P2218Step

/-! P2218, part 2: closeness of two families of edges along an ultrafilter of sizes (`Cl`): joined by few meetings (`Cl.link`), touched by common small sets (`Cl.touch`), and one step of a caller: a slot which is taken off at a step of a time
without its jump step is near the active edge (`off_act`), active edges of steps on one side of the jump are near each other (`act_act`, `act_pre`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2218
open I01 S08 S03 S48 P1153 P1374 P1644 P1376 P2178
open P1798 (sg state_ex state_next)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω}

/-- The points of the edge with the label ℓ. -/
def edge (y : RawSurfaceData Ω) (ω : Ω) (j ℓ : ℕ) : Set (ST1.FlagSphere (ST1.representative (y.primary.finite j ω).2.1.1.1).1.val) :=
  ⋃ s : TutteSide (ST1.representative (y.primary.finite j ω).2.1.1.1), ⋃ _ : sideNumber s = ℓ, tutteSideTrace _ s

theorem mem_edge {j ℓ : ℕ} {q} : q ∈ edge y ω j ℓ ↔ ∃ s, sideNumber s = ℓ ∧ q ∈ tutteSideTrace _ s := by simp only [edge, mem_iUnion, exists_prop]

/-- Two families of edges have at most the distance c along U. -/
def Cl (y : RawSurfaceData Ω) (ω : Ω) (U : Filter ℕ) (c : ℝ) (ℓ ℓ' : ℕ → ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ j in U, ∀ q ∈ edge y ω j (ℓ j), ∀ q' ∈ edge y ω j (ℓ' j), dist (gaugePlacement .marks y ω j q) (gaugePlacement .marks y ω j q') < c + η

variable {U : Filter ℕ} {c c' : ℝ} {ℓ ℓ' ℓ'' : ℕ → ℕ}

theorem Cl.symm (h : Cl y ω U c ℓ ℓ') : Cl y ω U c ℓ' ℓ := fun η hη => (h η hη).mono fun j h q hq q' hq' => by rw [dist_comm]; exact h q' hq' q hq

theorem Cl.trans (h : Cl y ω U c ℓ ℓ') (h' : Cl y ω U c' ℓ' ℓ'') (h0 : ∀ᶠ j in U, (edge y ω j (ℓ' j)).Nonempty) : Cl y ω U (c + c') ℓ ℓ'' := fun η hη => by
  filter_upwards [h _ (half_pos hη), h' _ (half_pos hη), h0] with j h1 h2 ⟨m, hm⟩ q hq q' hq'
  linarith [h1 q hq m hm, h2 m hm q' hq', dist_triangle (gaugePlacement .marks y ω j q) (gaugePlacement .marks y ω j m) (gaugePlacement .marks y ω j q')]

theorem Cl.left (h : Cl y ω U 0 ℓ ℓ') (h' : Cl y ω U c ℓ' ℓ'') (h0 : ∀ᶠ j in U, (edge y ω j (ℓ' j)).Nonempty) : Cl y ω U c ℓ ℓ'' := by simpa using h.trans h' h0

theorem Cl.right (h : Cl y ω U c ℓ ℓ') (h' : Cl y ω U 0 ℓ' ℓ'') (h0 : ∀ᶠ j in U, (edge y ω j (ℓ' j)).Nonempty) : Cl y ω U c ℓ ℓ'' := by simpa using h.trans h' h0

theorem Cl.le (h : Cl y ω U c ℓ ℓ') (hc : c ≤ c') : Cl y ω U c' ℓ ℓ' := fun η hη => (h η hη).mono fun j h q hq q' hq' => (h q hq q' hq').trans_le (by linarith)

theorem Cl.congr (h : Cl y ω U c ℓ ℓ') {m m' : ℕ → ℕ} (e : ∀ᶠ j in U, ℓ j = m j) (e' : ∀ᶠ j in U, ℓ' j = m' j) : Cl y ω U c m m' := fun η hη => by
  filter_upwards [h η hη, e, e'] with j h1 h2 h3
  rw [← h2, ← h3]; exact h1

/-- Two kinds of sizes. -/
theorem Cl.split (P : ℕ → Prop) (h1 : Cl y ω (U ⊓ 𝓟 {j | P j}) c ℓ ℓ') (h2 : Cl y ω (U ⊓ 𝓟 {j | ¬ P j}) c ℓ ℓ') : Cl y ω U c ℓ ℓ' := fun η hη => by
  filter_upwards [eventually_inf_principal.1 (h1 η hη), eventually_inf_principal.1 (h2 η hη)] with j a1 a2
  by_cases h : P j
  exacts [a1 h, a2 h]

theorem Cl.ultra (h : ∀ V : Ultrafilter ℕ, (V : Filter ℕ) ≤ U → Cl y ω V c ℓ ℓ') : Cl y ω U c ℓ ℓ' := fun η hη => by
  refine Filter.mem_iff_ultrafilter.2 fun V hV => h V hV η hη

theorem Cl.mono {U' : Filter ℕ} (h : Cl y ω U c ℓ ℓ') (hU : U' ≤ U) : Cl y ω U' c ℓ ℓ' := fun η hη => hU (h η hη)

variable (S : P1860.Fit y ω)

/-- Small sets in the placement are small in the chart. -/
theorem chart_small {ε : ℝ} (hε : 0 < ε) : ∃ δ, 0 < δ ∧ ∀ j q q', dist (y.primary.placement ω j q) (y.primary.placement ω j q') < δ → dist (gaugePlacement .marks y ω j q) (gaugePlacement .marks y ω j q') < ε := by
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous (P2078.Φ y ω).continuous) ε hε
  exact ⟨δ, hδ, fun j q q' h => hu h⟩

include S

/-- One edge is small. -/
theorem edge_small {η : ℝ} (hη : 0 < η) : ∀ᶠ j in atTop, ∀ ℓ, ∀ q ∈ edge y ω j ℓ, ∀ q' ∈ edge y ω j ℓ, dist (gaugePlacement .marks y ω j q) (gaugePlacement .marks y ω j q') < η := by
  obtain ⟨δ, hδ, h⟩ := chart_small (y := y) (ω := ω) hη
  filter_upwards [S.sam.fine.flags _ (half_pos hδ)] with j hj ℓ q hq q' hq'
  obtain ⟨s, h1, h2⟩ := mem_edge.1 hq
  obtain ⟨s', h1', h2'⟩ := mem_edge.1 hq'
  cases P656.sideNumber_injective (h1.trans h1'.symm)
  obtain ⟨m, hm⟩ := P873.trace_small (y.primary.placement ω j) hj s
  refine h j q q' ?_
  linarith [dist_triangle_right (y.primary.placement ω j q) (y.primary.placement ω j q') m, hm q h2, hm q' h2']

/-- **Few meetings.** -/
theorem Cl.link (hU : U ≤ atTop) (K : ℕ) (h : ∀ᶠ j in U, Link (ST1.representative (y.primary.finite j ω).2.1.1.1) K (ℓ j) (ℓ' j)) : Cl y ω U 0 ℓ ℓ' := fun η hη => by
  have hK : (0:ℝ) < K + 2 := by positivity
  filter_upwards [h, hU (edge_small S (div_pos hη hK))] with j h1 h2 q hq q' hq'
  have key : ∀ (K' : ℕ) (u v : ℕ), Link (ST1.representative (y.primary.finite j ω).2.1.1.1) K' u v → ∀ q ∈ edge y ω j u, ∀ q' ∈ edge y ω j v,
      dist (gaugePlacement .marks y ω j q) (gaugePlacement .marks y ω j q') < (K' + 1) * (η / (K + 2)) := by
    intro K'
    induction K' with
    | zero => rintro u v rfl q hq q' hq'; simpa using h2 u q hq q' hq'
    | succ K' ih =>
      have := div_pos hη hK
      rintro u v (h3 | ⟨w, h3, m, h4, h5⟩) q hq q' hq'
      · refine (ih u v h3 q hq q' hq').trans ?_; push_cast; linarith
      · have a1 := ih u w h3 q hq m (mem_edge.2 h4)
        have a2 := h2 v m (mem_edge.2 h5) q' hq'
        push_cast
        linarith [dist_triangle (gaugePlacement .marks y ω j q) (gaugePlacement .marks y ω j m) (gaugePlacement .marks y ω j q')]
  have := key K _ _ h1 q hq q' hq'
  have e : ((K:ℝ) + 1) * (η / (K + 2)) ≤ η := by
    rw [← mul_div_assoc, div_le_iff₀ hK]; nlinarith
  linarith

/-- **Edges which common small sets touch.** -/
theorem Cl.touch (hU : U ≤ atTop) (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in U, ∃ D, Small ε (y.primary.placement ω j '' D) ∧ (∃ q ∈ D, q ∈ edge y ω j (ℓ j)) ∧ ∃ q ∈ D, q ∈ edge y ω j (ℓ' j)) : Cl y ω U 0 ℓ ℓ' := fun η hη => by
  obtain ⟨δ, hδ, hc⟩ := chart_small (y := y) (ω := ω) (show 0 < η / 3 by positivity)
  filter_upwards [h δ hδ, hU (edge_small S (show 0 < η / 3 by positivity))] with j ⟨D, h1, ⟨q₁, h2, h3⟩, q₂, h4, h5⟩ h6 q hq q' hq'
  have b1 := h6 _ q hq q₁ h3
  have b2 := h6 _ q₂ h5 q' hq'
  have b3 := hc j q₁ q₂ (h1 _ (mem_image_of_mem _ h2) _ (mem_image_of_mem _ h4))
  linarith [dist_triangle (gaugePlacement .marks y ω j q) (gaugePlacement .marks y ω j q₁) (gaugePlacement .marks y ω j q'),
    dist_triangle (gaugePlacement .marks y ω j q₁) (gaugePlacement .marks y ω j q₂) (gaugePlacement .marks y ω j q')]

omit S
/-! ### Points of the edges of one caller -/

variable {a : S12.Address} {j : ℕ}

/-- A label of the rim of a disk is an edge in this disk. -/
theorem edge_cell {D : EmbeddedDisk (ST1.representative (y.primary.finite j ω).2.1.1.1)} {l : ℕ} (h : l ∈ D.boundary) : (edge y ω j l).Nonempty ∧ edge y ω j l ⊆ D.cell := by
  obtain ⟨d, -, hd⟩ := P1312.mem_boundary.1 h
  refine ⟨⟨_, mem_edge.2 ⟨_, hd, P506.sideOrigin_mem_trace _ _⟩⟩, fun q hq => ?_⟩
  obtain ⟨s, h1, h2⟩ := mem_edge.1 hq
  cases P656.sideNumber_injective (h1.trans hd.symm)
  exact P1487.trace_cell D d h2

theorem act_edge {z : PeelState (ST1.representative (y.primary.finite j ω).2.1.1.1)} : activeEdgeTrace z ⊆ edge y ω j z.frame.active := by
  intro q hq
  obtain ⟨d, hq⟩ := mem_iUnion.1 hq
  obtain ⟨hd, hq⟩ := mem_iUnion.1 hq
  exact mem_edge.2 ⟨_, hd, hq⟩

variable {n : S12.Address} (hf : mosaicCaller (y.primary.finite j ω) n = finiteCaller (y.primary.finite j ω) a) (h0 : 0 < (requestTrace (y.primary.finite j ω) a).length)
include hf h0

theorem on_cell {i u l : ℕ} {k : Fin 2} (h : On (y.primary.finite j ω) a k i u l) {z} (hz : requestState (y.primary.finite j ω) a i = some z) : (edge y ω j l).Nonempty ∧ edge y ω j l ⊆ z.disk.cell := by
  obtain ⟨z', h1, h2⟩ := h
  cases h1.symm.trans hz
  exact edge_cell ((P1649.mem_boundary (good_state hf h0 h1).1).2 (.inr (.inr ⟨_, _, h2⟩)))

theorem act_cell {i l : ℕ} (h : Act (y.primary.finite j ω) a i l) : (edge y ω j l).Nonempty := by
  obtain ⟨z, h1, rfl⟩ := h
  exact (edge_cell ((P1649.mem_boundary (good_state hf h0 h1).1).2 (.inl rfl))).1

theorem target_cell {i : ℕ} {z} (h : requestState (y.primary.finite j ω) a i = some z) : (edge y ω j z.frame.target).Nonempty :=
  (edge_cell ((P1649.mem_boundary (good_state hf h0 h).1).2 (.inr (.inl rfl)))).1

/-- The active edge at a step is in what the step takes off. -/
theorem act_in {l r i : ℕ} (h1 : l ≤ i) (h2 : i < r) {e} (he : (requestTrace (y.primary.finite j ω) a)[i]? = some e) :
    ∃ q ∈ exploredCell (y.primary.finite j ω) a l r, q ∈ edge y ω j (act (y.primary.finite j ω) a i) := by
  obtain ⟨z, hz⟩ := state_ex he
  obtain ⟨q, hq⟩ := active_nonempty (good_state hf h0 hz).1
  refine ⟨q, ⟨i, e, h1, h2, he, .inr ⟨z, hz, P1312.active_exposed hq⟩⟩, ?_⟩
  rw [Act.eq ⟨z, hz, rfl⟩]; exact act_edge hq

omit h0 in
/-- The active edge touches what the steps before it took off. -/
theorem act_next {l i : ℕ} (h1 : l < i) {z} (hz : requestState (y.primary.finite j ω) a i = some z) :
    ∃ q ∈ exploredCell (y.primary.finite j ω) a l i, q ∈ edge y ω j (act (y.primary.finite j ω) a i) := by
  obtain ⟨q, h2, h3⟩ := touch_run hf h1 (by rw [P873.state_same hf]; exact hz)
  refine ⟨q, h3, ?_⟩
  rw [Act.eq ⟨z, hz, rfl⟩]; exact act_edge h2

omit h0 in
/-- A slot which a step takes off is joined to the active edge or in what the step takes off. -/
theorem off_in {i u l : ℕ} {k : Fin 2} {e} (he : (requestTrace (y.primary.finite j ω) a)[i]? = some e) (h : On (y.primary.finite j ω) a k i u l) (hu : Len (y.primary.finite j ω) a k (i + 1) ≤ u) :
    Link (ST1.representative (y.primary.finite j ω).2.1.1.1) 2 l (act (y.primary.finite j ω) a i) ∨ ∃ q ∈ exploredCell (y.primary.finite j ω) a i (i + 1), q ∈ edge y ω j l := by
  rcases gone hf he h hu with h1 | ⟨-, -, h1⟩
  · exact .inl h1.2.1
  · obtain ⟨⟨q, hq⟩, h2⟩ := edge_cell (y := y) (ω := ω) (List.mem_of_getElem? h1)
    exact .inr ⟨q, ⟨i, e, le_rfl, Nat.lt_succ_self _, he, .inl (h2 hq)⟩, hq⟩

end CriticalFK.P2218
