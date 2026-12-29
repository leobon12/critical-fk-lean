import CriticalFK.P1629Limits
import CriticalFK.P1374Cells

/-! P1629: from an arc of a rim down to one point. By `RimSupply` one bridge takes a part of the arc off, a bridge inside of its disk takes a part of
this part, and so on. The disks are nested and shrink to one point (`Sample.mesh`). None of this depends on the marks of the mosaic. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1629
open I01 P873

section defs
variable {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω)

/-- Below every arc of a rim there is a sequence of bridge children with arcs inside of the given one, and their disks shrink to a point. -/
def PathSupply : Prop := ∀ a, Present p ω a → ∀ S, ArcAt p ω a S → ∃ (b : ℕ → S12.Address) (T : ℕ → ℕ → Set ℕ) (x : ST1.Sphere),
  b 0 = a ∧ T 0 = S ∧ (∀ k, Present p ω (b k) ∧ ArcAt p ω (b k) (T k) ∧ ∀ᶠ j in atTop, T k j ⊆ S j) ∧
  (∀ k, ∃ i, b (k + 1) = child (b k) i ∧ Kid p ω false (b k) i) ∧
  ∀ ε : ℝ, 0 < ε → ∃ K, ∀ k ≥ K, ∀ᶠ j in atTop, ∀ y ∈ finitePrimaryCell p ω j (b k), dist y x < ε

end defs

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- The cell of a child is a part of the cell. -/
theorem kid_cell {f : Bool} {a : S12.Address} {i : ℕ} (h : Kid p ω f a i) : ∀ᶠ j in atTop, finitePrimaryCell p ω j (child a i) ⊆ finitePrimaryCell p ω j a := by
  filter_upwards [h] with j ⟨l, e, c, h1, h2, h3, _⟩
  have ht : requestTrace (p.finite j ω) a = callerTrace (p.finite j ω).2.1 c := by simp [requestTrace, h1]
  have hx := P872.exact_caller _ _ h1
  have := (P1374.after_keep (Q := fun D => P872.Exact D ∧ D.cell ⊆ c.disk.cell) (fun z a hz ha =>
    ⟨⟨(P872.exact_event hz.1 ha).1, (P1374.event_cells hz.1 ha).1.trans hz.2⟩,
      ⟨(P872.exact_event hz.1 ha).2, (P1374.event_cells hz.1 ha).2.trans hz.2⟩⟩) ⟨hx, subset_rfl⟩ (ht ▸ List.mem_of_getElem? h2)).1.2
  unfold finitePrimaryCell
  rw [h1, h3]
  dsimp only
  rw [P505.detachedCaller_disk]
  exact image_mono this

/-- Nested disks shrink to a point. -/
theorem shrink_point (H : Sample p ω) {b : ℕ → S12.Address} (hb : ∀ k, Present p ω (b k))
    (hc : ∀ k, ∃ i, b (k + 1) = child (b k) i ∧ Kid p ω false (b k) i) (hne : ∀ k, ∀ᶠ j in atTop, (finitePrimaryCell p ω j (b k)).Nonempty) :
    ∃ x, ∀ ε : ℝ, 0 < ε → ∃ K, ∀ k ≥ K, ∀ᶠ j in atTop, ∀ y ∈ finitePrimaryCell p ω j (b k), dist y x < ε := by
  have hlen : ∀ k, (b k).length = (b 0).length + k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => obtain ⟨i, h, -⟩ := hc k; rw [h, child_length, ih]; omega
  have hinj : Function.Injective b := fun k l h => by have := hlen k; have := hlen l; rw [h] at *; omega
  have hsub : ∀ k l, k ≤ l → ∀ᶠ j in atTop, finitePrimaryCell p ω j (b l) ⊆ finitePrimaryCell p ω j (b k) := by
    intro k l hkl
    induction l, hkl using Nat.le_induction with
    | base => exact .of_forall fun _ => subset_rfl
    | succ l _ ih =>
      obtain ⟨i, h, hk⟩ := hc l
      filter_upwards [ih, kid_cell hk] with j h1 h2
      exact (h ▸ h2).trans h1
  -- the disks become small
  have hsm : ∀ ε : ℝ, 0 < ε → ∃ K, ∀ k ≥ K, ∀ᶠ j in atTop, Small ε (finitePrimaryCell p ω j (b k)) := by
    intro ε hε
    obtain ⟨A, hA⟩ := H.mesh (ε / 2) (by positivity)
    have h1 : ∀ᶠ k in atTop, b k ∉ A := by
      have := hinj.tendsto_cofinite (A.finite_toSet.compl_mem_cofinite)
      rw [Nat.cofinite_eq_atTop] at this
      exact this
    obtain ⟨K, hK⟩ := eventually_atTop.1 h1
    exact ⟨K, fun k hk => H.small hε fun x hx y hy => hA _ (hK k hk) (hb k) x hx y hy⟩
  -- a point of every limit disk
  have hx : ∀ k, ∃ x : ST1.Sphere, ∀ ε : ℝ, 0 < ε → Small (ε / 2) ((p.limit ω).cell (b k)) → ∀ᶠ j in atTop, ∀ y ∈ finitePrimaryCell p ω j (b k), dist y x < ε := by
    intro k
    obtain ⟨j, hj, h1⟩ := ((hne k).and (H.cells (b k) 1 one_pos)).exists
    obtain ⟨y, hy⟩ := hj
    obtain ⟨x, hx, -⟩ := h1 y hy
    refine ⟨x, fun ε hε h2 => ?_⟩
    filter_upwards [H.cells (b k) (ε / 2) (by positivity)] with j h3 y hy
    obtain ⟨w, hw, h4⟩ := h3 y hy
    have := h2 w hw x hx
    linarith [dist_triangle y w x]
  choose x hx using hx
  have hx' : ∀ ε : ℝ, 0 < ε → ∃ K, ∀ k ≥ K, ∀ᶠ j in atTop, ∀ y ∈ finitePrimaryCell p ω j (b k), dist y (x k) < ε := by
    intro ε hε
    obtain ⟨A, hA⟩ := H.mesh (ε / 2) (by positivity)
    have h1 : ∀ᶠ k in atTop, b k ∉ A := by
      have := hinj.tendsto_cofinite (A.finite_toSet.compl_mem_cofinite)
      rw [Nat.cofinite_eq_atTop] at this
      exact this
    obtain ⟨K, hK⟩ := eventually_atTop.1 h1
    exact ⟨K, fun k hk => hx k ε hε fun x hx y hy => hA _ (hK k hk) (hb k) x hx y hy⟩
  have near : ∀ ε : ℝ, 0 < ε → ∃ K, ∀ k ≥ K, dist (x k) (x K) < ε := by
    intro ε hε
    obtain ⟨K, hK⟩ := hx' (ε / 2) (by positivity)
    refine ⟨K, fun k hk => ?_⟩
    obtain ⟨j, ⟨⟨y, hy⟩, h1⟩, h2, h3⟩ := (((hne k).and (hK k hk)).and ((hK K le_rfl).and (hsub K k hk))).exists
    have := dist_triangle_left (x k) (x K) y
    linarith [h1 y hy, h2 y (h3 hy)]
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 near)
  refine ⟨z, fun ε hε => ?_⟩
  obtain ⟨K, hK⟩ := hx' (ε / 2) (by positivity)
  obtain ⟨K', hK'⟩ := Metric.tendsto_atTop.1 hz (ε / 2) (by positivity)
  refine ⟨max K K', fun k hk => ?_⟩
  filter_upwards [hK k (le_of_max_le_left hk)] with j hj y hy
  linarith [hj y hy, hK' k (le_of_max_le_right hk), dist_triangle y (x k) z]

theorem pathSupply_of (H : Sample p ω) (h : RimSupply p ω) : PathSupply p ω := by
  intro a ha S hS
  let X := {q : S12.Address × (ℕ → Set ℕ) // Present p ω q.1 ∧ ArcAt p ω q.1 q.2}
  have step : ∀ q : X, ∃ (q' : X) (i : ℕ), q'.1.1 = child q.1.1 i ∧ Kid p ω false q.1.1 i ∧ ∀ᶠ j in atTop, q'.1.2 j ⊆ q.1.2 j := by
    rintro ⟨⟨a, S⟩, h1, h2⟩
    obtain ⟨i, S', k1, k2, k3, k4⟩ := h a h1 S h2
    exact ⟨⟨⟨child a i, S'⟩, k1, k3⟩, i, rfl, k2, k4⟩
  choose f hf using step
  let q : ℕ → X := fun k => Nat.rec ⟨(a, S), ha, hS⟩ (fun _ q => f q) k
  have hq : ∀ k, q (k + 1) = f (q k) := fun k => rfl
  have hc : ∀ k, ∃ i, (q (k + 1)).1.1 = child (q k).1.1 i ∧ Kid p ω false (q k).1.1 i := fun k => by
    obtain ⟨i, h1, h2, -⟩ := hf (q k); exact ⟨i, h1, h2⟩
  obtain ⟨x, hx⟩ := shrink_point H (b := fun k => (q k).1.1) (fun k => (q k).2.1) hc fun k => by
    obtain ⟨lo, len, α, ℓ, -, -, -, h1⟩ := (q k).2.2
    filter_upwards [h1] with j ⟨d, hd, _⟩
    unfold finitePrimaryCell
    rw [hd]
    exact (P1374.cell_nonempty d.disk).image _
  refine ⟨fun k => (q k).1.1, fun k => (q k).1.2, x, rfl, rfl, fun k => ⟨(q k).2.1, (q k).2.2, ?_⟩, hc, hx⟩
  induction k with
  | zero => exact .of_forall fun _ => subset_rfl
  | succ k ih =>
    obtain ⟨i, -, -, h1⟩ := hf (q k)
    filter_upwards [ih, h1] with j h2 h3
    exact h3.trans h2

end CriticalFK.P1629
#print axioms CriticalFK.P1629.pathSupply_of
