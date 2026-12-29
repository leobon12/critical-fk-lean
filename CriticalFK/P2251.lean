import CriticalFK.P2179Plan
import CriticalFK.P1158Tree
import CriticalFK.P1479Finite

/-! P2251: `P2179.Gap4`, the labels of rings. **One label for every number**: an inner side is a list; an outer side is read after the step at which the filling is cut off, and this step is unique, because the disks which one caller cuts off at different steps have no common dart (`P913.trace_split`)
and the filling has a boundary from some size on (`pos_ev`). **No label on both sides**: the disk which is cut off and the disk which stays have no common dart (`P913.event_split`); the same holds for the two disks of the central ring (`P1158.callers_apart`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2251
open I01 P1548 P2153 P2179
open P598 (kid)
open P2178 (RimAt SlotAt sideName)

/-! ### Finite incidence -/

theorem kid_inj {a a' : S12.Address} {i i' : ℕ} (h : kid a i = kid a' i') : a = a' ∧ i = i' := by
  rw [P2066.kid_child, P2066.kid_child] at h
  unfold P873.child at h
  split_ifs at h with h1 h2 h2
  · exact ⟨h1.trans h2.symm, by simpa using h⟩
  · have := congrArg List.length h
    exact absurd (List.length_eq_zero_iff.1 (by simpa using this)) h2
  · have := congrArg List.length h
    exact absurd (List.length_eq_zero_iff.1 (by simpa using this)) h1
  · simpa using h

theorem sideName_inj {k k' : Fin 2} (h : sideName k = sideName k') : k = k' := by
  fin_cases k <;> fin_cases k' <;> simp_all [sideName]

/-- Labels on the boundary of a disk are names of its darts. -/
theorem no_common {n : ℕ+} {M : ST1.Decorated n} {D E : EmbeddedDisk M} (h : Disjoint (range D.dart) (range E.dart)) {ℓ : ℕ} (h1 : ℓ ∈ D.boundary) (h2 : ℓ ∈ E.boundary) : False := by
  obtain ⟨-, -, d, -, e1⟩ := (P656.boundary_mem D).1 h1
  obtain ⟨-, -, d', -, e2⟩ := (P656.boundary_mem E).1 h2
  exact disjoint_left.1 h (mem_range_self d) ⟨d', P656.sideNumber_injective (e2.trans e1.symm)⟩

variable {x : PalmSample} {a : S12.Address} {c : FanCaller (ST1.representative x.2.1.1.1)}

/-- The disks which one caller cuts off have no common darts. -/
theorem trace_apart {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) :
    (callerTrace x c).Pairwise fun e f => Disjoint (range e.child.dart) (range f.child.dart) := by
  unfold callerTrace
  cases c.target x with
  | none => exact List.Pairwise.nil
  | some t => exact (P913.trace_split _ _).1

/-- **One step for every disk with a boundary.** -/
theorem step_unique (hc : finiteCaller x a = some c) {I I' : ℕ} {e e'} (h : (requestTrace x a)[I]? = some e) (h' : (requestTrace x a)[I']? = some e')
    (hd : e.child = e'.child) (h0 : 0 < e.child.filling.1) : I = I' := by
  have ht : requestTrace x a = callerTrace x.2.1 c := by simp [requestTrace, hc]
  rw [ht] at h h'
  obtain ⟨l1, q1⟩ := List.getElem?_eq_some_iff.1 h
  obtain ⟨l2, q2⟩ := List.getElem?_eq_some_iff.1 h'
  have hp := List.pairwise_iff_getElem.1 (trace_apart x.2.1 c)
  have key : ¬ Disjoint (range e.child.dart) (range e.child.dart) := fun h =>
    disjoint_left.1 h (mem_range_self (P656.slotDart e.child h0 0)) (mem_range_self _)
  rcases lt_trichotomy I I' with hl | hl | hl
  · have := hp _ _ l1 l2 hl
    rw [q1, q2, ← hd] at this
    exact absurd this key
  · exact hl
  · have := hp _ _ l2 l1 hl
    rw [q1, q2, ← hd] at this
    exact absurd this key

theorem label_mem {z : PeelState (ST1.representative x.2.1.1.1)} (hz : z.Valid) {s : F14.Side} {n ℓ : ℕ} (h : (sideLabels z.frame s)[n]? = some (ℓ,n)) : ℓ ∈ z.disk.boundary := by
  rw [P1647.mem_boundary hz]
  rcases P1647.mem_sideLabels.1 (List.mem_of_getElem? h) with ⟨-, h⟩ | ⟨i, -, h⟩
  · exact .inl h
  · exact .inr (.inr ⟨s, i, h⟩)

section Sample
variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω}

theorem rim_one {j : ℕ} {d : S12.Address} {n ℓ ℓ' : ℕ} (h : RimAt y ω j d n ℓ) (h' : RimAt y ω j d n ℓ') : ℓ = ℓ' := by
  obtain ⟨c, h1, h2⟩ := h
  obtain ⟨c', h3, h4⟩ := h'
  cases h1.symm.trans h3
  exact Option.some.inj (h2.symm.trans h4)

/-- Outer sides: one label. -/
theorem outer_one {j : ℕ} {a : S12.Address} {i n ℓ ℓ' : ℕ} (h0 : ∀ c, finiteCaller (y.primary.finite j ω) (kid a i) = some c → 0 < c.disk.filling.1)
    (h : OuterAt y ω j a i n ℓ) (h' : OuterAt y ω j a i n ℓ') : ℓ = ℓ' := by
  obtain ⟨c, e, I, k, runs, q1, q2, q3, q4, -, -, z, q5, q6⟩ := h
  obtain ⟨c', e', I', k', runs', r1, r2, r3, r4, -, -, z', r5, r6⟩ := h'
  cases q1.symm.trans r1
  have hd := congrArg FanCaller.disk (Option.some.inj (q3.symm.trans r3))
  rw [P505.detachedCaller_disk, P505.detachedCaller_disk] at hd
  have h1 := h0 _ q3
  rw [P505.detachedCaller_disk] at h1
  obtain rfl := step_unique q1 q2 r2 hd h1
  cases q2.symm.trans r2
  have hk := q4.symm.trans r4
  simp only [F14.Step.face.injEq] at hk
  obtain rfl := sideName_inj hk.1
  cases q5.symm.trans r5
  exact congrArg Prod.fst (Option.some.inj (q6.symm.trans r6))

/-- The outer and the inner side have no common label. -/
theorem outer_inner {j : ℕ} {a : S12.Address} {i n n' ℓ : ℕ} (h : OuterAt y ω j a i n ℓ) (h' : RimAt y ω j (kid a i) n' ℓ) : False := by
  obtain ⟨c, e, I, k, runs, q1, q2, q3, -, -, -, z, q5, q6⟩ := h
  obtain ⟨c', r1, r2⟩ := h'
  cases q3.symm.trans r1
  rw [P505.detachedCaller_disk] at r2
  obtain ⟨z₀, -, hp, -, hs⟩ := P1479.state_before q1 q2
  cases hs.symm.trans q5
  exact no_common (P913.event_split hp).2.2 (List.mem_of_getElem? r2) (label_mem hp.2.1 q6)

/-- The two sides of the central ring. -/
theorem central {j n n' ℓ : ℕ} (h : RimAt y ω j [] n ℓ) (h' : RimAt y ω j [0] n' ℓ) : False := by
  obtain ⟨c, h1, h2⟩ := h
  obtain ⟨c', h3, h4⟩ := h'
  exact no_common (P1158.callers_apart h1 h3 (by simp) (by simp [P594.Above])) (List.mem_of_getElem? h2) (List.mem_of_getElem? h4)

/-- From some size on the caller g has a boundary. -/
theorem pos_ev (S : P1860.Fit y ω) (g : S12.Address) : ∀ᶠ j in atTop, ∀ c, finiteCaller (y.primary.finite j ω) g = some c → 0 < c.disk.filling.1 := by
  obtain ⟨w, hw, -, h0, -⟩ := S.sam.tree.node g
  have hl := P874.length_limit S.sam.fine.base.scale hw (S.sam.fine.base.node _) (F := fun j => (P594.diskPerimeter g (y.primary.finite j ω) : ℝ) / y.primary.scale j)
    (.of_forall fun j d hd => by simp [P594.diskPerimeter, hd])
  rw [P594.perimeter_eq, hw] at hl
  filter_upwards [hl.eventually (lt_mem_nhds h0)] with j h1 c hc
  refine Nat.pos_of_ne_zero fun h => ?_
  simp [P594.diskPerimeter, hc, h] at h1

theorem labels_of (S : P1860.Fit y ω) : Labels y ω := by
  constructor
  · intro g d _
    filter_upwards [pos_ev S g] with j h0 n ℓ ℓ' h h'
    unfold P2179.Ring at h h'
    split_ifs at h h'
    · exact rim_one h h'
    · obtain ⟨a, i, rfl, h⟩ := h
      obtain ⟨a', i', e, h'⟩ := h'
      obtain ⟨rfl, rfl⟩ := kid_inj e
      exact outer_one h0 h h'
  · intro g d d' hd hd' hne
    refine .of_forall fun j n n' ℓ h h' => ?_
    rcases hd with ⟨rfl, hd⟩ | ⟨h1, -, -, hd⟩
    · rcases hd' with ⟨-, hd'⟩ | ⟨h1, -⟩
      · simp only [P2179.Ring, true_or, ite_true] at h h'
        rcases hd with rfl | rfl <;> rcases hd' with rfl | rfl
        · exact hne rfl
        · exact central h h'
        · exact central h' h
        · exact hne rfl
      · exact h1 rfl
    · rcases hd' with ⟨h2, -⟩ | ⟨-, -, -, hd'⟩
      · exact h1 h2
      unfold P2179.Ring at h h'
      split_ifs at h h' with h3 h4 h4
      · exact hne ((h3.resolve_left h1).trans (h4.resolve_left h1).symm)
      · obtain rfl := h3.resolve_left h1
        obtain ⟨a, i, rfl, h'⟩ := h'
        exact outer_inner h' h
      · obtain rfl := h4.resolve_left h1
        obtain ⟨a, i, rfl, h⟩ := h
        exact outer_inner h h'
      · obtain ⟨a, i, rfl, rfl⟩ := hd.resolve_left fun h => h3 (.inr h)
        obtain ⟨a', i', e, rfl⟩ := hd'.resolve_left fun h => h4 (.inr h)
        exact hne (by rw [(kid_inj e).1])

end Sample

/-- **`P2179.Gap4`.** The two S48 steps are used only for the positive perimeters in the limit (`P2078.fit`). -/
theorem Gap4_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P2179.Gap4 := by
  intro Ω _ _ y hy
  filter_upwards [P2078.fit h1 h3 hy] with ω S
  exact labels_of S

end CriticalFK.P2251
#print axioms CriticalFK.P2251.Gap4_of
