import CriticalFK.P1076Transfer
import CriticalFK.P1076Disk
import CriticalFK.P205Side
import CriticalFK.P863Cell

/-! P1122: spherical cells are recovered from their planar windows. A Jordan
disk contains the pole exactly when its plane window contains a neighbourhood
of infinity. The existential hierarchy clause becomes a list of conditions on
the canonical spherical cells. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1122
open S10 P801 P1013

/-- The window contains a neighbourhood of infinity. -/
def Far (W : Window) : Prop := ∃ n : ℕ, {w : ℂ | (n : ℝ) < ‖w‖} ⊆ points W

/-- The spherical cell of a planar window, with the pole restored. -/
def fill (W : Window) : Set Sph := {x | x ∈ onSphere W ∨ (x = pole ∧ Far W)}

theorem pt_ne_pole (z : ℂ) : pt z ≠ pole := OnePoint.coe_ne_infty z

theorem pt_mem_fill {W : Window} {z : ℂ} : pt z ∈ fill W ↔ z ∈ points W := by
  constructor
  · rintro (h | h)
    · exact (OnePoint.coe_injective.mem_set_image).1 h
    · exact (pt_ne_pole z h.1).elim
  · exact fun h => Or.inl ⟨z, h, rfl⟩

theorem pole_mem_fill {W : Window} : pole ∈ fill W ↔ Far W := by
  constructor
  · rintro (⟨z, -, h⟩ | h)
    · exact (pt_ne_pole z h).elim
    · exact h.2
  · exact fun h => Or.inr ⟨rfl, h⟩

theorem preimage_fill (W : Window) : pt ⁻¹' fill W = points W := by
  ext z; exact pt_mem_fill

theorem isOpen_fill (W : Window) : IsOpen (fill W) := by
  by_cases h : Far W
  · have hp : (OnePoint.infty : Sph) ∈ fill W := pole_mem_fill.2 h
    refine (OnePoint.isOpen_iff_of_mem hp).2 ?_
    have he : (OnePoint.some ⁻¹' fill W : Set ℂ) = points W := preimage_fill W
    rw [he]
    have hc : IsClosed (points W)ᶜ := W.isOpen.isClosed_compl
    refine ⟨hc, ?_⟩
    obtain ⟨n, hn⟩ := h
    refine (isCompact_closedBall (0 : ℂ) n).of_isClosed_subset hc fun w hw => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hh
    exact hw (hn (not_le.1 hh))
  · have he : fill W = onSphere W := by
      ext x
      exact ⟨fun hx => hx.resolve_right fun hh => h hh.2, Or.inl⟩
    rw [he]
    exact OnePoint.isOpenMap_coe _ W.isOpen

theorem far_of_open {A : Set Sph} (hA : IsOpen A) {W : Window}
    (he : pt ⁻¹' A = points W) (hp : pole ∈ A) : Far W := by
  obtain ⟨n, hn⟩ := P209.exists_far hA hp
  exact ⟨n, fun w hw => he.subset (hn (show (n : ℝ) ≤ ‖w‖ from le_of_lt hw))⟩

theorem fill_subset_closure (W : Window) : fill W ⊆ closure (onSphere W) := by
  rintro x (hx | ⟨rfl, n, hn⟩)
  · exact subset_closure hx
  · refine mem_closure_iff.2 fun O hO hp => ?_
    obtain ⟨m, hm⟩ := P209.exists_far hO hp
    let t : ℕ := max m n + 1
    have ht : ‖(t : ℂ)‖ = t := Complex.norm_natCast t
    have h1 : (m : ℝ) ≤ t := by
      exact_mod_cast (le_max_left m n).trans (Nat.le_succ _)
    have h2 : (n : ℝ) < t := by
      exact_mod_cast (le_max_right m n).trans_lt (Nat.lt_succ_self _)
    exact ⟨pt (t : ℂ), hm (show (m : ℝ) ≤ ‖(t : ℂ)‖ by rw [ht]; exact h1),
      ⟨(t : ℂ), hn (show (n : ℝ) < ‖(t : ℂ)‖ by rw [ht]; exact h2), rfl⟩⟩

theorem rim_preconnected {A : Set Sph} (hA : JordanDisk A) : IsPreconnected (frontier A) := by
  obtain ⟨-, f, hf, -, he⟩ := Lib.N46_1.disk_rim A hA
  rw [← he]
  exact (isPreconnected_sphere (by simp [Complex.rank_real_complex]) (0 : ℂ) 1).image _ hf

theorem rim_nontrivial {A : Set Sph} (hA : JordanDisk A) : (frontier A).Nontrivial := by
  obtain ⟨-, f, -, hi, he⟩ := Lib.N46_1.disk_rim A hA
  have h1 : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
  have h2 : (-1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
  rw [← he]
  refine ⟨_, mem_image_of_mem f h1, _, mem_image_of_mem f h2, fun h => ?_⟩
  have := hi h1 h2 h
  norm_num at this

/-- A Jordan disk is recovered from its plane window, including the pole. -/
theorem eq_fill_of_jordan {A : Set Sph} (hA : JordanDisk A) {W : Window}
    (he : pt ⁻¹' A = points W) : A = fill W := by
  have hAo : IsOpen A := (Lib.N46_1.disk_rim A hA).1
  have hfin (z : ℂ) : pt z ∈ A ↔ pt z ∈ fill W := by
    rw [pt_mem_fill, ← he]; rfl
  have hpole : pole ∈ A ↔ pole ∈ fill W := by
    refine ⟨fun h => pole_mem_fill.2 (far_of_open hAo he h), fun h => ?_⟩
    by_contra hn
    have hsub : fill W ⊆ closure A := (fill_subset_closure W).trans
      (closure_mono (by rintro _ ⟨z, hz, rfl⟩; exact (hfin z).2 (pt_mem_fill.2 hz)))
    have hpf : pole ∈ frontier A := by
      rw [hAo.frontier_eq]; exact ⟨hsub h, hn⟩
    obtain ⟨y, hy, hyp⟩ := (rim_nontrivial hA).exists_ne pole
    obtain ⟨w, hw, hwF, hwp⟩ := rim_preconnected hA (fill W) {pole}ᶜ
      (isOpen_fill W) isClosed_singleton.isOpen_compl
      (fun w _ => by
        by_cases hh : w = pole
        · exact Or.inl (hh ▸ h)
        · exact Or.inr hh)
      ⟨_, hpf, h⟩ ⟨y, hy, hyp⟩
    rw [hAo.frontier_eq] at hw
    cases w using OnePoint.rec with
    | infty => exact hwp rfl
    | coe z => exact hw.2 ((hfin z).2 hwF)
  ext x
  cases x using OnePoint.rec with
  | infty => exact hpole
  | coe z => exact hfin z

/-- The spherical boundary of the restored cell. -/
def rim (W : Window) : TopologicalSpace.Compacts ST3.Sphere :=
  ⟨frontier (fill W), isClosed_frontier.isCompact⟩

theorem connected_fill {W : Window} (hW : IsConnected (points W)) : IsConnected (fill W) :=
  (hW.image pt OnePoint.continuous_coe.continuousOn).subset_closure
    (fun _ h => Or.inl h) (fill_subset_closure W)

/-- For a connected window the Jordan condition is a condition on the
compact boundary alone. -/
theorem jordan_fill_iff {W : Window} (hW : IsConnected (points W)) :
    JordanDisk (fill W) ↔ P38.JordanTrace (rim W) := by
  constructor
  · intro h
    obtain ⟨η, he, hη⟩ := (P38.jordanBoundary_spec _ h).1
    refine ⟨η, hη, ?_⟩
    rw [← ST3.trace_loopOf η, he]
    exact (P38.jordanBoundary_spec _ h).2
  · rintro ⟨η, hη, he⟩
    have ha : (ST3.loopOf η).IsSimple := ⟨η, rfl, hη⟩
    have ht : (ST3.loopOf η).trace = frontier (fill W) := (ST3.trace_loopOf η).trans he
    have hc := connected_fill hW
    have ho := isOpen_fill W
    have hd : Disjoint (fill W) (frontier (fill W)) := by
      rw [ho.frontier_eq]; exact disjoint_sdiff_right
    obtain ⟨x, hx⟩ := hc.nonempty
    have hxt : x ∉ (ST3.loopOf η).trace := fun h => hd.le_bot ⟨hx, ht ▸ h⟩
    have key : ∀ {A B : Set Sph}, P209.TwoSides (ST3.loopOf η).trace A B → x ∈ A →
        JordanDisk (fill W) := by
      intro A B h hA
      have e : fill W = A := by
        apply Subset.antisymm
        · rw [← h.compA hA]
          refine hc.isPreconnected.subset_connectedComponentIn hx fun y hy hyt => ?_
          exact hd.le_bot ⟨hy, ht ▸ hyt⟩
        · refine h.connA.isPreconnected.subset_of_closure_inter_subset ho ⟨x, hA, hx⟩ ?_
          rintro y ⟨hy, hyA⟩
          by_contra hn
          exact h.disjA.le_bot ⟨hyA, ht ▸ (by rw [ho.frontier_eq]; exact ⟨hy, hn⟩)⟩
      rw [e]
      exact P205.jordan_side ha h
    obtain ⟨A, B, h⟩ := P209.exists_twoSides ha hxt
    rcases (h.union ▸ hxt : x ∈ A ∪ B) with h1 | h1
    · exact key h h1
    · exact key h.symm h1

/-- The countable list of conditions on states and activity which is
equivalent to a regular spherical realization. -/
structure Geo (F : Address → Window) (ht : Address → ℝ) (act : Address → Prop) : Prop where
  parent : ∀ i s, act (i :: s) → act s
  inside : ∀ i s, act (i :: s) → closure (fill (F (i :: s))) ⊆ fill (F s)
  apart : ∀ s i j, act (i :: s) → act (j :: s) → i ≠ j →
    Disjoint (closure (fill (F (i :: s)))) (closure (fill (F (j :: s))))
  jordan : ∀ s, s ≠ [] → act s → JordanDisk (fill (F s))
  steps : ∀ i s, act (i :: s) → ht (i :: s) = ht s - 2 * heightGap ∨
    ht (i :: s) = ht s + 2 * heightGap
  finite_large : ∀ ε > 0,
    {s | s ≠ [] ∧ act s ∧ ε ≤ Metric.diam (frontier (fill (F s)))}.Finite
  dense : ∀ s, act s → fill (F s) ⊆ closure (⋃ i, ⋃ (_ : act (i :: s)), fill (F (i :: s)))
  shrink : ∀ a : ℕ → Address, (∀ n, act (a n)) → (∀ n, ∃ i, a (n + 1) = i :: a n) →
    Tendsto (fun n => Metric.diam (fill (F (a n)))) atTop (𝓝 0)
  null : ∀ s, act s → volume (pt ⁻¹' (fill (F s) \
    ⋃ i, ⋃ (_ : act (i :: s)), fill (F (i :: s)))) = 0
  signs : ∀ s, act s → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
    Set.Infinite {i : ℕ | act (i :: s) ∧ ht (i :: s) = ht s + σ * (2 * heightGap)}

/-- **The realization is canonical.** -/
theorem realized_iff {T : Hierarchy} {A : Set Sph} (h0 : T.active [])
    (hA : A = fill (T.state []).1) :
    (∃ D : JordanHierarchy, D.tree.domain [] = A ∧ RealizesHierarchy T D ∧ TreeRegular D) ↔
      Geo (fun s => (T.state s).1) (fun s => (T.state s).2) T.active := by
  constructor
  · rintro ⟨D, hr, ⟨h1, h2, h3⟩, hn, hs⟩
    have hact : D.tree.active = T.active := funext fun s => propext (h1 s)
    have hd : ∀ s, T.active s → D.tree.domain s = fill (T.state s).1 := by
      intro s hs
      by_cases he : s = []
      · rw [he, hr, hA]
      · exact eq_fill_of_jordan (D.jordan s he ((h1 s).2 hs)) (h2 s ((h1 s).2 hs)).symm
    have hh : ∀ s, T.active s → D.height s = (T.state s).2 := fun s hs => h3 s ((h1 s).2 hs)
    have hU : ∀ s, (⋃ i, ⋃ (_ : D.tree.active (i :: s)), D.tree.domain (i :: s)) =
        ⋃ i, ⋃ (_ : T.active (i :: s)), fill (T.state (i :: s)).1 := by
      intro s
      refine iUnion_congr fun i => ?_
      rw [hact]
      exact iUnion_congr fun hi => hd _ hi
    have hp : ∀ i s, T.active (i :: s) → T.active s := by
      intro i s hi
      exact (h1 s).1 (D.tree.parent_active i s ((h1 _).2 hi))
    refine ⟨hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i s hi
      have := D.tree.child_closure i s ((h1 _).2 hi)
      rwa [hd _ hi, hd _ (hp i s hi)] at this
    · intro s i j hi hj hij
      have := D.tree.siblings s i j ((h1 _).2 hi) ((h1 _).2 hj) hij
      rwa [hd _ hi, hd _ hj] at this
    · intro s hne hs
      have := D.jordan s hne ((h1 s).2 hs)
      rwa [hd s hs] at this
    · intro i s hi
      have := D.steps i s ((h1 _).2 hi)
      rwa [hh _ hi, hh _ (hp i s hi)] at this
    · intro ε hε
      refine (D.finite_large ε hε).subset ?_
      rintro s ⟨hne, hs, hle⟩
      exact ⟨hne, (h1 s).2 hs, by rw [hd s hs]; exact hle⟩
    · intro s hs
      have := D.dense_children s ((h1 s).2 hs)
      rwa [hU, hd s hs] at this
    · intro a ha hstep
      refine (D.shrink a (fun n => (h1 _).2 (ha n)) hstep).congr fun n => ?_
      rw [hd _ (ha n)]
    · intro s hs
      have := hn s ((h1 s).2 hs)
      rwa [hU, hd s hs] at this
    · intro s ha σ hσ
      refine (hs s ((h1 s).2 ha) σ hσ).mono ?_
      rintro i ⟨hi, he⟩
      have hi' := (h1 _).1 hi
      refine ⟨hi', ?_⟩
      rwa [hh _ hi', hh _ ha] at he
  · intro G
    let D : JordanHierarchy := {
      tree := {
        domain := fun s => fill (T.state s).1
        active := T.active
        isOpen := fun s => isOpen_fill _
        parent_active := G.parent
        child_closure := G.inside
        siblings := G.apart }
      height := fun s => (T.state s).2
      root_active := h0
      jordan := G.jordan
      steps := G.steps
      finite_large := G.finite_large
      dense_children := G.dense
      shrink := G.shrink }
    exact ⟨D, hA.symm, ⟨fun _ => Iff.rfl, fun s _ => (preimage_fill _).symm, fun _ _ => rfl⟩,
      G.null, G.signs⟩

theorem side_eq_fill {W : S10.Wall} (hW : W.Valid) (s : Side) :
    W.side s = fill (sideWindow W s) := by
  obtain ⟨B, hB⟩ := P205.side_twoSides hW s
  exact eq_fill_of_jordan (P205.jordan_side hW.1 hB) (P209.points_sideWindow hW s).symm

#print axioms realized_iff
#print axioms side_eq_fill
end CriticalFK.P1122
