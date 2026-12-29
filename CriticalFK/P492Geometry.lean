import CriticalFK.S48StatementsStep
import CriticalFK.P142Enumeration

/-! Geometry at finitely many generations, and readings of a numbered jump. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P492
open S48
variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω}

def Her (T : TreeSpace Ω) : ℕ → Ω → Prop
  | 0, ω => StepGeometry (T.step ω)
  | d + 1, ω => StepGeometry (T.step ω) ∧ ∀ j, Her T d (T.shift j ω)

theorem her_root {d : ℕ} {ω : Ω} (h : Her T d ω) : StepGeometry (T.step ω) := by
  cases d with
  | zero => exact h
  | succ d => exact h.1

theorem ae_her (h : IsDiskTree T) (d : ℕ) : ∀ᵐ ω ∂T.law, Her T d ω := by
  induction d with
  | zero => exact h.2.2.2.2.2.2.2
  | succ d ih =>
    have hi : ∀ᵐ ω ∂T.law, ∀ j, Her T d (T.shift j ω) := by
      refine ae_all_iff.2 fun j => ?_
      have hj : ∀ᵐ ω ∂T.law.map (T.shift j), Her T d ω := by
        rw [shift_law h j]; exact ih
      exact ae_of_ae_map (h.2.2.2.1 j).aemeasurable hj
    exact (h.2.2.2.2.2.2.2.and hi)

theorem continuousOn_ext (f : S07.ClosureMap) :
    ContinuousOn (ext f) (Metric.closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert f.continuous using 1
  funext z
  exact dite_eq_left z.property

theorem map_closed {ω : Ω} (h : StepGeometry (T.step ω)) {j : ℕ}
    (hj : (T.piece ω j).isSome) :
    MapsTo (T.map ω j) (Metric.closedBall 0 1) (Metric.closedBall 0 1) := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hj
  have hm := (h.2.2.2.2.2.2.2.2.2.1 j c hc).2.1
  have hcont := continuousOn_ext (T.shut ω j)
  have hh : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall 0 1 :=
    closure_ball _ one_ne_zero
  rw [← hh] at hcont ⊢
  exact hm.closure_of_continuousOn hcont

theorem cells_subset {d : ℕ} {ω : Ω} (h : Her T d ω) :
    ∀ K ∈ cells T d ω, K ⊆ Metric.closedBall 0 1 := by
  induction d generalizing ω with
  | zero => intro K hK; simp only [cells, Set.mem_singleton_iff] at hK; subst K; rfl
  | succ d ih =>
    rintro K ⟨j, hj, K', hK', rfl⟩ z ⟨u, hu, rfl⟩
    exact map_closed h.1 hj (ih (h.2 j) K' hK' hu)

theorem toBool_injective : Function.Injective S07.toBool := by
  intro a b h
  cases a <;> cases b <;> simp_all [S07.toBool]

theorem piece_data {ω : Ω} (h : StepGeometry (T.step ω)) {j : ℕ}
    {c : S05.PinchDisk S05.D} (hc : T.piece ω j = some c) :
    ∃ a, S07.jumpEnumeration (T.path ω) j = some (c.time, a) ∧
      S07.toBool a = c.side ∧ c.perimeter = |S07.sideJump (T.path ω) a c.time| := by
  have hc' := hc
  change (T.step ω).piece j = some c at hc'
  unfold StepData.piece at hc'
  cases he : S07.jumpEnumeration (T.path ω) j with
  | none => simp [he] at hc'
  | some q =>
    rw [he] at hc'
    change S05.cutAt (T.branch ω).exploration q.1 (S07.toBool q.2) = some c at hc'
    unfold S05.cutAt at hc'
    split_ifs at hc' with hex
    · obtain ⟨c', hchild, htime, hside⟩ := Nat.find_spec hex
      have eqc : c' = c := Option.some.inj (hchild.symm.trans hc')
      subst c'
      obtain ⟨a, ha, -, hp, -⟩ := h.2.2.2.2.2.2.1.1 _ _ hchild
      have hae : a = q.2 := toBool_injective (ha.trans hside)
      subst a
      refine ⟨q.2, ?_, hside.symm, hp⟩
      simpa [htime] using he

theorem piece_side_perimeter {ω : Ω} (h : StepGeometry (T.step ω)) {j : ℕ}
    {c : S05.PinchDisk S05.D} (hc : T.piece ω j = some c)
    {a : S07.Side} (ha : S07.toBool a = c.side) :
    c.perimeter = |S07.sideJump (T.path ω) a c.time| := by
  obtain ⟨b, -, hb, hp⟩ := piece_data h hc
  have : b = a := by cases b <;> cases a <;> simp_all [S07.toBool]
  simpa [this] using hp

#print axioms ae_her
#print axioms piece_data
end CriticalFK.P492
