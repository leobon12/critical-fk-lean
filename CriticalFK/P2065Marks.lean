import CriticalFK.P2065Finite
import CriticalFK.P1600Read

/-! P2065: the set of the samples whose root caller runs an exploration of `B` with a chart closer than `κ` is a Borel set. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P2065
open I01 S03 P579 P2011

theorem sample_embedding {n : ℕ+} (c : ST1.F n) : MeasurableEmbedding (fun m => (⟨c, m⟩ : ST1.Sample n)) := by
  refine ⟨fun a b h => eq_of_heq (Sigma.mk.inj h).2, P266.measurable_sigmaMk c, fun {t} ht => ?_⟩
  refine MeasurableSpace.measurableSet_iInf.2 fun i => ?_
  let mk : ∀ c : ST1.F n, ST1.MarkTriple (ST1.representative c).1.val → ST1.Sample n := fun c m => ⟨c, m⟩
  change MeasurableSet (mk i ⁻¹' (mk c '' t))
  by_cases h : i = c
  · subst h
    have hi : Function.Injective (mk i) := fun a b h => eq_of_heq (Sigma.mk.inj h).2
    rw [preimage_image_eq _ hi]; exact ht
  · have : mk i ⁻¹' (mk c '' t) = ∅ := by
      ext p
      simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists, not_and]
      rintro q - e
      exact h (congrArg Sigma.fst e).symm
    rw [this]; exact MeasurableSet.empty

/-- A set of samples is a Borel set when it is one for each map and each start. -/
theorem palm_set {p : PalmSample → Prop}
    (h : ∀ k (M : ST1.F (ST4.size k)) t, MeasurableSet {z : ST1.MarkTriple (ST1.representative M).1.val × Seeds | p (palm k M z.1 z.2 t)}) :
    MeasurableSet {x | p x} := by
  have e : {x | p x} = ⋃ k, ⋃ (M : ST1.F (ST4.size k)), ⋃ t : ST1.Flag (ST4.size k), Sigma.mk k ''
      ((Prod.map (fun m => (⟨M, m⟩ : ST1.Sample (ST4.size k))) id '' {z : ST1.MarkTriple (ST1.representative M).1.val × Seeds | p (palm k M z.1 z.2 t)}) ×ˢ {t}) := by
    ext x
    simp only [mem_iUnion]
    constructor
    · obtain ⟨k, ⟨⟨M, m⟩, u⟩, t⟩ := x
      exact fun hx => ⟨k, M, t, ((⟨M, m⟩, u), t), ⟨⟨(m, u), hx, rfl⟩, mem_singleton t⟩, rfl⟩
    · rintro ⟨k, M, t, ⟨y, s⟩, ⟨⟨⟨m, u⟩, hz, hy⟩, hs⟩, rfl⟩
      dsimp only at hy hs
      cases hs; subst hy
      exact hz
  rw [e]
  refine .iUnion fun k => .iUnion fun M => .iUnion fun t => (P1600.sigmaMk_embedding k).measurableSet_image.2 (.prod ?_ (measurableSet_singleton t))
  exact ((sample_embedding M).prodMap MeasurableEmbedding.id).measurableSet_image.2 (h k M t)

variable (κ : ℝ) (B : Set (PalmSample × TargetedSample))

/-- Marks whose chart is close to the chart of an element of `B`. -/
def Close (k : ℕ) (M : ST1.F (ST4.size k)) (t : ST1.Flag (ST4.size k)) (y : TargetedSample) : Set (ST1.MarkTriple (ST1.representative M).1.val) :=
  {m | ∃ m' u', (palm k M m' u' t, y) ∈ B ∧ ∀ p, dist (ST4.uniformization (ST1.representative M).1 m p) (ST4.uniformization (ST1.representative M).1 m' p) < κ}

theorem close_measurable {κ : ℝ} (hκ : 0 < κ) (k : ℕ) (M : ST1.F (ST4.size k)) (t : ST1.Flag (ST4.size k)) (y : TargetedSample) : MeasurableSet (Close κ B k M t y) := by
  have h : IsOpen (Close κ B k M t y) := by
    have e : Close κ B k M t y = ⋃ (m') (_ : ∃ u', (palm k M m' u' t, y) ∈ B),
        (fun m => ST4.uniformization (ST1.representative M).1 m) ⁻¹' Metric.ball (ST4.uniformization (ST1.representative M).1 m') κ := by
      ext m
      simp only [Close, mem_ofPred_eq, mem_iUnion, mem_preimage, Metric.mem_ball, ContinuousMap.dist_lt_iff hκ, exists_prop]
      exact ⟨fun ⟨m', u', h1, h2⟩ => ⟨m', ⟨u', h1⟩, h2⟩, fun ⟨m', ⟨u', h1⟩, h2⟩ => ⟨m', u', h1, h2⟩⟩
    rw [e]
    exact isOpen_iUnion fun m' => isOpen_iUnion fun _ => Metric.isOpen_ball.preimage (P266.family_continuous _)
  exact h.measurableSet

/-- The measurable hull of `B`. -/
def Hull : Set (PalmSample × TargetedSample) := {w | w.1.2.1.1.2 ∈ Close κ B w.1.1 w.1.2.1.1.1 w.1.2.2 w.2}

theorem hull_sub {κ : ℝ} (hκ : 0 < κ) : B ⊆ Hull κ B := by
  rintro ⟨⟨k, ⟨⟨M, m⟩, u⟩, t⟩, y⟩ h
  exact ⟨m, u, h, fun p => by rw [dist_self]; exact hκ⟩

theorem hull_measurable {κ : ℝ} (hκ : 0 < κ) : MeasurableSet (Hull κ B) := by
  have e : Hull κ B = ⋃ y : TargetedSample, {x : PalmSample | x.2.1.1.2 ∈ Close κ B x.1 x.2.1.1.1 x.2.2 y} ×ˢ {y} := by
    ext ⟨x, y⟩; simp [Hull]
  rw [e]
  refine .iUnion fun y => .prod (palm_set fun k M t => ?_) (measurableSet_singleton y)
  exact measurable_fst (close_measurable B hκ k M t y)

/-- The samples of the mixed pair which see an element of `B`. -/
def Sees (red : Bool) : Set PalmSample :=
  {x | ∃ t' y, x.2.1.1.2 ∈ Close κ B x.1 x.2.1.1.1 t' y ∧ Run red x.2.1.1.1 x.2.1.1.2 x.2.1.2 x.2.2 t' y}

theorem sees_measurable {κ : ℝ} (hκ : 0 < κ) (red : Bool) : MeasurableSet (Sees κ B red) := by
  refine palm_set fun k M t => ?_
  have e : {z : ST1.MarkTriple (ST1.representative M).1.val × Seeds | ∃ t' y, z.1 ∈ Close κ B k M t' y ∧ Run red M z.1 z.2 t t' y} =
      ⋃ t', ⋃ y, Close κ B k M t' y ×ˢ {u | Run red M (ST1.cornerMarks _) u t t' y} := by
    ext ⟨m, u⟩
    simp only [mem_iUnion, mem_prod, mem_ofPred_eq]
    exact exists_congr fun t' => exists_congr fun y => and_congr Iff.rfl (run_marks red _ _ u t t' y)
  change MeasurableSet {z : ST1.MarkTriple (ST1.representative M).1.val × Seeds | ∃ t' y, z.1 ∈ Close κ B k M t' y ∧ Run red M z.1 z.2 t t' y}
  rw [e]
  exact .iUnion fun t' => .iUnion fun y => (close_measurable B hκ k M t' y).prod (run_measurable red _ t t' y)

theorem sees_sub (red : Bool) : Sees κ B red ⊆ {x | ∃ w ∈ B, Seen κ red x w} := by
  rintro ⟨k, ⟨⟨M, m⟩, u⟩, t⟩ ⟨t', y, ⟨m', u', h1, h2⟩, h3⟩
  exact ⟨_, h1, k, M, m, m', u, u', t, t', y, rfl, rfl, seen_of h2 h3⟩

end CriticalFK.P2065
