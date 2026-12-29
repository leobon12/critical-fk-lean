import CriticalFK.P492ChildFrames
import CriticalFK.S48StatementsStep

/-! The deterministic and probabilistic data used in the induction survive
restriction to a subsequence. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P492
open S48

theorem markedPreterminal_sub {P : ℕ → ℝ} {b : ℕ → S08.SideLengths}
    {w : ℕ → S08.PeelingSequence} {v : S07.CornerPath}
    (h : S08.MarkedPreterminal P b w v) {r : ℕ → ℕ}
    (hr : Tendsto r atTop atTop) :
    S08.MarkedPreterminal (P ∘ r) (b ∘ r) (w ∘ r) v := by
  refine ⟨fun t ht ε hε => hr.eventually (h.1 t ht ε hε), ?_⟩
  intro t a ha
  obtain ⟨i, s, c, h0, h1, h2, h3, h4, h5⟩ := h.2 t a ha
  exact ⟨i ∘ r, s ∘ r, c ∘ r, hr.eventually h0,
    h1.comp hr, h2.comp hr, h3.comp hr, h4.comp hr,
    fun ε hε => hr.eventually (h5 ε hε)⟩

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω}

theorem level_sub {L : LevelData} (h : Level T ω L) {r : ℕ → ℕ}
    (hr : Tendsto r atTop atTop) : Level T ω (L.sub r) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h0.comp hr, fun n => h1 (r n), markedPreterminal_sub h2 hr,
    h3, h4, fun j c hc ε hε => hr.eventually (h5 j c hc ε hε),
    fun ε hε => hr.eventually (h6 ε hε)⟩

theorem lateSmall_sub {L : LevelData} (h : LateSmall T ω L) {r : ℕ → ℕ}
    (hr : Tendsto r atTop atTop) : LateSmall T ω (L.sub r) :=
  fun ε hε => hr.eventually (h ε hε)

theorem consistent_sub {L : LevelData} (h : Consistent T ω L) {r : ℕ → ℕ}
    (hr : StrictMono r) : Consistent T ω (L.sub r) :=
  fun s hs => h (r ∘ s) (hr.comp hs)

theorem treeNear_area {ε : ℝ} {d : ℕ} {x : FDisk}
    {cell : S03.DiskDart x.1.2 → Set ST3.Sphere} {view : ℂ → ℂ}
    (h : TreeNear T ε d x cell ω view) :
    |finiteArea x - (T.disk ω).totalArea| < ε := by
  cases d with
  | zero => exact h.1
  | succ d => exact h.1.1

theorem near_area {ε : ℝ} {d : ℕ} {x : FDisk} (h : Near T d ε x ω) :
    |finiteArea x - (T.disk ω).totalArea| < ε :=
  treeNear_area h.choose_spec.2

theorem near_area_tendsto {d : ℕ} {x : ℕ → FDisk}
    (h : ∀ ε > 0, ∀ᶠ n in atTop, Near T d ε (x n) ω) :
    Tendsto (fun n => finiteArea (x n)) atTop (𝓝 (T.disk ω).totalArea) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  exact (h ε hε).mono fun n hn => by simpa [Real.dist_eq] using near_area hn

/-- Reindexing is measurable even though the good frames need not be chosen
measurably. -/
def reindex (r : ℕ → ℕ) (z : (ℕ → FDisk) × Ω) : (ℕ → FDisk) × Ω :=
  (z.1 ∘ r, z.2)

theorem measurable_reindex (r : ℕ → ℕ) : Measurable (reindex (Ω := Ω) r) :=
  (Measurable.of_eval fun n => (measurable_pi_apply (r n)).comp measurable_fst).prodMk
    measurable_snd

theorem sequenceCoupling_sub {k : ℕ → ℕ} {Q : Measure ((ℕ → FDisk) × Ω)}
    (h : SequenceCoupling T k Q) (r : ℕ → ℕ) :
    SequenceCoupling T (k ∘ r) (Q.map (reindex r)) := by
  have := h.1
  refine ⟨(Measure.isProbabilityMeasure_map_iff (measurable_reindex r).aemeasurable).2 h.1, ?_, ?_⟩
  · intro n
    rw [Measure.map_map (show Measurable (fun z : (ℕ → FDisk) × Ω => z.1 n) by fun_prop)
      (measurable_reindex r)]
    exact h.2.1 (r n)
  · rw [Measure.map_map measurable_snd (measurable_reindex r)]
    exact h.2.2

#print axioms level_sub
#print axioms sequenceCoupling_sub
end CriticalFK.P492
