import CriticalFK.P1655Loops
import CriticalFK.P1382Plan

/-! P1655: the comparison of all loops passes to every recoupling (`P1382.Gap7`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1655
open I01 P1382

/-- The list l contains, up to ε, all limit loops of diameter above ε with their lengths. -/
def Reads {k : ℕ} (l : Fin k → ST3.Loop × ℝ) (ε : ℝ) (S : S09.SphereSample) : Prop :=
  ∃ t : Fin k → ST3.Occurrence S.1.2, Function.Injective t ∧
    (∀ a, dist (l a).1 (ST3.occurrenceLoop (t a)) < ε ∧
      |(l a).2 - S09.intrinsicLength S.1.1 (ST3.occurrenceLoop (t a))| < ε) ∧
    ∀ j, j ∉ range t → (ST3.occurrenceLoop j).diameter ≤ ε

/-- A countable dense set of pairs (loop, length). -/
def pairs : ℕ → ST3.Loop × ℝ :=
  haveI := P12.loop_secondCountable
  haveI : Nonempty ST3.Loop := ⟨ST3.loopOf (ContinuousMap.const _ OnePoint.infty)⟩
  TopologicalSpace.denseSeq _

theorem pairs_near (p : ST3.Loop × ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ n, dist (pairs n).1 p.1 < ε ∧ |(pairs n).2 - p.2| < ε := by
  have := P12.loop_secondCountable
  have : Nonempty ST3.Loop := ⟨ST3.loopOf (ContinuousMap.const _ OnePoint.infty)⟩
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq (ST3.Loop × ℝ)).exists_dist_lt p hε
  rw [dist_comm, Prod.dist_eq, max_lt_iff] at hn
  exact ⟨n, hn.1, hn.2⟩

theorem tri {u v w ε : ℝ} (h1 : |u - w| < ε) (h2 : |v - w| < ε) : |u - v| < 2 * ε := by
  rw [abs_sub_lt_iff] at *
  exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

abbrev Code := (Σ k : ℕ, Fin k → ℕ) × ℕ

def tol (q : Code) : ℝ := 1 / ((q.2 : ℝ) + 1)
theorem tol_pos (q : Code) : 0 < tol q := by unfold tol; positivity
def listOf (q : Code) : Fin q.1.1 → ST3.Loop × ℝ := fun a => pairs (q.1.2 a)

variable {Ω : Type} [MeasurableSpace Ω]

/-- The comparison gives a list for every tolerance. -/
theorem lists_of_comparison (x : RawSurfaceData Ω) (ω : Ω) {S : S09.SphereSample}
    (h : S09.FullLoopComparison (fun j => (x.finiteMarked j ω).1) S (x.primary.placement ω)) (m : ℕ) :
    ∃ q : Code, q.2 = m ∧ Reads (listOf q) (tol q) S ∧
      ∀ᶠ j in atTop, Near (listOf q) (tol q) (partOf (rawStage x j ω)) := by
  obtain ⟨η, h1, h2⟩ := h
  have hε : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  set ε : ℝ := 1 / ((m : ℝ) + 1) with hεd
  have hF := ST3.finite_large_occurrences S.1.2 ε hε
  have : Finite {i : ST3.Occurrence S.1.2 | ε < (ST3.occurrenceLoop i).diameter} := hF.to_subtype
  obtain ⟨k, ⟨t⟩⟩ := Finite.exists_equiv_fin {i : ST3.Occurrence S.1.2 | ε < (ST3.occurrenceLoop i).diameter}
  choose p hp1 hp2 using fun a : Fin k => pairs_near (ST3.occurrenceLoop (t.symm a).val,
    S09.intrinsicLength S.1.1 (ST3.occurrenceLoop (t.symm a).val)) hε
  refine ⟨(⟨k, p⟩, m), rfl, ⟨fun a => (t.symm a).val, Subtype.val_injective.comp t.symm.injective,
    fun a => ⟨hp1 a, hp2 a⟩, fun j hj => ?_⟩, ?_⟩
  · by_contra hc
    exact hj ⟨t ⟨j, not_le.1 hc⟩, by simp⟩
  filter_upwards [h2 ε hε] with j ⟨A, B, e, b1, b2, b3⟩
  have hB : ∀ a, (t.symm a).val ∈ B := fun a => by
    by_contra hc
    exact absurd (t.symm a).2 (not_lt.2 (b3 _ hc))
  have hη : ∀ i, ST3.loopOf (loopAt _ (partOf (rawStage x j ω)).2.2 i) = ST3.loopOf (η j i) := fun i =>
    P266.loop_of_trace (loopAt_spec x ω j i).1 (h1 j i).1 ((loopAt_spec x ω j i).2.trans (h1 j i).2.symm)
  refine ⟨fun a => (e.symm ⟨_, hB a⟩).val, fun a b hab => ?_, fun a => ?_, fun c hc => ?_⟩
  · have := congrArg Subtype.val (e.symm.injective (Subtype.ext hab))
    exact t.symm.injective (Subtype.ext this)
  · obtain ⟨c1, c2, c3⟩ := b1 (e.symm ⟨_, hB a⟩)
    rw [Equiv.apply_symm_apply] at c1 c2 c3
    refine ⟨?_, ?_, ?_⟩
    · refine (congrArg (dist · _) (hη _)).trans_lt ((dist_triangle_right _ _ (ST3.occurrenceLoop (t.symm a).val)).trans_lt ?_)
      have := hp1 a
      change dist _ _ + dist (pairs (p a)).1 _ < 2 * ε
      have c1' : dist (ST3.loopOf (η j (e.symm ⟨_, hB a⟩).val)) (ST3.occurrenceLoop (t.symm a).val) < ε := c1
      linarith
    · exact tri c2 (hp2 a)
    · exact tri c3 (hp2 a)
  · refine (congrArg ST3.Loop.diameter (hη c)).trans_le ?_
    change _ ≤ 3 * ε
    by_cases hA : c ∈ A
    · have hd := (b1 ⟨c, hA⟩).1
      have h3 := abs_le.1 (ST3.diameter_lipschitz (ST3.loopOf (η j c)) (ST3.occurrenceLoop (e ⟨c, hA⟩).val))
      have h4 : (ST3.occurrenceLoop (e ⟨c, hA⟩).val).diameter ≤ ε := by
        by_contra hc'
        refine hc ⟨t ⟨_, not_le.1 hc'⟩, ?_⟩
        simp
      linarith [h3.2]
    · linarith [b2 c hA]

/-- Lists for all tolerances give the comparison. -/
theorem comparison_of_lists (y : RawSurfaceData Ω) (ω : Ω) {S : S09.SphereSample}
    (h : ∀ m : ℕ, ∃ q : Code, q.2 = m ∧ Reads (listOf q) (tol q) S ∧
      ∀ᶠ j in atTop, Near (listOf q) (tol q) (partOf (rawStage y j ω))) :
    S09.FullLoopComparison (fun j => (y.finiteMarked j ω).1) S (y.primary.placement ω) := by
  refine ⟨fun j c => loopAt _ (partOf (rawStage y j ω)).2.2 c, fun j c => loopAt_spec y ω j c, fun ε hε => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
  obtain ⟨q, rfl, ⟨t, ht, a1, a2⟩, hq⟩ := h m
  change tol q < ε / 3 at hm
  have hp := tol_pos q
  filter_upwards [hq] with j ⟨f, hf, b1, b2⟩
  refine ⟨range f, range t, (Equiv.ofInjective f hf).symm.trans (Equiv.ofInjective t ht), ?_,
    fun c hc => (b2 c hc).trans (by linarith), fun i hi => (a2 i hi).trans (by linarith)⟩
  rintro ⟨_, a, rfl⟩
  have e1 : (((Equiv.ofInjective f hf).symm.trans (Equiv.ofInjective t ht)) ⟨f a, a, rfl⟩).val = t a := by
    have : (Equiv.ofInjective f hf).symm ⟨f a, a, rfl⟩ = a := Equiv.ofInjective_symm_apply hf a
    rw [Equiv.trans_apply, this]
    rfl
  have key : ∀ o, o = t a →
      ST3.dLoop (ST3.loopOf (loopAt _ (partOf (rawStage y j ω)).2.2 (f a))) (ST3.occurrenceLoop o) < ε ∧
      |blue _ (f a) - S09.intrinsicLength S.1.1 (ST3.occurrenceLoop o)| < ε ∧
      |red _ (f a) - S09.intrinsicLength S.1.1 (ST3.occurrenceLoop o)| < ε := by
    rintro _ rfl
    obtain ⟨c1, c2, c3⟩ := b1 a
    obtain ⟨d1, d2⟩ := a1 a
    exact ⟨(dist_triangle _ _ _).trans_lt ((add_lt_add c1 d1).trans (by linarith)),
      (abs_sub_le _ _ _).trans_lt ((add_lt_add c2 d2).trans (by linarith)),
      (abs_sub_le _ _ _).trans_lt ((add_lt_add c3 d2).trans (by linarith))⟩
  exact key _ e1

theorem spatial_of_surface {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    ∀ᵐ ω ∂x.primary.law, x.SpatialComparison ω := by
  cases κ with
  | free => exact hx.1.2.2.2.2.2
  | unit n => exact hx.2.2.2.2.2.2.2.1

/-- **Comparison of all loops** passes to every recoupling. -/
theorem Gap7_of : CriticalFK.P1382.Gap7 := by
  intro κ Ω _ x hx _
  obtain ⟨c, hc⟩ := exists_surjective_nat Code
  let S : ℕ → ℕ → Set StagePart := fun n _ => {s | Near (listOf (c n)) (tol (c n)) s}
  refine ⟨tailEvents x S, tailEvents_valid (stage_measurable hx) fun n _ => near_measurable _ _,
    fun Ω' _ y r hf => ?_⟩
  obtain ⟨π, h1, h2, h3, h4⟩ := tail_transfer hf
  filter_upwards [h4, ae_limit h1 h2 (spatial_of_surface hx)] with ω h5 h6
  refine comparison_of_lists y ω fun m => ?_
  obtain ⟨q, hq, hr, hn⟩ := lists_of_comparison x (π ω) h6.2.2.2.1 m
  obtain ⟨n, rfl⟩ := hc q
  exact ⟨c n, hq, (h3 ω).2.1 ▸ hr, h5 n hn⟩

end CriticalFK.P1655

#print axioms CriticalFK.P1655.Gap7_of
