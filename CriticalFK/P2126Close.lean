import CriticalFK.P2126Aim
import Mathlib.MeasureTheory.Function.Floor

/-! P2126: the samples with one key are close to the limit data; the free seeds and labels converge at almost every seed. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal symmDiff BoundedContinuousFunction
namespace CriticalFK.P2126
open I01 P564 P1192

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} {c : FiniteChartCode}
  {bound : ℕ} {s : ChartScales}

/-- Finitely many positive bounds, each held surely, have a common one. -/
theorem common_bound {ι : Type*} {S : Set ι} (hS : S.Finite) {A : ι → ℝ → ℕ → Ω × MosaicMarks → Prop}
    (mono : ∀ i ε ε' j z, ε' ≤ ε → A i ε j z → A i ε' j z) (h : ∀ i ∈ S, ∃ ε : ℝ, 0 < ε ∧ Surely p c bound s (A i ε)) :
    ∃ ε : ℝ, 0 < ε ∧ Surely p c bound s fun j z => ∀ i ∈ S, A i ε j z := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨1,one_pos,surely_always fun j z i hi => absurd hi (notMem_empty i)⟩
  | insert _ _ ih =>
    obtain ⟨ε1,h1,h2⟩ := h _ (mem_insert _ _)
    obtain ⟨ε2,h3,h4⟩ := ih fun i hi => h i (mem_insert_of_mem _ hi)
    refine ⟨min ε1 ε2,lt_min h1 h3,(h2.and h4).mono fun j z hz i hi => ?_⟩
    rcases mem_insert_iff.1 hi with rfl | hi
    · exact mono _ _ _ _ _ (min_le_left _ _) hz.1
    · exact mono _ _ _ _ _ (min_le_right _ _) (hz.2 i hi)

/-- **Given one key, almost all samples are close to the limit data.** -/
theorem close_surely (h : IsBlockExtraction p F L) (hc : c.Separable) (B : BorelReads) {g : S12.Address → EntryFrame}
    (hg : ∀ a ∈ chartCallers c, PointLimit p c bound s (birthPoint a) (g a)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η → 2 * η < ε → Surely p c bound s fun j z =>
      Close c s g η ε (p.finite j z.1) (p.scale j) z.2 := by
  have hfin : (chartCallers c ×ˢ {k : ℕ | ∃ b, (b,k+1) ∈ c.key.marks}).Finite := by
    refine (chart_finite c).prod ((c.key.marks.finite_toSet.image fun e => e.2 - 1).subset ?_)
    rintro k ⟨b,hb⟩
    exact ⟨_,hb,rfl⟩
  obtain ⟨ε,h1,h2⟩ := common_bound (p := p) (c := c) (bound := bound) (s := s) hfin
    (A := fun i ε j z => ((g i.1).pool,i.2+1) ∈ c.key.marks → ε ≤ |poolLabel (p.finite j z.1) (g i.1).pool i.2 - (g i.1).lo| ∧
      ε ≤ |poolLabel (p.finite j z.1) (g i.1).pool i.2 - (g i.1).hi|)
    (fun i ε ε' j z hε h hm => ⟨hε.trans (h hm).1,hε.trans (h hm).2⟩) fun i hi => by
      by_cases hm : ((g i.1).pool,i.2+1) ∈ c.key.marks
      · obtain ⟨ε,h1,h2⟩ := (hg _ hi.1).2.1.2.2 _ hm
        exact ⟨ε,h1,h2.mono fun j z h _ => h⟩
      · exact ⟨1,one_pos,surely_always fun j z h => absurd h hm⟩
  refine ⟨ε,h1,fun η hη hε => ?_⟩
  have l1 := surely_all hfin (A := fun i j z => (i.1,i.2+1) ∈ c.key.marks → |poolLabel (p.finite j z.1) i.1 i.2 - place c s g i.1 i.2| < η)
    (p := p) (c := c) (bound := bound) (s := s) fun i hi => by
      by_cases hm : (i.1,i.2+1) ∈ c.key.marks
      · exact (surely_place h hc B hg hi.1 hm hη).mono fun j z h _ => h
      · exact surely_always fun j z h => absurd h hm
  have l2 := surely_all (chart_finite c) (A := fun a j z => 0 < rimLength (p.finite j z.1) a ∧ 1 / (rimLength (p.finite j z.1) a : ℝ) < η)
    (p := p) (c := c) (bound := bound) (s := s) fun a ha => surely_long h hg ha hη
  refine ((((h2.and l1).and l2).and (surely_real h hc B)).and (surely_near hg hη)).mono fun j z ⟨⟨⟨⟨a1,a2⟩,a3⟩,a4⟩,a5⟩ => ?_
  exact ⟨⟨hη,hε⟩,a4,a5,fun a ha => (hg a ha).2.1.2.1.1,a3,fun a ha k hk => a2 (a,k) ⟨ha,_,hk⟩ hk,fun a ha k hk => a1 (a,k) ⟨ha,_,hk⟩ hk⟩

/-! ### The laws -/

theorem seed_prob : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩

theorem seedSlot_measurable {n : ℕ+} {M : ST1.Decorated n} (d : FanCaller M) : Measurable (seedSlot d) := by
  let q : ℕ → Option ℕ := fun n => if 0 < d.originalRim.length then d.originalRim[n % d.originalRim.length]? else none
  have h : seedSlot d = q ∘ fun u : ℝ => ⌊u * (d.originalRim.length : ℝ)⌋₊ := by
    funext u
    unfold seedSlot cyclicSlot
    by_cases h : 0 < d.originalRim.length
    · simp only [q, Function.comp_apply, h, dite_true, Option.bind_some, ite_true]
    · simp only [q, Function.comp_apply, h, dite_false, Option.bind_none, ite_false]
  rw [h]
  exact (measurable_of_countable q).comp (Nat.measurable_floor.comp (measurable_id.mul_const (d.originalRim.length : ℝ)))

theorem freeSeeds_measurable (c : FiniteChartCode) (x : PalmSample) (a : S12.Address) (k : ℕ) : MeasurableSet (freeSeeds c x a k) := by
  unfold freeSeeds
  split
  · exact .univ
  · rename_i d _
    exact (seedSlot_measurable d) (MeasurableSet.of_discrete (s := {o : Option ℕ | ∀ t, o = some t → ¬ Barred c x d k t}))

theorem seedLabel_measurable (x : PalmSample) (a : S12.Address) : Measurable (seedLabel x a) := by
  unfold seedLabel
  split
  · exact measurable_const
  · rename_i d _
    exact (measurable_of_countable (rimPlace d)).comp (seedSlot_measurable d)

theorem holes_measurable (c : FiniteChartCode) (s : ChartScales) (g : S12.Address → EntryFrame) (a : S12.Address) (k : ℕ) :
    MeasurableSet (holes c s g a k) :=
  .biUnion (to_countable _) fun _ _ => measurableSet_Ioo

end CriticalFK.P2126
