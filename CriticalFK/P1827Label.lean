import CriticalFK.P1827Read
import CriticalFK.P1827Main
import CriticalFK.P704Bare
import CriticalFK.P191SideCoupling

/-! P1827: the two fields of a painted sample give the label. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1827
open I01 S10 P705

section Even
variable {s : S09.SphereMarked} (hG : GoodMarked s)
include hG

theorem mass_true (i : ST3.Occurrence s.1.1.2) : sideMass s.1 i true = 1 - sideMass s.1 i false := by
  have := congrArg ENNReal.toReal (sides_sum (hG.1.2 i).1 (hG.1.2 i).2.1 (hG.2.2 i).1 true)
  rwa [ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at this

theorem even_eq (i : ST3.Occurrence s.1.1.2) : even (sideMass s.1 i false) = min (sideMass s.1 i false) (sideMass s.1 i true) := by
  rw [mass_true hG]; rfl

theorem even_pos (i : ST3.Occurrence s.1.1.2) : 0 < even (sideMass s.1 i false) := by
  rw [even_eq hG]
  exact lt_min (ENNReal.toReal_pos ((hG.2.2 i).2.1 _).ne' (measure_ne_top _ _)) (ENNReal.toReal_pos ((hG.2.2 i).2.1 _).ne' (measure_ne_top _ _))

/-- **One loop is more even than all others.** -/
theorem exists_mostEven (hy : s.1.1.2.IsSimpleDisjoint) (hat : ∀ p, (s.1.1.1.2 : Measure ST3.Sphere) {p} = 0)
    (hA : AreasDistinct s.1) : ∃ i, MostEven s.1 i := by
  obtain ⟨i0, -⟩ := hG.2.1
  have hν : IsProbabilityMeasure (s.1.1.1.2 : Measure ST3.Sphere) := s.1.1.1.2.2
  obtain ⟨r, hr, hb, -⟩ := P180.UniformSmallBalls_of ST3.Sphere _ _ (S09.finiteWeakly_constant (s.1.1.1.2 : Measure ST3.Sphere)) hat _
    (even_pos hG i0)
  obtain ⟨ε, hε, hc⟩ := small_component hr
  let F : Set (ST3.Occurrence s.1.1.2) := {i | even (sideMass s.1 i0 false) ≤ even (sideMass s.1 i false)}
  have hF : F.Finite := by
    refine (ST3.finite_large_occurrences s.1.1.2 ε hε).subset fun i hi => ?_
    by_contra hn
    refine absurd (show even (sideMass s.1 i0 false) ≤ even (sideMass s.1 i false) from hi) (not_le.2 ?_)
    have T := P495.sideDomains_twoSides (hG.1.2 i).1 (hG.1.2 i).2.1
    obtain ⟨p, hp⟩ := T.connA.nonempty
    have h1 := hc (ST3.occurrenceLoop i) (not_lt.1 hn) p
    rw [T.compA hp] at h1
    exact even_small hb T.openA.measurableSet h1
  obtain ⟨i, hi, hmax⟩ := hF.exists_maximalFor (fun i => even (sideMass s.1 i false)) F ⟨i0, show even (sideMass s.1 i0 false) ≤ even (sideMass s.1 i0 false) from le_rfl⟩
  have hmax' : ∀ j, even (sideMass s.1 j false) ≤ even (sideMass s.1 i false) := fun j => by
    by_cases hj : j ∈ F
    · by_contra hc
      exact hc (hmax hj (not_le.1 hc).le)
    · exact (not_le.1 hj).le.trans hi
  refine ⟨i, even_pos hG i, fun j hj => lt_of_le_of_ne (hmax' j) fun e => hj ?_⟩
  by_contra hji
  refine occ_ne hy hji ?_
  have h1 : sideMass s.1 j false = sideMass s.1 i false ∨ sideMass s.1 j false = sideMass s.1 i true := by
    rw [mass_true hG]
    unfold even at e
    rcases min_choice (sideMass s.1 j false) (1 - sideMass s.1 j false) with h | h <;>
      rcases min_choice (sideMass s.1 i false) (1 - sideMass s.1 i false) with h' | h' <;> rw [h, h'] at e
    · exact .inl e
    · exact .inr e
    · right; linarith
    · left; linarith
  have back {a b : Set ST3.Sphere} (h : ((s.1.1.1.2 : Measure ST3.Sphere) a).toReal = ((s.1.1.1.2 : Measure ST3.Sphere) b).toReal) :
      (s.1.1.1.2 : Measure ST3.Sphere) a = (s.1.1.1.2 : Measure ST3.Sphere) b :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h
  rcases h1 with h | h
  · exact hA j i false (back h)
  · exact hA j i true (back h)

end Even

/-- The area in the chart g. -/
theorem gauge_area (g : ReadChart) (s : S09.SphereSample) :
    ((gaugeTarget g s).1.2 : Measure ST3.Sphere) = (s.1.1.2 : Measure ST3.Sphere).map (gaugeMap g s) := by
  by_cases hg : g = .marks
  · subst hg
    simp only [gaugeTarget, gaugeMap, ite_true]
    exact P49.resampledState_area _ _
  · have h1 : gaugeTarget g s = s.1 := by simp only [gaugeTarget, ite_eq_right hg]
    have h2 : gaugeMap g s = Homeomorph.refl _ := by simp only [gaugeMap, ite_eq_right hg]
    rw [h1, h2]
    exact Measure.map_id.symm

/-- The reader gives the blue area of the most even loop. -/
theorem blue_value {g : ReadChart} {s : S09.SphereMarked} {w : WallSample} (hP : Painted g s w) (hG : GoodMarked s)
    {W : ST3.Occurrence s.1.1.2 → S10.Wall} {σ : ST3.Occurrence s.1.1.2 → Bool → Side} {col : ST3.Occurrence s.1.1.2 → Bool}
    (h : ∀ i, Occurs (walls false w.1) (W i) ∧ (W i).loop = (ST3.occurrenceLoop i).map (gaugeMap g s.1) ∧
      ∀ c, (W i).side (σ i c) = gaugeMap g s.1 '' S08.sideDomain (ST3.occurrenceLoop i) c ∧
        (Zero4 ((W i).datum (σ i c)) ↔ col i = c)) {i : ST3.Occurrence s.1.1.2} (hi : MostEven s.1 i) :
    (blueReader ((gaugeTarget g s.1).1.2 : Measure ST3.Sphere) (walls false w.1)).toReal = sideMass s.1 i (col i) := by
  set ν := ((gaugeTarget g s.1).1.2 : Measure ST3.Sphere) with hν
  have hS := hP.good.nice.valid false
  have mass (j c) : ν ((W j).side (σ j c)) = (s.1.1.1.2 : Measure ST3.Sphere) (S08.sideDomain (ST3.occurrenceLoop j) c) := by
    rw [((h j).2.2 c).1, hν, gauge_area, (gaugeMap g s.1).measurableEmbedding.map_apply,
      (gaugeMap g s.1).injective.preimage_image]
  have hne (j) : σ j false ≠ σ j true := fun e => by
    have h1 := ((h j).2.2 false).2
    rw [e, ((h j).2.2 true).2] at h1
    revert h1; cases col j <;> simp
  have hev (j) : (wallEven ν (W j)).toReal = even (sideMass s.1 j false) := by
    have h1 : wallEven ν (W j) = min (ν ((W j).side (σ j false))) (ν ((W j).side (σ j true))) := by
      have := hne j
      unfold wallEven
      cases h2 : σ j false <;> cases h3 : σ j true
      · exact (this (h2.trans h3.symm)).elim
      · rfl
      · exact min_comm _ _
      · exact (this (h2.trans h3.symm)).elim
    rw [h1, mass, mass, ENNReal.toReal_min (measure_ne_top _ _) (measure_ne_top _ _), even_eq hG]
    rfl
  have hfin (V : S10.Wall) : wallEven ν V ≠ ⊤ := ((min_le_left _ _).trans_lt (measure_lt_top _ _)).ne
  rw [blueReader_eq hS (h i).1 fun V hV hVi => ?_]
  · have h1 := ((h i).2.2 (col i)).2.2 rfl
    have h2 : wallBlueArea ν (W i) = ν ((W i).side (σ i (col i))) := by
      unfold wallBlueArea
      cases h3 : σ i (col i) with
      | left => rw [h3] at h1; rw [ite_eq_left h1]
      | right =>
        rw [h3] at h1
        exact ite_eq_right ((zero4_opp (hS.1 _ (h i).1).2.1 .right).1 h1)
    rw [h2, mass]; rfl
  · obtain ⟨j, hj⟩ := loop_of_wall hP hV
    obtain rfl : V = W j := P357.occ_eq hS hV (h j).1 (hj.trans (h j).2.1.symm)
    have hji : j ≠ i := fun e => hVi (by rw [e])
    refine (ENNReal.toReal_lt_toReal (hfin _) (hfin _)).1 ?_
    rw [hev, hev]; exact hi.2 j hji

/-- The loops are read from the auxiliary field. -/
theorem loops_value {g : ReadChart} {s : S09.SphereMarked} {w : WallSample} (hP : Painted g s w) :
    unmarked (walls false w.1) = (gaugeTarget g s.1).2 := by
  rw [hP.loops]
  have hS := hP.good.nice.valid false
  refine P203.unmarked_eq_of_enumerates fun L => (hP.good.enum L).trans ?_
  have one {S : WallSystem} (h : ValidSystem false S) : {n | ∃ W, S n = some W ∧ W.loop = L.val}.encard =
      if ∃ W, Occurs S W ∧ W.loop = L.val then 1 else 0 := by
    split_ifs with hc
    · obtain ⟨W, ⟨n, hn⟩, hW⟩ := hc
      rw [encard_eq_one]
      refine ⟨n, Subset.antisymm ?_ (singleton_subset_iff.2 ⟨W, hn, hW⟩)⟩
      rintro m ⟨V, hm, hV⟩
      exact h.2.1 m n V W hm hn (hV.trans hW.symm)
    · rw [encard_eq_zero, eq_empty_iff_forall_notMem]
      rintro n ⟨W, hn, hW⟩
      exact hc ⟨W, ⟨n, hn⟩, hW⟩
  rw [one hP.good.valid, one hS]
  congr 1
  refine propext ⟨fun ⟨W, hW, e⟩ => ?_, fun ⟨W, hW, e⟩ => ?_⟩
  · obtain ⟨V, hV, h⟩ := hP.good.same.1 W hW; exact ⟨V, hV, h.1.symm.trans e⟩
  · obtain ⟨V, hV, h⟩ := hP.good.same.2 W hW; exact ⟨V, hV, h.1.trans e⟩

end CriticalFK.P1827
#print axioms CriticalFK.P1827.exists_mostEven
#print axioms CriticalFK.P1827.blue_value
#print axioms CriticalFK.P1827.loops_value
