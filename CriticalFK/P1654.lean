import CriticalFK.P1653Fast
import CriticalFK.P1654Read

/-! P1654: the limits of cells, stars, areas and perimeters of the mosaics pass to the recoupling (`P1382.Gap6`). All
bounded readers of all requests are one reader whose mark is (index, mark); so one list of events is enough. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1654
open I01 P1382

inductive Kind where
  | area
  | rim
  | cell (q : ℕ)
  | star (q : ℕ)
  deriving Countable

/-- Request, and either admissibility or a piece with a kind of reading. -/
abbrev Index := ℕ × Option (ℕ × Kind)
instance : MeasurableSpace Index := ⊤
instance : DiscreteMeasurableSpace Index := ⟨fun _ => trivial⟩

/-- A bounded coordinate on [0,∞]. -/
def squash (a : ℝ≥0∞) : ℝ := ENNReal.orderIsoUnitIntervalBirational a

theorem squash_continuous : Continuous squash :=
  continuous_subtype_val.comp ENNReal.orderIsoUnitIntervalBirational.toHomeomorph.continuous

theorem squash_abs (a : ℝ≥0∞) : |squash a| ≤ 1 := by
  obtain ⟨h1, h2⟩ := (ENNReal.orderIsoUnitIntervalBirational a).2
  exact abs_le.2 ⟨by change -1 ≤ ((ENNReal.orderIsoUnitIntervalBirational a : Icc (0:ℝ) 1) : ℝ); linarith, h2⟩

theorem tendsto_of_squash {u : ℕ → ℝ≥0∞} {a : ℝ≥0∞} (h : Tendsto (fun j => squash (u j)) atTop (𝓝 (squash a))) :
    Tendsto u atTop (𝓝 a) :=
  (IsEmbedding.subtypeVal.comp ENNReal.orderIsoUnitIntervalBirational.toHomeomorph.isEmbedding).tendsto_nhds_iff.2 h

theorem tendsto_of_arctan {u : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun j => Real.arctan (u j) / 2) atTop (𝓝 (Real.arctan a / 2))) : Tendsto u atTop (𝓝 a) := by
  have h1 : Tendsto (fun j => Real.arctan (u j)) atTop (𝓝 (Real.arctan a)) := by
    simpa using h.mul_const 2
  have h2 := (Real.continuousAt_tan.2 (Real.cos_arctan_pos a).ne').tendsto.comp h1
  simpa only [Function.comp_def, Real.tan_arctan] using h2

/-- The reading of one piece. -/
def raw (P : ℝ) (h i : ℕ) (k : Kind) (s : StagePart) (m : MosaicMarks) : ℝ :=
  match k with
  | .area => squash (areaAt P h i s.1 m)
  | .rim => Real.arctan (rimAt P h i s.1 m) / 2
  | .cell q => setDist (pt q) (placed MosaicPiece.cell P h i s m)
  | .star q => setDist (pt q) (placed MosaicPiece.star P h i s m)

def val (a : Index) (P : ℝ) (s : StagePart) (m : MosaicMarks) : ℝ :=
  match a.2 with
  | none => if finiteMosaicAdmissible s.1 P a.1 m then 1 else 0
  | some (i,k) => if finiteMosaicAdmissible s.1 P a.1 m ∧ i < (mosaicRequests a.1).length
      then raw P a.1 i k s m else 0

theorem raw_measurable (P : ℝ) (h i : ℕ) (k : Kind) :
    Measurable fun z : StagePart × MosaicMarks => raw P h i k z.1 z.2 := by
  have h1 : Measurable fun z : StagePart × MosaicMarks => (z.1.1,z.2) := measurable_fst.fst.prodMk measurable_snd
  cases k with
  | area => exact squash_continuous.measurable.comp ((areaAt_measurable P h i).comp h1)
  | rim => exact (Real.measurable_arctan.comp ((rimAt_measurable P h i).comp h1)).div_const 2
  | cell q => exact placed_measurable _ cell_conv' P h i (pt q)
  | star q => exact placed_measurable _ star_conv P h i (pt q)

theorem raw_abs (P : ℝ) (h i : ℕ) (k : Kind) (s : StagePart) (m : MosaicMarks) : |raw P h i k s m| ≤ 1 := by
  cases k with
  | area => exact squash_abs _
  | rim =>
    have h1 := Real.neg_pi_div_two_lt_arctan (rimAt P h i s.1 m)
    have h2 := Real.arctan_lt_pi_div_two (rimAt P h i s.1 m)
    have h3 := Real.pi_le_four
    exact abs_le.2 ⟨by change -1 ≤ Real.arctan _ / 2; linarith, by change Real.arctan _ / 2 ≤ 1; linarith⟩
  | cell q => exact setDist_abs _ _
  | star q => exact setDist_abs _ _

theorem val_measurable (a : Index) (P : ℝ) :
    Measurable fun z : StagePart × MosaicMarks => val a P z.1 z.2 := by
  have h1 : Measurable fun z : StagePart × MosaicMarks => finiteMosaicAdmissible z.1.1 P a.1 z.2 :=
    (P1115.admissible_measurable P a.1).comp (measurable_fst.fst.prodMk measurable_snd)
  obtain ⟨h,_ | ⟨i,k⟩⟩ := a
  · exact Measurable.ite (measurableSet_setOfPred.2 h1) measurable_const measurable_const
  · exact Measurable.ite (measurableSet_setOfPred.2 (h1.and measurable_const)) (raw_measurable P h i k)
      measurable_const

theorem val_abs (a : Index) (P : ℝ) (s : StagePart) (m : MosaicMarks) : |val a P s m| ≤ 1 := by
  obtain ⟨h,_ | ⟨i,k⟩⟩ := a
  · change |ite _ _ _| ≤ _
    split_ifs <;> simp
  · change |ite _ _ _| ≤ _
    split_ifs
    · exact raw_abs P h i k s m
    · simp

/-! One sample and one mark. -/

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The conclusion of `HasMosaicLimits` for one sample and one mark. -/
def LimitsAt (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) : Prop :=
  eventuallyAdmissible p ω h m → ∀ i < (mosaicRequests h).length,
    SpatialSetLimit (fun j => retainedCell p j ω h m i) (spatialUpperLimit (fun j => retainedCell p j ω h m i)) ∧
    SpatialSetLimit (fun j => retainedStar p j ω h m i) (spatialUpperLimit (fun j => retainedCell p j ω h m i)) ∧
    Tendsto (fun j => retainedArea p j ω h m i) atTop (𝓝 (liminf (fun j => retainedArea p j ω h m i) atTop)) ∧
    Tendsto (fun j => retainedPerimeter p j ω h m i) atTop
      (𝓝 (liminf (fun j => retainedPerimeter p j ω h m i) atTop))

/-- The reading of stage j of x at a mark. -/
def read (x : RawSurfaceData Ω) (ω : Ω) (m : MosaicMarks) (a : Index) (j : ℕ) : ℝ :=
  val a (x.primary.scale j) (partOf (rawStage x j ω)) m

section Point
variable {x : RawSurfaceData Ω} {ω : Ω} {m : MosaicMarks} {h i : ℕ}

theorem read_eventually (hi : i < (mosaicRequests h).length) (ha : eventuallyAdmissible x.primary ω h m) (k : Kind) :
    read x ω m (h,some (i,k)) =ᶠ[atTop] fun j => raw (x.primary.scale j) h i k (partOf (rawStage x j ω)) m :=
  ha.mono fun _ hj => ite_eq_left ⟨hj, hi⟩

/-- All readings converge at a good sample. -/
theorem read_converges (hs : (∃ᶠ j in atTop, finiteMosaicAdmissible (x.primary.finite j ω) (x.primary.scale j) h m) →
      eventuallyAdmissible x.primary ω h m) (hl : LimitsAt x.primary ω h m) (o : Option (ℕ × Kind)) :
    ∃ l, Tendsto (read x ω m (h,o)) atTop (𝓝 l) := by
  by_cases ha : eventuallyAdmissible x.primary ω h m
  · rcases o with _ | ⟨i,k⟩
    · exact ⟨1, tendsto_const_nhds.congr' (ha.mono fun j hj => (ite_eq_left hj).symm)⟩
    · by_cases hi : i < (mosaicRequests h).length
      · obtain ⟨h1, h2, h3, h4⟩ := hl ha i hi
        suffices hr : ∃ l, Tendsto (fun j => raw (x.primary.scale j) h i k (partOf (rawStage x j ω)) m) atTop (𝓝 l) by
          obtain ⟨l, hr⟩ := hr
          exact ⟨l, hr.congr' (read_eventually hi ha k).symm⟩
        cases k with
        | area => exact ⟨_, (squash_continuous.tendsto _).comp h3⟩
        | rim => exact ⟨_, ((Real.continuous_arctan.tendsto _).comp h4).div_const 2⟩
        | cell q => simpa only [raw, placed_cell] using (⟨_, setDist_tendsto h1 (pt q)⟩ : ∃ l, Tendsto _ atTop (𝓝 l))
        | star q => simpa only [raw, placed_star] using (⟨_, setDist_tendsto h2 (pt q)⟩ : ∃ l, Tendsto _ atTop (𝓝 l))
      · exact ⟨0, tendsto_const_nhds.congr fun j => (ite_eq_right fun hj => hi hj.2).symm⟩
  · have h1 : ∀ᶠ j in atTop, ¬ finiteMosaicAdmissible (x.primary.finite j ω) (x.primary.scale j) h m :=
      not_frequently.1 fun hf => ha (hs hf)
    refine ⟨0, tendsto_const_nhds.congr' (h1.mono fun j hj => ?_)⟩
    rcases o with _ | ⟨i,k⟩
    · exact (ite_eq_right hj).symm
    · exact (ite_eq_right fun hj' => hj hj'.1).symm

/-- If all readings of y have the limits of those of x, the mosaics of y converge. -/
theorem limits_of_reads {y : RawSurfaceData Ω'} {ω' : Ω'} (hl : LimitsAt x.primary ω h m)
    (hr : ∀ o, ∃ l, Tendsto (read x ω m (h,o)) atTop (𝓝 l) ∧ Tendsto (read y ω' m (h,o)) atTop (𝓝 l)) :
    LimitsAt y.primary ω' h m := by
  intro hy i hi
  have hx : eventuallyAdmissible x.primary ω h m := by
    obtain ⟨l, h1, h2⟩ := hr none
    have h3 : Tendsto (read y ω' m (h,none)) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' (hy.mono fun j hj => (ite_eq_left hj).symm)
    obtain rfl := tendsto_nhds_unique h2 h3
    filter_upwards [h1.eventually_const_lt (zero_lt_one' ℝ)] with j hj
    by_contra hn
    exact hj.ne' (ite_eq_right hn)
  obtain ⟨h1, h2, h3, h4⟩ := hl hx i hi
  have hk : ∀ k, ∃ l, Tendsto (fun j => raw (x.primary.scale j) h i k (partOf (rawStage x j ω)) m) atTop (𝓝 l) ∧
      Tendsto (fun j => raw (y.primary.scale j) h i k (partOf (rawStage y j ω')) m) atTop (𝓝 l) := fun k => by
    obtain ⟨l, a, b⟩ := hr (some (i,k))
    exact ⟨l, a.congr' (read_eventually hi hx k), b.congr' (read_eventually hi hy k)⟩
  have hc : ∀ q, Tendsto (fun j => setDist (pt q) (retainedCell y.primary j ω' h m i)) atTop
      (𝓝 (setDist (pt q) (spatialUpperLimit fun j => retainedCell x.primary j ω h m i))) := fun q => by
    obtain ⟨l, a, b⟩ := hk (.cell q)
    simp only [raw, placed_cell] at a b
    exact tendsto_nhds_unique a (setDist_tendsto h1 (pt q)) ▸ b
  have ht : ∀ q, Tendsto (fun j => setDist (pt q) (retainedStar y.primary j ω' h m i)) atTop
      (𝓝 (setDist (pt q) (spatialUpperLimit fun j => retainedCell x.primary j ω h m i))) := fun q => by
    obtain ⟨l, a, b⟩ := hk (.star q)
    simp only [raw, placed_star] at a b
    exact tendsto_nhds_unique a (setDist_tendsto h2 (pt q)) ▸ b
  have e1 := limit_of_tests hc
  have e3 : Tendsto (fun j => retainedArea y.primary j ω' h m i) atTop
      (𝓝 (liminf (fun j => retainedArea x.primary j ω h m i) atTop)) := by
    obtain ⟨l, a, b⟩ := hk .area
    exact tendsto_of_squash (tendsto_nhds_unique a ((squash_continuous.tendsto _).comp h3) ▸ b)
  have e4 : Tendsto (fun j => retainedPerimeter y.primary j ω' h m i) atTop
      (𝓝 (liminf (fun j => retainedPerimeter x.primary j ω h m i) atTop)) := by
    obtain ⟨l, a, b⟩ := hk .rim
    exact tendsto_of_arctan
      (tendsto_nhds_unique a (((Real.continuous_arctan.tendsto _).comp h4).div_const 2) ▸ b)
  exact ⟨e1, same_limit e1 hc ht, by rwa [e3.liminf_eq], by rwa [e4.liminf_eq]⟩

end Point

/-! The marks with an index. -/

instance marks_neZero : NeZero mosaicMarkLaw := ⟨fun h => by
  have h1 := congrArg (fun μ => μ (univ ×ˢ {([] : List ℕ)})) h
  simp only [mosaicMarkLaw, Measure.prod_prod, Measure.coe_zero, Pi.zero_apply] at h1
  have : IsProbabilityMeasure seedsLaw := by unfold seedsLaw; infer_instance
  simp at h1⟩

instance marks_sFinite : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance

/-- Index and mark together; the null sets are those of all indices. -/
def indexedLaw : Measure (Index × MosaicMarks) := (Measure.count : Measure Index).toFinite.prod mosaicMarkLaw.toFinite

instance : IsProbabilityMeasure indexedLaw := by unfold indexedLaw; infer_instance

theorem ae_of_indexed {p : Index × MosaicMarks → Prop} (h : ∀ᵐ z ∂indexedLaw, p z) :
    ∀ᵐ m ∂mosaicMarkLaw, ∀ a, p (a,m) := by
  have h1 := Measure.ae_ae_of_ae_prod h
  rw [ae_toFinite, ae_toFinite, Measure.ae_count_iff] at h1
  exact ae_all_iff.2 h1

theorem ae_indexed {p : Index × MosaicMarks → Prop} (hp : MeasurableSet {z | p z})
    (h : ∀ᵐ m ∂mosaicMarkLaw, ∀ a, p (a,m)) : ∀ᵐ z ∂indexedLaw, p z := by
  refine (Measure.ae_prod_iff_ae_ae hp).2 (Eventually.of_forall fun a => ?_)
  rw [ae_toFinite]
  exact h.mono fun m hm => hm a

theorem read_measurable (x : RawSurfaceData Ω) (j : ℕ) : Measurable fun z : RawStage × (Index × MosaicMarks) =>
    val z.2.1 (x.primary.scale j) (partOf z.1) z.2.2 :=
  P564.measurable_varying (f := fun (z : RawStage × (Index × MosaicMarks)) a =>
      val a (x.primary.scale j) (partOf z.1) z.2.2)
    (fun a => (val_measurable a _).comp ((measurable_partOf.comp measurable_fst).prodMk measurable_snd.snd))
    measurable_snd.fst

theorem surface_limits {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) : HasMosaicLimits x.primary := by
  cases κ with
  | free => exact hx.1.1.2
  | unit n => exact hx.2.1

theorem Gap6_of : CriticalFK.P1382.Gap6 := by
  intro κ Ω _ x hx hs
  have hP : IsProbabilityMeasure x.primary.law := (P589.surface_core κ x hx).1
  have hl := surface_limits hx
  have hst := stage_measurable hx
  have good : ∀ᵐ ω ∂x.primary.law, ∀ᵐ m ∂mosaicMarkLaw, ∀ h, LimitsAt x.primary ω h m ∧
      ((∃ᶠ j in atTop, finiteMosaicAdmissible (x.primary.finite j ω) (x.primary.scale j) h m) →
        eventuallyAdmissible x.primary ω h m) := by
    filter_upwards [ae_all_iff.2 hl, ae_all_iff.2 hs] with ω h1 h2
    refine ae_all_iff.2 fun h => ?_
    filter_upwards [h1 h, h2 h] with m h3 h4
    exact ⟨h3, h4.2⟩
  obtain ⟨e, he, hf⟩ := P1653.fast indexedLaw x hst
    (fun j s z => val z.1 (x.primary.scale j) (partOf s) z.2) (read_measurable x)
    (fun j s s' h => by simp only [h]) (fun j s z => val_abs _ _ _ _) (by
      filter_upwards [good] with ω hω
      refine ae_indexed (p := fun z => ∃ l, Tendsto (fun j => read x ω z.2 z.1 j) atTop (𝓝 l)) ?_ ?_
      · exact measurableSet_exists_tendsto fun j => (read_measurable x j).comp measurable_prodMk_left
      · exact hω.mono fun m hm a => read_converges (hm a.1).2 (hm a.1).1 a.2)
  refine ⟨e, he, fun Ω' _ y r hy => ?_⟩
  obtain ⟨π, a1, a2, -, a3⟩ := hf Ω' y r hy
  have hsc : ∀ j, y.primary.scale j = x.primary.scale (r j) := fun j => congrFun hy.2.2.1 j
  intro h
  filter_upwards [a3, ae_limit a1 a2 good] with ω b1 b2
  filter_upwards [ae_of_indexed b1, b2] with m c1 c2
  refine limits_of_reads (x := x) (ω := π ω) (c2 h).1 fun o => ?_
  obtain ⟨l, d1, d2⟩ := c1 (h,o)
  exact ⟨l, d1, d2.congr fun j => by rw [read, hsc]⟩

end CriticalFK.P1654
#print axioms CriticalFK.P1654.Gap6_of
