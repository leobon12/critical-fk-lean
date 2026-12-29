import CriticalFK.P484Length

/-! P484: `cutLength` is a Borel function of the field and the loop, on the simple loops of the open disk. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P484
open S04 S09 S48 InteractingSLE.WangWu

theorem measurableSet_all {X ι : Type*} [MeasurableSpace X] [Countable ι] {p : ι → X → Prop}
    (h : ∀ i, MeasurableSet {x | p i x}) : MeasurableSet {x | ∀ i, p i x} := by
  have e : {x | ∀ i, p i x} = ⋂ i, {x | p i x} := by ext x; simp
  rw [e]; exact MeasurableSet.iInter h

/-- The normalized interior map at the point number `n` is a chart into the disk. -/
def ChartOk (n : ℕ) (η : ST3.Loop) : Prop :=
  TopologicalSpace.denseSeq ℂ n ∈ jordanIn (P39.planeTrace η) ∧
  S05M2.Disky (P39.complementWindow η) (TopologicalSpace.denseSeq ℂ n) ∧
  ∀ m, TopologicalSpace.denseSeq ℂ m ∈ Metric.ball (0 : ℂ) 1 →
    ‖S05M2.rmap (P39.complementWindow η) (TopologicalSpace.denseSeq ℂ n) (TopologicalSpace.denseSeq ℂ m)‖ ≤ 1

theorem measurable_rmapAt (z w : ℂ) : Measurable fun η : ST3.Loop => S05M2.rmap (P39.complementWindow η) z w :=
  S05M2.measurable_rmap.comp (f := fun η : ST3.Loop => (P39.complementWindow η, z, w))
    (P39.complement_measurable.prodMk measurable_const)

theorem measurableSet_chartOk (n : ℕ) : MeasurableSet {η | ChartOk n η} := by
  refine ((measurable_id.prodMk measurable_const) P39.plane_inside_membership_measurable).inter
    (((measurable_id.prodMk measurable_const) P39.riemann_locus_measurable).inter ?_)
  refine measurableSet_all fun m => ?_
  by_cases hm : TopologicalSpace.denseSeq ℂ m ∈ Metric.ball (0 : ℂ) 1
  · simp only [hm, true_imp_iff]
    exact measurableSet_le (measurable_rmapAt _ _).norm measurable_const
  · simp [hm]

/-- A bounded conformal image of the disk with bound 1 on a dense set lies in the open disk. -/
theorem chartOk_conf {n : ℕ} {η : ST3.Loop} (h : ChartOk n η) :
    Conf (S05M2.rmap (P39.complementWindow η) (TopologicalSpace.denseSeq ℂ n)) dWin dWin := by
  obtain ⟨-, h2, h3⟩ := h
  obtain ⟨hb, -, -⟩ := S05M2.rmap_isNorm h2
  set f := S05M2.rmap (P39.complementWindow η) (TopologicalSpace.denseSeq ℂ n)
  have hD := P189.points_disk
  have hc : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z ∈ Metric.closedBall (0 : ℂ) 1 := fun z hz => by
    have h4 : z ∈ closure (Metric.ball (0 : ℂ) 1 ∩ range (TopologicalSpace.denseSeq ℂ)) :=
      (TopologicalSpace.denseRange_denseSeq ℂ).open_subset_closure_inter Metric.isOpen_ball hz
    have h5 : ContinuousWithinAt f (Metric.ball 0 1 ∩ range (TopologicalSpace.denseSeq ℂ)) z :=
      (hb.1.continuousOn z hz).mono inter_subset_left
    refine closure_minimal ?_ Metric.isClosed_closedBall (h5.mem_closure_image h4)
    rintro _ ⟨w, ⟨hw, m, rfl⟩, rfl⟩
    exact mem_closedBall_zero_iff.2 (h3 m hw)
  have ho : f '' Metric.ball 0 1 ⊆ Metric.ball 0 1 := by
    have h6 := P189.image_open hb.1 hb.2.injOn
    have h7 : f '' Metric.ball 0 1 ⊆ interior (Metric.closedBall 0 1) :=
      interior_maximal (by rintro _ ⟨z, hz, rfl⟩; exact hc z hz) h6
    rwa [interior_closedBall _ one_ne_zero] at h7
  exact ⟨by rw [hD]; exact hb.1, by rw [hD]; exact hb.2.injOn, by rw [hD]; exact fun z hz => ho ⟨z, hz, rfl⟩⟩

/-- The interior of a simple loop of the open disk lies in the disk, and it has a good chart. -/
theorem inside_ball {η : ST3.Loop} (hs : η.IsSimple) (ht : η.trace ⊆ OnePoint.some '' Metric.ball (0 : ℂ) 1) :
    (OnePoint.infty : ST3.Sphere) ∉ η.trace ∧ jordanIn (P39.planeTrace η) ⊆ Metric.ball 0 1 := by
  have hi : (OnePoint.infty : ST3.Sphere) ∉ η.trace := fun h => by
    obtain ⟨z, -, hz⟩ := ht h; exact OnePoint.coe_ne_infty z hz
  refine ⟨hi, fun z hz => ?_⟩
  by_contra hz1
  have hJ := P39.planeTrace_jordan hs hi
  have hsub : P39.planeTrace η ⊆ Metric.ball 0 1 := fun w hw => by
    obtain ⟨u, hu, e⟩ := ht hw
    rwa [← OnePoint.coe_injective e]
  have hz2 : z ≠ 0 := fun h => hz1 (h ▸ Metric.mem_ball_self one_pos)
  -- the ray from `z` to infinity
  let R : Set ℂ := (fun r : ℝ => (r : ℂ) * z) '' Ici 1
  have hR : IsPreconnected R := isPreconnected_Ici.image _ (by fun_prop)
  have hz3 : 1 ≤ ‖z‖ := by simpa using hz1
  have hd : Disjoint R (P39.planeTrace η) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨r, hr, rfl⟩ h
    have := mem_ball_zero_iff.1 (hsub h)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hr)] at this
    nlinarith [mem_Ici.1 hr]
  have h1 := IsPreconnected.subset_jordanIn hJ hR hd ⟨z, ⟨1, mem_Ici.2 le_rfl, by simp⟩, hz⟩
  obtain ⟨C, hC⟩ := (isBounded_jordanIn hJ).exists_norm_le
  have h2 := hC _ (h1 ⟨max 1 (C + 1), mem_Ici.2 (le_max_left _ _), rfl⟩)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _))] at h2
  nlinarith [le_max_right 1 (C + 1), le_max_left 1 (C + 1)]

theorem exists_chartOk {η : ST3.Loop} (hs : η.IsSimple) (ht : η.trace ⊆ OnePoint.some '' Metric.ball (0 : ℂ) 1) :
    ∃ n, ChartOk n η := by
  obtain ⟨hi, hb⟩ := inside_ball hs ht
  have hJ := P39.planeTrace_jordan hs hi
  have hne : (jordanIn (P39.planeTrace η)).Nonempty := by
    obtain ⟨h, -, h2⟩ := exists_homeomorph_jordanIn hJ
    exact h2 ▸ ⟨h 0, 0, Metric.mem_ball_self one_pos, rfl⟩
  obtain ⟨_, hz, n, rfl⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).inter_open_nonempty _ (isOpen_jordanIn hJ) hne
  obtain ⟨h1, -, -⟩ := P39.interiorMap_spec hJ hz
  exact ⟨n, hz, P39.jordan_disky hJ hz, fun m hm =>
    (mem_ball_zero_iff.1 (hb (h1.2.mapsTo hm))).le⟩

def chartMap (n : ℕ) (η : ST3.Loop) : ℂ → ℂ :=
  if ChartOk n η then S05M2.rmap (P39.complementWindow η) (TopologicalSpace.denseSeq ℂ n) else id

theorem chartMap_conf (n : ℕ) (η : ST3.Loop) : Conf (chartMap n η) dWin dWin := by
  unfold chartMap; split_ifs with h
  · exact chartOk_conf h
  · exact ⟨differentiableOn_id, injOn_id _, fun _ h => h⟩

def lenAt (n : ℕ) (p : StripField × ST3.Loop) : ℝ := mass (chg 2 dWin (chartMap n p.2) (unitChart p.1))

theorem measurable_lenAt (n : ℕ) : Measurable (lenAt n) := by
  have h1 := S05M6.measurable_chg_family (Ω := ST3.Loop) 2 (U := dWin) (V := dWin) (F := chartMap n)
    (chartMap_conf n) fun z _ => by
      have e : (fun η => chartMap n η z) = fun η => if ChartOk n η then
          S05M2.rmap (P39.complementWindow η) (TopologicalSpace.denseSeq ℂ n) z else z := by
        funext η; unfold chartMap; split_ifs <;> rfl
      rw [e]
      exact Measurable.ite (measurableSet_chartOk n) (measurable_rmapAt _ _) measurable_const
  exact measurable_mass.comp (h1.comp (f := fun p : StripField × ST3.Loop => (unitChart p.1, p.2))
    ((P189.measurable_unitChart.comp measurable_fst).prodMk measurable_snd))

theorem lenAt_eq {n : ℕ} (d : DiskState) {η : ST3.Loop} (hs : η.IsSimple)
    (ht : η.trace ⊆ OnePoint.some '' Metric.ball (0 : ℂ) 1) (h : ChartOk n η) :
    cutLength d η = lenAt n (d.1, η) := by
  obtain ⟨hi, -⟩ := inside_ball hs ht
  refine cutLength_eq d (chartMap_conf n η) ?_
  rw [← P39.inside_eq_loopInterior hs hi, chartMap, ite_eq_left h,
    ← (P39.interiorMap_spec (P39.planeTrace_jordan hs hi) h.1).1.2.image_eq, image_image]

/-- **The length is Borel** on the simple loops of the open disk. -/
theorem exists_length : ∃ Λ : StripField × ST3.Loop → ℝ, Measurable Λ ∧ ∀ (d : DiskState) (η : ST3.Loop),
    η.IsSimple → η.trace ⊆ OnePoint.some '' Metric.ball (0 : ℂ) 1 → cutLength d η = Λ (d.1, η) := by
  have hex : ∀ p : StripField × ST3.Loop, ∃ n, ChartOk n p.2 ∨ ∀ m, ¬ ChartOk m p.2 := fun p => by
    by_cases h : ∃ n, ChartOk n p.2
    · exact h.imp fun n hn => .inl hn
    · exact ⟨0, .inr (not_exists.1 h)⟩
  refine ⟨fun p => lenAt (Nat.find (hex p)) p, Measurable.find measurable_lenAt (fun n => ?_) hex, fun d η hs ht => ?_⟩
  · have h1 := measurableSet_chartOk n
    have h2 : MeasurableSet {η | ∀ m, ¬ ChartOk m η} := measurableSet_all fun m => (measurableSet_chartOk m).compl
    exact measurable_snd (h1.union h2)
  · refine lenAt_eq d hs ht ((Nat.find_spec (hex (d.1, η))).resolve_right fun h => ?_)
    obtain ⟨n, hn⟩ := exists_chartOk hs ht
    exact h n hn

end CriticalFK.P484
