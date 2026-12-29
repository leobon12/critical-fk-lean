import CriticalFK.P1918Read
import CriticalFK.P1917Event
import CriticalFK.P1917Mean
import CriticalFK.P1917Back

/-! P1918: `P1874.Gap5`. For one place y off the marks the probability of the event is small when the small place has small
probability, uniformly in offset and event (`place_small`); then a contrary sequence and dominated convergence in y. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1918
open S15 I01 P567 P1874 P705

theorem free_measurable (t : ℝ) : MeasurableSet (freePlaces t) := by
  have hO : IsOpen ({0, 1} : Set ℂ)ᶜ := (Set.toFinite ({0, 1} : Set ℂ)).isClosed.isOpen_compl
  have h1 : MeasurableSet {y : Place | ∀ w ∈ Metric.closedBall (10:ℂ) 8, y.1 + y.2 * w ∈ ({0, 1} : Set ℂ)ᶜ} :=
    (P1916.open_places (isCompact_closedBall _ _) hO).measurableSet
  have e : freePlaces t = {y | y.2 ≠ 0} ∩ ({_y | MarkFree (Metric.closedBall 10 8)} ∩
      wideChart t ⁻¹' {y : Place | ∀ w ∈ Metric.closedBall (10:ℂ) 8, y.1 + y.2 * w ∈ ({0, 1} : Set ℂ)ᶜ}) := by
    ext y
    refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h w hw h2 => ?_, fun h => ⟨(isCompact_closedBall _ _).image (by fun_prop), ?_, ?_⟩⟩)
    · rcases h2 with h2 | h2
      · exact h.2.1 ⟨w, hw, h2⟩
      · exact h.2.2 ⟨w, hw, h2⟩
    · rintro ⟨w, hw, h2⟩; exact h w hw (Or.inl h2)
    · rintro ⟨w, hw, h2⟩; exact h w hw (Or.inr h2)
  rw [e]
  exact (measurable_snd (measurableSet_singleton (0:ℂ)).compl).inter ((MeasurableSet.const _).inter (P1917.wide_measurable t h1))

section
variable {Ω : Type} [MeasurableSpace Ω]

attribute [local irreducible] movedTest supportCoordinate

/-- The event at the small place, inside a wall. -/
def smallHit (x : OrdinaryData Ω) (ξ t : ℝ) (i : ℤ) (E : Set NearRead) : ℝ≥0∞ :=
  ordinaryFieldLaw x (H20.smallRead x ξ i t ⁻¹' E ∩ ordinaryFields x ⁻¹' H20.smallPlaceWall t)

theorem weight_one (ξ : ℝ) (i : ℤ) : ENNReal.ofReal (S18.weight ξ (i - i)) = 1 := by simp [S18.weight]

theorem height_zero (i : ℤ) : ((i : ℝ) - i) * Real.log 2 = 0 := by simp

theorem tests_keep {t : ℝ} (ht : 0 < t) {v : PassageProfiles} (h1 : P1914.Anti v.1) (h2 : P1914.Anti v.2) :
    smallTests t (keepRead (Kt t) v) = moveRead (10 - 10 * t) t (Metric.closedBall 10 4) v :=
  Prod.ext ((smallList_keep t v.1).trans (funext fun n => smallList_eq ht h1 n))
    ((smallList_keep t v.2).trans (funext fun n => smallList_eq ht h2 n))

theorem tests_move {t : ℝ} (ht : 0 < t) {y : Place} (hy : y.2 ≠ 0) (v : PassageProfiles) :
    smallTests t (moveRead (wideChart t y).1 (wideChart t y).2 (Kt t) v) = moveRead y.1 y.2 (Metric.closedBall 10 4) v :=
  Prod.ext ((smallList_keep t (movedTest _ _ v.1)).trans (funext fun n => smallList_moved ht hy v.1 n))
    ((smallList_keep t (movedTest _ _ v.2)).trans (funext fun n => smallList_moved ht hy v.2 n))

/-- The read at the small place. -/
theorem read_small {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) (x : OrdinaryData Ω) (ξ : ℝ) (i : ℤ) (ω : OrdinaryFieldSample Ω) :
    (fieldPart t (big (ordinaryFields x ω)), smallTests t (keepRead (Kt t) (ordinaryProfiles x ξ i ω.1))) = H20.smallRead x ξ i t ω := by
  obtain ⟨r1, r2⟩ := P1914.ordinary_regular x ξ i ω.1
  rw [fieldPart_big ht h1, tests_keep ht r1.anti r2.anti]; rfl

/-- The read at the place y. -/
theorem read_place {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) {y : Place} (hy : y.2 ≠ 0) (x : OrdinaryData Ω) (ξ : ℝ) (i : ℤ) (ω : OrdinaryFieldSample Ω) :
    (fieldPart t (big (zoomFields (wideChart t y).1 (wideChart t y).2 0 (ordinaryFields x ω))),
      smallTests t (moveRead (wideChart t y).1 (wideChart t y).2 (Kt t) (ordinaryProfiles x ξ i ω.1))) = placeRead x ξ i y ω := by
  rw [fieldPart_moved ht h1 hy, tests_move ht hy]; rfl

/-- **One place.** -/
theorem place_small (hconv : I01.OrdinaryKernelConversion) (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (hB : BothColours)
    (x : OrdinaryExtractions Ω) (ξ : ℝ) {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) {y : Place} (hy : y ∈ freePlaces t)
    {q : ℝ≥0∞} (hq : 0 < q) (hq' : q ≠ ∞) :
    ∃ η : ℝ≥0∞, 0 < η ∧ ∀ (i : ℤ) (E : Set NearRead), MeasurableSet E → smallHit x.val ξ t i E ≤ η → walledHit x.val ξ t i E y ≤ q := by
  have hx := x.property.1
  have : IsProbabilityMeasure x.val.law := hx.2.1
  have hfin : IsFiniteMeasure (ordinaryFieldLaw x.val) := P513.fieldLaw_finite x.val hx.2.2.2.1
  have : IsFiniteMeasure (fieldLaw x.val) := by unfold fieldLaw; infer_instance
  have hF := P519.fields_measurable x.val hx
  have ha := P1917.wide_ne ht hy.1
  set z := (wideChart t y).1
  set a := (wideChart t y).2
  have mG : Measurable (zoomFields z a 0) := zoomFields_measurable (WallsLocal_of h6) z ha 0
  obtain ⟨m2, l2⟩ := affine_field z ha
  have hcl := (P1451.ordinary_class hC h6.1 hB hx).1
  have a1 : (fieldLaw x.val).map Prod.snd ≪ S10.auxiliaryLaw :=
    (hcl.map measurable_snd).trans Measure.quasiMeasurePreserving_snd.absolutelyContinuous
  have a2 : (fieldLaw x.val).map (fun f => (zoomFields z a 0 f).2) ≪ S10.auxiliaryLaw := by
    have h2 := a1.map m2
    rw [l2, Measure.map_map m2 measurable_snd] at h2
    exact h2
  obtain ⟨A, w, hA, hw, hl⟩ := walls_list h6.2.1 (isCompact_closedBall (10:ℂ) (5 * t)) wide
  obtain ⟨η, h2, H⟩ := P1917.small_mean (law_ac hC h6.1 hB hx ha hy.2 mG) hq hq'
  refine ⟨η, h2, fun i E hE hs => ?_⟩
  obtain ⟨Q, hQm, hQ1, hQ2⟩ := hconv Ω x ξ i i z a (Kt t) 10 8 ha (isCompact_closedBall _ _) hy.2
  simp only [weight_one, height_zero, div_one] at hQ2
  have mP := P1917.profiles_measurable ξ hx i
  have mY := (P1917.keep_measurable (Kt t)).comp mP
  have mX := (P1917.move_measurable z a (Kt t)).comp mP
  have e1 : smallHit x.val ξ t i E = ∫⁻ l, psi t E A w Q l ∂(fieldLaw x.val).map big := by
    refine Eq.trans ?_ (prob_eq (G := id) ht h1 hE hA hw hl hF mY measurable_id a1 hQ1)
    exact congrArg _ (Set.ext fun ω => and_congr (iff_of_eq (congrArg (· ∈ E) (read_small ht h1 x.val ξ i ω).symm)) Iff.rfl)
  have e2 : walledHit x.val ξ t i E y = ∫⁻ l, psi t E A w Q l ∂(fieldLaw x.val).map fun f => big (zoomFields z a 0 f) := by
    refine Eq.trans ?_ (prob_eq (G := zoomFields z a 0) ht h1 hE hA hw hl hF mX mG a2 hQ2)
    exact congrArg _ (Set.ext fun ω => and_congr (iff_of_eq (congrArg (· ∈ E) (read_place ht h1 hy.1 x.val ξ i ω).symm)) Iff.rfl)
  rw [e2]
  rw [e1] at hs
  exact H _ (psi_measurable ht h1 hE hA hw) psi_le hs

theorem to_small (hconv : I01.OrdinaryKernelConversion) (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (h6 : S10.P6_1)
    (hw : S43.WholePlane) (hm : S43.WholePlaneMobius) (x : OrdinaryExtractions Ω) (ξ : ℝ) : ToSmall x.val ξ := by
  intro t c ht h1 hc
  have hx := x.property.1
  have : IsProbabilityMeasure x.val.law := hx.2.1
  have hfin : IsFiniteMeasure (ordinaryFieldLaw x.val) := P513.fieldLaw_finite x.val hx.2.2.2.1
  have : IsFiniteMeasure (fieldLaw x.val) := by unfold fieldLaw; infer_instance
  have hB := BothColours_of hC h9 h6 (P706.WholeWallExhaustion_of h6 hw hm)
  by_contra hno
  push Not at hno
  have hpos : ∀ n : ℕ, (0 : ℝ≥0∞) < ((n : ℝ≥0∞) + 1)⁻¹ := fun n => ENNReal.inv_pos.2 (by finiteness)
  choose i E hE hcE hs using fun n : ℕ => hno _ (hpos n)
  obtain ⟨G, hGm, hG, hAE⟩ := P1917.event_borel hC h9 h6 hw hm hx ht
  have hG' : ∀ᵐ p ∂spots.prod (fieldLaw x.val), p ∈ G := by
    refine (Measure.measure_prod_null hGm.compl).2 ?_
    filter_upwards [nonzero_ae] with y hy
    exact hG y hy
  have hmeas : ∀ n, AEMeasurable (walledHit x.val ξ t (i n) (E n)) (spots.restrict (freePlaces t)) := fun n => by
    obtain ⟨A, hAm, hA⟩ := hAE (E n) (hE n)
    refine AEMeasurable.restrict ((P1917.chance_aemeasurable ξ hG' (i n) hAm hA).lintegral_prod_right'.congr ?_)
    filter_upwards [nonzero_ae] with y hy
    exact (P1917.hit_eq ξ hx (i n) hAm hA (hG y hy)).symm
  have hlim : ∀ y ∈ freePlaces t, Tendsto (fun n => walledHit x.val ξ t (i n) (E n) y) atTop (𝓝 0) := fun y hy => by
    refine ENNReal.tendsto_nhds_zero.2 fun q hq => ?_
    have hq1 : min q 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    obtain ⟨η, h2, H⟩ := place_small hconv hC h6 hB x ξ ht h1 hy (lt_min hq one_pos) hq1
    obtain ⟨N, hN⟩ := ENNReal.exists_inv_nat_lt h2.ne'
    filter_upwards [eventually_ge_atTop N] with n hn
    refine (H (i n) (E n) (hE n) ((hs n).le.trans ((ENNReal.inv_le_inv.2 ?_).trans hN.le))).trans (min_le_left _ _)
    exact (Nat.cast_le.2 hn).trans le_self_add
  have hint := tendsto_lintegral_of_dominated_convergence' (μ := spots.restrict (freePlaces t)) (fun _ => ordinaryFieldLaw x.val univ)
    hmeas (fun n => ae_of_all _ fun y => measure_mono (subset_univ _)) (by rw [lintegral_const]; finiteness)
    (f := fun _ => 0) ((ae_restrict_mem (free_measurable t)).mono fun y hy => hlim y hy)
  rw [lintegral_zero] at hint
  exact absurd (ge_of_tendsto' hint hcE) (not_le.2 hc)

end

theorem Gap5_of (hconv : CriticalFK.I01.OrdinaryKernelConversion) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9)
    (h6 : CriticalFK.S10.P6_1) (hw : CriticalFK.S43.WholePlane) (hm : CriticalFK.S43.WholePlaneMobius) : CriticalFK.P1874.Gap5 :=
  fun _ _ _ x ξ _ => to_small hconv hC h9 h6 hw hm x ξ

end CriticalFK.P1918
#print axioms CriticalFK.P1918.Gap5_of
