import CriticalFK.P913Generation
import CriticalFK.P913FrameCells
import CriticalFK.P492ResolvedArea

/-! P913: small cells of a late generation, and the area estimate in the supplied frame. -/
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P913
open S48
open P492 (Addr)

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {z : Z}

/-- All cells of generation `d` have spherical diameter at most `η`. -/
def Fine (Φ : FanSpace T Z) (z : Z) (d : ℕ) (η : ℝ) : Prop :=
  ∀ a : List ℕ, a.length = d → ∀ u ∈ Metric.closedBall (0 : ℂ) 1, ∀ v ∈ Metric.closedBall (0 : ℂ) 1,
    dist (OnePoint.some (Φ.view z a u) : ST3.Sphere) (OnePoint.some (Φ.view z a v)) ≤ η

theorem fine_of_mesh (h : SampleGood Φ z)
    (hm : ∀ ε > 0, {a | ε ≤ Metric.diam (Φ.view z a '' Metric.closedBall 0 1)}.Finite) (d : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ D, d ≤ D ∧ Fine Φ z D η := by
  have hc := (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous
    (OnePoint.continuous_coe.continuousOn : ContinuousOn (OnePoint.some : ℂ → ST3.Sphere) _)
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.1 hc η hη
  obtain ⟨B, hB⟩ := ((hm δ hδ).image List.length).bddAbove
  refine ⟨max d (B + 1), le_max_left _ _, fun a ha u hu v hv => ?_⟩
  have hlt : Metric.diam (Φ.view z a '' Metric.closedBall 0 1) < δ := by
    by_contra hn
    have h1 := hB ⟨a, not_lt.1 hn, rfl⟩
    have h2 := le_max_right d (B + 1)
    omega
  have hsub : Φ.view z a '' Metric.closedBall 0 1 ⊆ Metric.closedBall 0 1 := (view_maps h a []).image_subset
  exact (hclose _ (view_maps h a [] hu) _ (view_maps h a [] hv)
    ((Metric.dist_le_diam_of_mem (Metric.isBounded_closedBall.subset hsub) ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩).trans_lt hlt)).le

/-- What nearness of the callers says about one address of generation `D`: near mass, and the whole cell is near. -/
def Matched (Φ : FanSpace T Z) (z : Z) (δ : ℝ) {x : FanInput} (F : Frame x.1) (a : List ℕ)
    (c : I01.FanCaller (ST1.representative F.cap.sample.1)) : Prop :=
  fanFrom F.cap x.2 none a = some c ∧
    |(S03.diskVolume c.disk.filling.2 : ℝ) * areaUnit x.1.1 - mass Φ z a| < δ ∧
    ∀ p ∈ c.disk.cell, ∃ w ∈ Metric.closedBall (0 : ℂ) 1, dist (F.place p) (OnePoint.some (Φ.view z a w)) < δ

theorem matched_exists {D : ℕ} {δ : ℝ} {x : FanInput} {F : Frame x.1} (hn : CallersNear Φ none D δ x F z)
    (a : List ℕ) (ha : a.length ≤ D) (hl : ∀ i ∈ a, (i : ℝ) < 1 / δ) : ∃ c, Matched Φ z δ F a c := by
  obtain ⟨c, hc, -, h2, h3, -⟩ := hn a ha hl
  refine ⟨c, hc, ?_, h3⟩
  rw [one_mul, mul_comm (areaUnit x.1.1)] at h2
  exact h2

theorem root_volume {D : ℕ} {δ : ℝ} {x : FanInput} {F : Frame x.1} (hn : CallersNear Φ none D δ x F z) :
    (S03.diskVolume x.1.2 : ℝ) * areaUnit x.1.1 < (T.disk (Φ.node z [])).totalArea + δ := by
  obtain ⟨c, hc, h2, -⟩ := matched_exists hn [] (Nat.zero_le _) (by simp)
  cases hc
  have h3 := (abs_lt.1 h2).2
  have h4 : mass Φ z [] = (T.disk (Φ.node z [])).totalArea := by
    change (1 : ℝ) ^ 2 * _ = _
    rw [one_pow, one_mul]
  rw [h4] at h3
  change (S03.diskVolume x.1.2 : ℝ) * areaUnit x.1.1 - _ < δ at h3
  linarith

/-- The cell at `a` comes within `δ` of `S`. -/
def Touches (Φ : FanSpace T Z) (z : Z) (δ : ℝ) (S : Set ST3.Sphere) (a : List ℕ) : Prop :=
  ∃ u ∈ Metric.closedBall (0 : ℂ) 1, ∃ s ∈ S, dist s (OnePoint.some (Φ.view z a u)) < δ

theorem touching_mass (h : SampleGood Φ z) {D : ℕ} {η δ ε : ℝ} (hε : η + δ < ε) (hfine : Fine Φ z D η)
    (J : Finset (Addr D)) (S : Set ST3.Sphere) :
    ∑ a ∈ J.filter (fun a => Touches Φ z δ S (lst a)), mass Φ z (lst a) ≤
      (((T.disk (Φ.node z [])).area.map OnePoint.some) (Metric.thickening ε S)).toReal := by
  have hν := cells_mass_le h (J.filter fun a => Touches Φ z δ S (lst a))
    (S := Metric.thickening ε S) Metric.isOpen_thickening.measurableSet fun a ha v hv => by
      obtain ⟨-, u, hu, s, hs, hsu⟩ := Finset.mem_filter.1 ha
      have hd := hfine (lst a) (lst_length a) v hv u hu
      refine Metric.mem_thickening_iff.2 ⟨s, hs, ?_⟩
      have hh := dist_triangle (OnePoint.some (Φ.view z (lst a) v)) (OnePoint.some (Φ.view z (lst a) u)) s
      rw [dist_comm (OnePoint.some (Φ.view z (lst a) u)) s] at hh
      linarith
  have hνR := ENNReal.toReal_mono (measure_ne_top ((T.disk (Φ.node z [])).area.map OnePoint.some) _) hν
  rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun a _ => mass_nonneg _)] at hνR

theorem frame_finite {D : S08.Filling} (F : Frame D) : IsFiniteMeasure F.area :=
  ⟨lt_of_le_of_lt (P492.frame_area_upper F) ENNReal.ofReal_lt_top⟩

theorem fan_apart {D : S08.Filling} (F : Frame D) (u : I01.Seeds) (w : Option (ℕ × ℕ)) {a b : List ℕ}
    {c d : I01.FanCaller (ST1.representative F.cap.sample.1)} (hl : a.length = b.length) (hn : a ≠ b)
    (hc : fanFrom F.cap u w a = some c) (hd : fanFrom F.cap u w b = some d) : Disjoint (rg c.disk) (rg d.disk) := by
  unfold fanFrom at hc hd
  have h := descend_apart (x := seeded F.cap u) a b (c := startCaller F.cap u w) (d := c) (e := d) hl hn hc hd
  exact h

/-- The callers away from `S` carry disjoint flags outside of `S`. -/
theorem away_volume (hcap : S48.CapSphere) {D : ℕ} {δ : ℝ} {x : FanInput} (F : Frame x.1) (K : Finset (Addr D))
    (c : K → I01.FanCaller (ST1.representative F.cap.sample.1)) (hc : ∀ a, Matched Φ z δ F (lst a.val) (c a))
    {S : Set ST3.Sphere} (hS : IsClosed S) (hK : ∀ a ∈ K, ¬ Touches Φ z δ S (lst a)) :
    ∑ a : K, (S03.diskVolume (c a).disk.filling.2 : ℝ) * areaUnit x.1.1 ≤ (F.area Sᶜ).toReal := by
  have := frame_finite F
  have hdis : Pairwise fun i j : K => Disjoint (rg (c i).disk) (rg (c j).disk) := fun i j hij => by
    have hl : (lst i.val).length = (lst j.val).length := (lst_length _).trans (lst_length _).symm
    have hne : lst i.val ≠ lst j.val := fun he => hij (Subtype.ext (lst_injective he))
    exact fan_apart F x.2 none hl hne (hc i).1 (hc j).1
  have hlow := family_area hcap (F := F) c (fun a => counted F x.2 none _ (hc a).1) hdis hS.measurableSet.compl
    fun a => by
      rintro _ ⟨p, hp, rfl⟩ hpS
      obtain ⟨w, hw, hd⟩ := (hc a).2.2 p hp
      exact hK a.val a.property ⟨w, hw, _, hpS, hd⟩
  have hlowR := ENNReal.toReal_mono (measure_ne_top F.area Sᶜ) hlow
  rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (P492.areaUnit_nonneg _))] at hlowR

/-- Finitely many errors `δ`. -/
theorem sum_error {I : Type*} (K : Finset I) {n : ℕ} (hn : K.card ≤ n) (m : I → ℝ) (v : K → ℝ) {η δ : ℝ}
    (hδ : 0 < δ) (hδη : δ ≤ η / (n + 1)) (h : ∀ a : K, |v a - m a| < δ) : ∑ a ∈ K, m a ≤ (∑ a, v a) + η := by
  have h1 : ∑ a ∈ K, m a = ∑ a : K, m a := (Finset.sum_coe_sort K m).symm
  have h2 : ∑ a : K, m a ≤ ∑ a : K, (v a + δ) := Finset.sum_le_sum fun a _ => by
    have := (abs_lt.1 (h a)).1
    linarith
  have h3 : ∑ a : K, (v a + δ) = (∑ a, v a) + K.card * δ := by simp [Finset.sum_add_distrib]
  have h4 : (K.card : ℝ) ≤ n := by exact_mod_cast hn
  have h5 : δ * (n + 1) ≤ η := (le_div_iff₀ (by positivity)).1 hδη
  have h6 : (K.card : ℝ) * δ ≤ n * δ := mul_le_mul_of_nonneg_right h4 hδ.le
  rw [h1]
  linarith

theorem total_area {x : FanInput} (F : Frame x.1) {S : Set ST3.Sphere} (hS : IsClosed S) :
    (F.area S).toReal + (F.area Sᶜ).toReal ≤ ((S03.diskVolume x.1.2 : ℝ) + x.1.1) * areaUnit x.1.1 := by
  have := frame_finite F
  have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top (P492.frame_area_upper F)
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (P492.areaUnit_nonneg _))] at hu
  rwa [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), measure_add_measure_compl hS.measurableSet]

/-- The area estimate in the supplied frame. -/
theorem area_resolved (hcap : S48.CapSphere) (h : SampleGood Φ z) {D : ℕ} {η δ ε : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (hδη : δ ≤ η) (hε : 4 * η < ε) (hfine : Fine Φ z D η) (J : Finset (Addr D))
    (hJ : (T.disk (Φ.node z [])).totalArea - η < ∑ a ∈ J, mass Φ z (lst a)) (hJδ : δ ≤ η / (J.card + 1))
    (hlab : ∀ a ∈ J, ∀ i ∈ lst a, (i : ℝ) < 1 / δ) {x : FanInput} (F : Frame x.1)
    (hring : (x.1.1 : ℝ) * areaUnit x.1.1 < η) (hn : CallersNear Φ none D δ x F z) :
    AreaNear ε ∅ F (Φ.rooted z []) := by
  have := frame_finite F
  intro S hS
  rw [image_empty, Metric.thickening_empty, sdiff_empty, rooted_area]
  let K := J.filter fun a => ¬ Touches Φ z δ S (lst a)
  have hKJ : K ⊆ J := Finset.filter_subset _ _
  have hex : ∀ a : K, ∃ c, Matched Φ z δ F (lst a.val) c := fun a =>
    matched_exists hn _ (lst_length _).le (hlab a.val (hKJ a.property))
  choose c hc using hex
  have h1 := touching_mass h (by linarith : η + δ < ε) hfine J S
  have h2 := away_volume hcap F K c hc hS fun a ha => (Finset.mem_filter.1 ha).2
  have h3 := sum_error K (Finset.card_le_card hKJ) (fun a => mass Φ z (lst a)) _ hδ hJδ fun a => (hc a).2.1
  have h4 : ∑ a ∈ J.filter (fun a => Touches Φ z δ S (lst a)), mass Φ z (lst a) + ∑ a ∈ K, mass Φ z (lst a) =
      ∑ a ∈ J, mass Φ z (lst a) := Finset.sum_filter_add_sum_filter_not _ _ _
  have h5 := total_area F hS
  have h6 := root_volume hn
  rw [add_mul] at h5
  have hr : (F.area S).toReal ≤
      (((T.disk (Φ.node z [])).area.map OnePoint.some) (Metric.thickening ε S)).toReal + ε := by
    linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top F.area S),
    ← ENNReal.ofReal_toReal (measure_ne_top ((T.disk (Φ.node z [])).area.map OnePoint.some) (Metric.thickening ε S)),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by linarith : 0 ≤ ε)]
  exact ENNReal.ofReal_le_ofReal hr

/-- Finitely many labels are below one bound. -/
theorem label_bound {D : ℕ} (J : Finset (Addr D)) : ∃ B : ℝ, 0 < B ∧ ∀ a ∈ J, ∀ i ∈ lst a, (i : ℝ) < B := by
  refine ⟨(J.sup fun a => (lst a).sum : ℕ) + 1, by positivity, fun a ha i hi => ?_⟩
  have h1 : i ≤ (lst a).sum := List.le_sum_of_mem hi
  have h2 : (lst a).sum ≤ J.sup fun a => (lst a).sum := Finset.le_sup (f := fun a => (lst a).sum) ha
  have h3 : (i : ℝ) ≤ (J.sup fun a => (lst a).sum : ℕ) := by exact_mod_cast h1.trans h2
  linarith

#print axioms area_resolved
end CriticalFK.P913
