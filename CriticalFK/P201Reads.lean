import CriticalFK.P25Det

/-! P201: the law of a random open set with two values is unique: the partition of a sequence of points
into cells, and the points with a given value, have the same law for all such sets, also when the
domain is seen through two different charts. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped ENNReal Classical
namespace CriticalFK.P201
open CriticalFK.P25 S10

abbrev Reading := (ℕ → ℕ → Prop) × (ℕ → Prop)

/-- The reading of an open set with values along a sequence of points. -/
def Cd (s : ℕ → ℂ) (v : ℝ) (D : Set ℂ) (m : ℂ → ℝ) : Reading :=
  (fun i j => s j ∈ connectedComponentIn D (s i), fun i => s i ∈ D ∧ m (s i) = v)

/-- The reading of a layer. -/
def LC (U : Window) (t : ℕ → ℂ) (v : ℝ) (A : Layer) : Reading :=
  (fun i j => ∃ n, t i ∈ points (cell U A n) ∧ t j ∈ points (cell U A n),
    fun i => ∃ n, t i ∈ points (cell U A n) ∧ A.label n = v)

theorem meas_mc (U : Window) (z : ℂ) (n : ℕ) : MeasurableSet {A : Layer | z ∈ points (cell U A n)} := by
  have h : Measurable fun A : Layer => ((U, A), z) :=
    (measurable_const.prodMk measurable_id).prodMk measurable_const
  exact h (P202.measurableSet_mem_cell n)

theorem meas_LC (U : Window) (t : ℕ → ℂ) (v : ℝ) : Measurable (LC U t v) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_)
    (measurable_pi_iff.2 fun i => ?_)
  · refine measurableSet_setOfPred.1 ?_
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun n => (meas_mc U _ n).inter (meas_mc U _ n)
  · refine measurableSet_setOfPred.1 ?_
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun n => (meas_mc U _ n).inter
      (P202.measurable_label_apply n (measurableSet_singleton v))

theorem index_congr {U : Window} {A A' : Layer} (h : A.trace = A'.trace) (n : ℕ) :
    CellIndex U A n ↔ CellIndex U A' n := by simp only [CellIndex, rawCell, h]

theorem cell_congr' {U : Window} {A A' : Layer} (h : A.trace = A'.trace) (n : ℕ) :
    cell U A n = cell U A' n := by simp only [cell, index_congr h, rawCell, h]

theorem LC_congr {U : Window} {t : ℕ → ℂ} {v : ℝ} {A A' : Layer} (h : A.trace = A'.trace)
    (hl : ∀ n, CellIndex U A n → A.label n = A'.label n) : LC U t v A = LC U t v A' := by
  refine Prod.ext (funext fun i => funext fun j => propext ?_) (funext fun i => propext ?_)
  · simp only [LC, cell_congr' h]
  · refine exists_congr fun n => ?_
    rw [← cell_congr' h]
    exact and_congr_right fun hn => by rw [hl n (P202.index_of_mem hn)]

section
variable {φ : ℂ → ℂ} {U : Window} (hφ : IsConformalBijection φ (points hWin) (points U))
include hφ

theorem cc_image {D : Set ℂ} (hDH : D ⊆ H) {x : ℂ} (hx : x ∈ D) :
    connectedComponentIn (φ '' D) (φ x) = φ '' connectedComponentIn D x := by
  have h1 : connectedComponentIn D x ⊆ D := connectedComponentIn_subset _ _
  refine Subset.antisymm ?_ ?_
  · have h2 : connectedComponentIn (φ '' D) (φ x) ⊆ φ '' D := connectedComponentIn_subset _ _
    have hU : φ '' D ⊆ points U := by rintro _ ⟨y, hy, rfl⟩; exact hφ.2.mapsTo (hDH hy)
    have h3 : ig φ '' connectedComponentIn (φ '' D) (φ x) ⊆ connectedComponentIn D x := by
      refine IsPreconnected.subset_connectedComponentIn (isPreconnected_connectedComponentIn.image _
        ((ig_diff hφ).continuousOn.mono (h2.trans hU)))
        ⟨φ x, mem_connectedComponentIn (mem_image_of_mem _ hx), ig_left hφ (hDH hx)⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨w, hw, rfl⟩ := h2 hy
      rw [ig_left hφ (hDH hw)]; exact hw
    intro y hy
    obtain ⟨w, hw, rfl⟩ := h2 hy
    have := h3 (mem_image_of_mem _ hy)
    rw [ig_left hφ (hDH hw)] at this
    exact mem_image_of_mem _ this
  · exact (isPreconnected_connectedComponentIn.image _
      (hφ.1.continuousOn.mono (h1.trans hDH))).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hx)) (image_mono h1)

/-- The reading of the layer of an open set. -/
theorem LC_mk {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ H) {m : ℂ → ℝ} {a b c v : ℝ}
    (hv : ∀ z ∈ D, m z = -a ∨ m z = b) (hc : ContinuousOn m D) {s t : ℕ → ℂ} (hs : ∀ i, s i ∈ H)
    (hst : ∀ i, φ (s i) = t i) : LC U t (c + v) (mkL U φ c D m) = Cd s v D m := by
  have key : ∀ i n, t i ∈ points (cell U (mkL U φ c D m) n) → s i ∈ D ∧
      points (cell U (mkL U φ c D m) n) = φ '' connectedComponentIn D (s i) ∧
      (mkL U φ c D m).label n = c + m (s i) := fun i n hn => by
    have hi := P202.index_of_mem hn
    have h1 : t i ∈ φ '' D := by
      rw [← mkL_off hφ hD hDH (m := m) (c := c)]
      rw [P202.points_cell hi] at hn; exact connectedComponentIn_subset _ _ hn
    have h2 : s i ∈ D := by
      obtain ⟨y, hy, e⟩ := h1
      rw [← hst i] at e
      rwa [← hφ.2.injOn (hDH hy) (hs i) e]
    refine ⟨h2, ?_, ?_⟩
    · rw [← cc_image hφ hDH h2, hst i]
      rw [P202.points_cell hi, mkL_off hφ hD hDH] at hn ⊢
      exact connectedComponentIn_eq hn
    · rw [← mkL_mean hφ hD hDH hv hc h2, hst i, P202.layerMean_of_mem hn]
  have hex : ∀ i, s i ∈ D → ∃ n, t i ∈ points (cell U (mkL U φ c D m) n) := fun i hi =>
    P202.exists_cell (by rw [mkL_off hφ hD hDH, ← hst i]; exact mem_image_of_mem _ hi)
  refine Prod.ext (funext fun i => funext fun j => propext ⟨?_, ?_⟩) (funext fun i => propext ⟨?_, ?_⟩)
  · rintro ⟨n, h1, h2⟩
    obtain ⟨h3, h4, -⟩ := key i n h1
    rw [h4, ← hst j] at h2
    obtain ⟨y, hy, e⟩ := h2
    have := hφ.2.injOn (hDH (connectedComponentIn_subset _ _ hy)) (hs j) e
    show s j ∈ connectedComponentIn D (s i)
    rw [← this]; exact hy
  · intro (h : s j ∈ connectedComponentIn D (s i))
    have hi : s i ∈ D := by
      by_contra hn; rw [connectedComponentIn_eq_empty hn] at h; exact h
    obtain ⟨n, hn⟩ := hex i hi
    exact ⟨n, hn, by rw [(key i n hn).2.1, ← hst j]; exact mem_image_of_mem _ h⟩
  · rintro ⟨n, h1, h2⟩
    obtain ⟨h3, -, h4⟩ := key i n h1
    exact ⟨h3, by linarith⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨n, hn⟩ := hex i h1
    exact ⟨n, hn, by rw [(key i n hn).2.2, h2]⟩

variable (hU : BoundedDisk U) {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {a b : ℝ} {D : Ω → Set ℂ} {m : Ω → ℂ → ℝ}
include hU

/-- The law of the reading in terms of a two-valued map. -/
theorem read_law (hR : Rgn P a b D m) (ha : 0 < a) (hb : 0 < b) (hab : 2 * heightGap ≤ a + b)
    {c v : ℝ} {F : Fld U → Layer} (hF : TwoValuedMap U c a b F) {s t : ℕ → ℂ} (hs : ∀ i, s i ∈ H)
    (hst : ∀ i, φ (s i) = t i) {S : Set Reading} (hS : MeasurableSet S) :
    P {ω | Cd s v (D ω) (m ω) ∈ S} = gffLaw U (fun _ => c) {h | LC U t (c + v) (F h) ∈ S} := by
  obtain ⟨N, hN, hC⟩ := hR.coupling hφ hU c
  have i1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have i2 : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  have hL := hR.measL hφ c
  have hf : Measurable fun q : Ω × HField => (fU hφ c q.2, mkL U φ c (D q.1) (m q.1)) :=
    ((measurable_fU hφ c).comp measurable_snd).prodMk (hL.comp measurable_fst)
  have h1 := unique U hU c a b ha hb hab F hF _ hC
  have hm := meas_LC U t (c + v)
  have e1 : P {ω | Cd s v (D ω) (m ω) ∈ S} = ((P ⊗ₘ N).map fun q => (fU hφ c q.2, mkL U φ c (D q.1) (m q.1)))
      {x | LC U t (c + v) x.2 ∈ S} := by
    have hE : MeasurableSet {x : Fld U × Layer | LC U t (c + v) x.2 ∈ S} := measurable_snd (hm hS)
    rw [Measure.map_apply hf hE]
    have h2 : (P ⊗ₘ N).map Prod.fst = P := Measure.fst_compProd P N
    have h3 : MeasurableSet {ω | LC U t (c + v) (mkL U φ c (D ω) (m ω)) ∈ S} := hL (hm hS)
    have h4 : {ω | Cd s v (D ω) (m ω) ∈ S} = {ω | LC U t (c + v) (mkL U φ c (D ω) (m ω)) ∈ S} := by
      ext ω
      rw [mem_ofPred_eq, mem_ofPred_eq,
        LC_mk hφ (hR.op ω) (hR.sub ω) (hR.two ω) (hR.lc ω) hs hst]
    rw [h4]
    conv_lhs => rw [← h2]
    rw [Measure.map_apply measurable_fst h3]; rfl
  have e2 : gffLaw U (fun _ => c) {h | LC U t (c + v) (F h) ∈ S} =
      ((P ⊗ₘ N).map fun q => (fU hφ c q.2, mkL U φ c (D q.1) (m q.1)))
        {x | LC U t (c + v) (F x.1) ∈ S} := by
    conv_lhs => rw [← hC.2.1]
    have hE : MeasurableSet {h : Fld U | LC U t (c + v) (F h) ∈ S} := hF.1 (hm hS)
    rw [Measure.map_apply measurable_fst hE]; rfl
  rw [e1, e2]
  refine measure_congr ?_
  filter_upwards [h1] with x hx
  exact propext (by
    show LC U t (c + v) x.2 ∈ S ↔ LC U t (c + v) (F x.1) ∈ S
    rw [LC_congr hx.1 hx.2])

/-- **Two random open sets with the same two values have readings with the same law**, also in two
different charts of the domain. -/
theorem read_same {φ' : ℂ → ℂ} (hφ' : IsConformalBijection φ' (points hWin) (points U))
    (hR : Rgn P a b D m) {Ω' : Type} [MeasurableSpace Ω'] [StandardBorelSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {D' : Ω' → Set ℂ} {m' : Ω' → ℂ → ℝ} (hR' : Rgn P' a b D' m')
    (ha : 0 < a) (hb : 0 < b) (hab : 2 * heightGap ≤ a + b) {v : ℝ} {s s' : ℕ → ℂ} (hs : ∀ i, s i ∈ H)
    (hs' : ∀ i, s' i ∈ H) (hst : ∀ i, φ (s i) = φ' (s' i)) {S : Set Reading} (hS : MeasurableSet S) :
    P {ω | Cd s v (D ω) (m ω) ∈ S} = P' {ω | Cd s' v (D' ω) (m' ω) ∈ S} := by
  obtain ⟨F, hF⟩ := hR.exists_map hφ hU ha hb 0
  rw [read_law hφ hU hR ha hb hab hF hs (t := fun i => φ (s i)) (fun _ => rfl) hS,
    read_law hφ' hU hR' ha hb hab hF hs' (t := fun i => φ (s i)) (fun i => (hst i).symm) hS]

end
end CriticalFK.P201
