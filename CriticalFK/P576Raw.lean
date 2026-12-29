import CriticalFK.P576Limit
import CriticalFK.P576Lattice

/-! Given any letters before half of the inner cut, position and window of the raw walk avoid a
neighbourhood of each compact null set of (Lebesgue) × (Cauchy path). -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P576
open S08 P574

/-- Position at the start of window `j`. -/
def startPos (j : ℕ) (r : ℝ) (x : ℕ → RawMove) : Plane :=
  fun a => (walk x (lowAt j r) a : ℝ) / perAt r

/-- The reference for the pair of position and cut window. -/
def pairRef (κ : ℕ) : Measure (Plane × VectorPath) := (volume : Measure Plane).prod (limLaw κ)

lemma closed_bound (κ : ℕ) {D : Set (Plane × VectorPath)} (hD : IsClosed D) {B : Set Plane}
    (hB : MeasurableSet B) (hBv : volume B ≠ ∞) (hDB : ∀ q ∈ D, q.1 ∈ B) {β : ℝ≥0∞}
    (h : pairRef κ D < β) :
    ∀ᶠ r in atTop, ((volume : Measure Plane).prod (winLaw κ r)) D ≤ β := by
  by_contra hc
  obtain ⟨u,hu,hub⟩ := exists_seq_forall_of_frequently (not_eventually.mp hc)
  have hs : ∀ x : Plane, IsClosed (Prod.mk x ⁻¹' D) := fun x => hD.preimage (by fun_prop)
  have h1 : limsup (fun n => ((volume : Measure Plane).prod (winLaw κ (u n))) D) atTop ≤
      pairRef κ D := by
    unfold pairRef
    simp only [Measure.prod_apply hD.measurableSet]
    refine (limsup_lintegral_le (B.indicator 1) (fun n => measurable_measure_prodMk_left
      hD.measurableSet) (fun n => Eventually.of_forall fun x => ?_) ?_).trans
      (lintegral_mono fun x => ?_)
    · by_cases hx : x ∈ B
      · rw [indicator_of_mem hx]; exact prob_le_one
      · have : Prod.mk x ⁻¹' D = ∅ := eq_empty_of_forall_notMem fun w hw => hx (hDB _ hw)
        simp [this]
    · rw [lintegral_indicator_one hB]; exact hBv
    · exact ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
        ((winLaw_tendsto κ).comp hu) (hs x)
  have h2 : β ≤ limsup (fun n => ((volume : Measure Plane).prod (winLaw κ (u n))) D) atTop :=
    le_limsup_of_frequently_le (Frequently.of_forall fun n => (not_le.mp (hub n)).le)
  exact absurd (h2.trans h1) (not_le.mpr h)

lemma walk_splice (b : List RawMove) (y : ℕ → RawMove) (l : ℕ) (a : Fin 2) :
    walk (splice b y) (b.length + l) a =
      walk (splice b fun _ => (.left,0)) b.length a + walk y l a := by
  unfold walk
  rw [Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have h := Finset.mem_range.mp hi
    simp only [splice, h, dite_true]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [splice]

lemma win_splice (r P : ℝ) (b : List RawMove) (y : ℕ → RawMove) (l : ℕ) :
    win r P (b.length + l) (splice b y) = win r P 0 fun i => y (l+i) := by
  rw [win_shift]
  congr 1
  funext i
  have h : ¬ b.length + l + i < b.length := by omega
  simp only [splice, h, dite_false]
  congr 1; omega

/-- The bound with the lattice sum. -/
lemma raw_pair_le (j κ : ℕ) {C r : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hm : ∀ z : Fin 2 → ℤ, raw {y | ∀ a, walk y (lowAt j r - lowAt (2*j+1) r) a = z a} ≤
      ENNReal.ofReal (C / (perAt r)^2))
    (W : Set (Plane × VectorPath)) (hW : IsOpen W) (b : List RawMove)
    (hb : b.length = lowAt (2*j+1) r) :
    raw (splice b ⁻¹' {x | (startPos j r x, cut κ (win r (perAt r) (lowAt j r) x)) ∈ W}) ≤
      ENNReal.ofReal C * (ENNReal.ofReal (1/(perAt r)^2) *
        ∑' z : Fin 2 → ℤ, winLaw κ r {w | ((fun a => (z a : ℝ)/perAt r),w) ∈ W}) := by
  set P := perAt r
  set l := lowAt j r - lowAt (2*j+1) r with hl
  have hlow : lowAt j r = b.length + l := by have := low_mono' j hr.le; omega
  set z₀ : Fin 2 → ℤ := fun a => walk (splice b fun _ => (.left,0)) b.length a
  let Wz : (Fin 2 → ℤ) → Set VectorPath := fun z => {w | ((fun a => (z a : ℝ)/P),w) ∈ W}
  have hWz : ∀ z, MeasurableSet (Wz z) := fun z =>
    (hW.preimage (by fun_prop : Continuous fun w : VectorPath =>
      ((fun a => (z a : ℝ)/P : Plane),w))).measurableSet
  let A : (Fin 2 → ℤ) → Set (ℕ → RawMove) := fun z => {y | ∀ a, walk y l a = z a - z₀ a}
  let E : (Fin 2 → ℤ) → Set (ℕ → RawMove) := fun z =>
    {y | cut κ (win r P l y) ∈ Wz z}
  have hsub : splice b ⁻¹' {x | (startPos j r x, cut κ (win r P (lowAt j r) x)) ∈ W} ⊆
      ⋃ z, A z ∩ E z := by
    intro y hy
    refine mem_iUnion.mpr ⟨fun a => z₀ a + walk y l a, fun a => by ring, ?_⟩
    have hy' : (startPos j r (splice b y), cut κ (win r P (lowAt j r) (splice b y))) ∈ W := hy
    rw [hlow, win_splice, ← win_shift] at hy'
    have : startPos j r (splice b y) = fun a => ((z₀ a + walk y l a : ℤ) : ℝ)/P := by
      funext a
      simp only [startPos, hlow, walk_splice]; rfl
    rw [this] at hy'
    exact hy'
  have hEm : ∀ z, MeasurableSet (E z) := fun z =>
    ((continuous_cut κ).measurable.comp (measurable_win _ _ _)) (hWz z)
  have hAm : ∀ z, MeasurableSet (A z) := fun z => by
    simp only [A, ofPred_forall]
    exact MeasurableSet.iInter fun a => (measurable_walk l a) (measurableSet_singleton _)
  have hE : ∀ z, raw (E z) = winLaw κ r (Wz z) := by
    intro z
    have hm0 : MeasurableSet {y : ℕ → RawMove | cut κ (win r P 0 y) ∈ Wz z} :=
      (measurable_cutWin κ r 0) (hWz z)
    have h1 : raw (E z) = (raw.map fun y i => y (l+i)) {y | cut κ (win r P 0 y) ∈ Wz z} := by
      rw [Measure.map_apply (by fun_prop) hm0]
      congr 1
      ext y
      simp only [E, mem_ofPred_eq, mem_preimage]
      rw [win_shift]
    rw [h1, iid_comp rho (add_right_injective l), winLaw,
      Measure.map_apply (measurable_cutWin κ r 0) (hWz z)]
    rfl
  have hAE : ∀ z, raw (A z ∩ E z) = raw (A z) * raw (E z) := fun z => by
    refine block_mul rho (I := Finset.range l) (J := Finset.Ico l (l + span r κ)) ?_ (hAm z) (hEm z)
      (fun x y h => ?_) (fun x y h => ?_)
    · rw [Finset.disjoint_left]; intro i h1 h2
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
    · refine forall_congr' fun a => ?_
      have : walk x l a = walk y l a := Finset.sum_congr rfl fun i hi => by rw [h i hi]
      rw [this]
    · simp only [E, mem_ofPred_eq]
      rw [cut_win_dep r P hr l κ fun i h1 h2 => h i (Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨h1,h2⟩))]
  calc _ ≤ ∑' z, raw (A z ∩ E z) := (measure_mono hsub).trans (measure_iUnion_le _)
    _ ≤ ∑' z, ENNReal.ofReal (C/P^2) * winLaw κ r (Wz z) := by
        refine ENNReal.tsum_le_tsum fun z => ?_
        rw [hAE, hE]
        exact mul_le_mul_left (hm fun a => z a - z₀ a) _
    _ = _ := by
        rw [ENNReal.tsum_mul_left, ← mul_assoc, ← ENNReal.ofReal_mul hC, mul_one_div]

lemma exists_thick {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {K : Set (Plane × X)}
    (hK : IsCompact K) (h0 : ((volume : Measure Plane).prod μ) K = 0) {β : ℝ≥0∞} (hβ : 0 < β) :
    ∃ (W D : Set (Plane × X)) (B : Set Plane) (δ : ℝ), IsOpen W ∧ K ⊆ W ∧ IsClosed D ∧
      MeasurableSet B ∧ volume B ≠ ∞ ∧ (∀ q ∈ D, q.1 ∈ B) ∧
      ((volume : Measure Plane).prod μ) D < β ∧ 0 < δ ∧
      ∀ (x y : Plane) (w : X), (y,w) ∈ W → (∀ a, |x a - y a| ≤ δ) → (x,w) ∈ D := by
  obtain ⟨M,hM⟩ := (hK.image continuous_fst).isBounded.subset_closedBall 0
  set B : Set Plane := Metric.closedBall 0 (M+1)
  have hbox : ∀ δ : ℝ, δ < 1 → ∀ q ∈ Metric.cthickening δ K, q.1 ∈ B := by
    intro δ hδ q hq
    have h1 : q ∈ Metric.thickening 1 K := Metric.cthickening_subset_thickening' one_pos hδ K hq
    obtain ⟨q',hq',hd⟩ := Metric.mem_thickening_iff.mp h1
    have h2 : dist q'.1 0 ≤ M := Metric.mem_closedBall.mp (hM ⟨q',hq',rfl⟩)
    have h3 : dist q.1 q'.1 ≤ dist q q' := by rw [Prod.dist_eq]; exact le_max_left _ _
    exact Metric.mem_closedBall.mpr ((dist_triangle _ q'.1 _).trans (by linarith))
  have hBv : volume B ≠ ∞ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hfin : ((volume : Measure Plane).prod μ) (Metric.cthickening (1/2) K) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ((volume : Measure Plane).prod μ) (B ×ˢ univ)) ?_
      (measure_mono fun q hq => ⟨hbox _ (by norm_num) q hq,mem_univ _⟩)
    rw [Measure.prod_prod, measure_univ, mul_one]; exact hBv
  have hlim := tendsto_measure_cthickening_of_isClosed (μ := (volume : Measure Plane).prod μ)
    ⟨1/2,by norm_num,hfin⟩ hK.isClosed
  rw [h0] at hlim
  have hev := (hlim.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).eventually (gt_mem_nhds hβ)
  obtain ⟨δ,hδm,hδ0,hδ1⟩ := (hev.and (Ioo_mem_nhdsGT (one_pos (α := ℝ)))).exists
  refine ⟨Metric.thickening (δ/2) K, Metric.cthickening δ K, B, δ/2, Metric.isOpen_thickening,
    Metric.self_subset_thickening (by linarith) K, Metric.isClosed_cthickening,
    Metric.isClosed_closedBall.measurableSet, hBv, hbox δ hδ1, hδm, by linarith, ?_⟩
  intro x y w hw hxy
  obtain ⟨q,hq,hd⟩ := Metric.mem_thickening_iff.mp hw
  refine Metric.thickening_subset_cthickening _ _ (Metric.mem_thickening_iff.mpr ⟨q,hq,?_⟩)
  have h5 : dist ((x,w) : Plane × X) (y,w) ≤ δ/2 := by
    rw [Prod.dist_eq, dist_self]
    refine max_le ((dist_pi_le_iff (by linarith)).mpr fun a => ?_) (by linarith)
    rw [Real.dist_eq]; exact hxy a
  have := dist_triangle ((x,w) : Plane × X) (y,w) q
  linarith

theorem raw_cond (j κ : ℕ) {K : Set (Plane × VectorPath)} (hK : IsCompact K)
    (h0 : pairRef κ K = 0) {β : ℝ≥0∞} (hβ : 0 < β) :
    ∃ W : Set (Plane × VectorPath), IsOpen W ∧ K ⊆ W ∧ ∃ r₀ : ℝ, ∀ r ≥ r₀,
      CondBound (lowAt (2*j+1) r)
        {x | (startPos j r x, cut κ (win r (perAt r) (lowAt j r) x)) ∈ W} β := by
  obtain ⟨C,r₁,hC,hr₁,hm⟩ := walk_mass (j := j)
  set β' := β / ENNReal.ofReal C with hβ'
  have hβ0 : 0 < β' := ENNReal.div_pos hβ.ne' ENNReal.ofReal_ne_top
  obtain ⟨W,D,B,δ,hW,hKW,hD,hB,hBv,hDB,hDm,hδ0,hWD⟩ : ∃ (W D : Set (Plane × VectorPath))
      (B : Set Plane) (δ : ℝ), IsOpen W ∧ K ⊆ W ∧ IsClosed D ∧
      MeasurableSet B ∧ volume B ≠ ∞ ∧ (∀ q ∈ D, q.1 ∈ B) ∧ pairRef κ D < β' ∧ 0 < δ ∧
      ∀ (x y : Plane) (w : VectorPath), (y,w) ∈ W → (∀ a, |x a - y a| ≤ δ) → (x,w) ∈ D := by
    let _ : MetricSpace VectorPath := TopologicalSpace.metrizableSpaceMetric VectorPath
    exact exists_thick (limLaw κ) hK h0 hβ0
  obtain ⟨r₂,hr₂⟩ := eventually_atTop.mp (closed_bound κ hD hB hBv hDB hDm)
  refine ⟨W, hW, hKW, max (max r₁ r₂) (max (Real.exp 8) (1/δ)), fun r hr b hb => ?_⟩
  have e1 : r₁ ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans hr)
  have e2 : r₂ ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans hr)
  have e3 : Real.exp 8 ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have e4 : 1/δ ≤ r := (le_max_right _ _).trans ((le_max_right _ _).trans hr)
  have hr0 : 0 < r := by linarith
  have hrP : r ≤ perAt r := (P393.clock_upper e3).1
  have hP : 0 < perAt r := hr0.trans_le hrP
  have hmesh : 1 / perAt r ≤ δ := by
    rw [div_le_iff₀ hP]
    have := (div_le_iff₀ hδ0).mp e4
    nlinarith
  refine (raw_pair_le j κ hr0 hC.le (hm r e1) W hW b hb).trans ?_
  calc _ ≤ ENNReal.ofReal C * β' := mul_le_mul_right ((lattice_sum (winLaw κ r) hP W D
        hD.measurableSet fun x y w hw hxy => hWD x y w hw fun a => (hxy a).trans hmesh).trans
          (hr₂ r e2)) _
    _ ≤ β := ENNReal.mul_div_le

end CriticalFK.P576
