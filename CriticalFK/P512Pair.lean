import CriticalFK.P512Two
import CriticalFK.P576Typical

/-! P512: given all letters near the base on both sides, positions and windows of both sides
avoid a neighbourhood of each compact null set of the reference. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P512
open S08 P574 P576

/-- Position and cut window of one side. -/
def side (j κ : ℕ) (r : ℝ) (x : ℕ → RawMove) : Half :=
  (startPos j r x, cut κ (win r (perAt r) (lowAt j r) x))

lemma measurable_startPos (j : ℕ) (r : ℝ) : Measurable (startPos j r) :=
  measurable_pi_iff.mpr fun i => ((measurable_of_countable fun z : ℤ => (z:ℝ)).comp
    (measurable_walk _ i)).div_const _

lemma measurable_side (j κ : ℕ) (r : ℝ) : Measurable (side j κ r) :=
  (measurable_startPos j r).prodMk (measurable_cutWin κ _ _)

abbrev sideRef (κ : ℕ) (r : ℝ) : Measure Half := (volume : Measure Plane).prod (winLaw κ r)

lemma side_le (j κ : ℕ) {C r : ℝ} (hr : 0 < r) (hP : 0 < perAt r) (hC : 0 ≤ C)
    (hm : ∀ z : Fin 2 → ℤ, raw {y | ∀ a, walk y (lowAt j r - lowAt (2*j+1) r) a = z a} ≤
      ENNReal.ofReal (C / (perAt r)^2))
    {W D : Set Half} (hW : IsOpen W) (hD : MeasurableSet D)
    (h : ∀ (x y : Plane) (w : VectorPath), (y,w) ∈ W → (∀ a, |x a - y a| ≤ 1/perAt r) → (x,w) ∈ D)
    (b : List RawMove) (hb : b.length = lowAt (2*j+1) r) :
    raw {y | side j κ r (splice b y) ∈ W} ≤ ENNReal.ofReal C * sideRef κ r D :=
  (raw_pair_le j κ hr hC hm W hW b hb).trans
    (mul_le_mul_right (lattice_sum (winLaw κ r) hP W D hD h) _)

lemma two_le (j κ : ℕ) {C r : ℝ} (hr : 0 < r) (hP : 0 < perAt r) (hC : 0 ≤ C)
    (hm : ∀ z : Fin 2 → ℤ, raw {y | ∀ a, walk y (lowAt j r - lowAt (2*j+1) r) a = z a} ≤
      ENNReal.ofReal (C / (perAt r)^2))
    {W D₁ D₂ : Set (Half × Half)} (hW : IsOpen W) (hD₁ : IsOpen D₁) (hD₂ : MeasurableSet D₂)
    (h₁ : ∀ (x y : Plane) (w : VectorPath) (q : Half), ((y,w),q) ∈ W →
      (∀ a, |x a - y a| ≤ 1/perAt r) → ((x,w),q) ∈ D₁)
    (h₂ : ∀ (x y : Plane) (w : VectorPath) (q : Half), (q,(y,w)) ∈ D₁ →
      (∀ a, |x a - y a| ≤ 1/perAt r) → (q,(x,w)) ∈ D₂)
    (b b' : List RawMove) (hb : b.length = lowAt (2*j+1) r) (hb' : b'.length = lowAt (2*j+1) r) :
    (raw.prod raw) {q | (side j κ r (splice b q.1), side j κ r (splice b' q.2)) ∈ W} ≤
      ENNReal.ofReal C * (ENNReal.ofReal C * ((sideRef κ r).prod (sideRef κ r)) D₂) := by
  set G : List RawMove → (ℕ → RawMove) → Half := fun b y => side j κ r (splice b y)
  have hG : ∀ b, Measurable (G b) := fun b => (measurable_side j κ r).comp (measurable_splice b)
  have m1 : MeasurableSet {q : (ℕ → RawMove) × (ℕ → RawMove) | (G b q.1, G b' q.2) ∈ W} :=
    (((hG b).comp measurable_fst).prodMk ((hG b').comp measurable_snd)) hW.measurableSet
  have m2 : MeasurableSet {q : Half × (ℕ → RawMove) | (q.1, G b' q.2) ∈ D₁} :=
    (measurable_fst.prodMk ((hG b').comp measurable_snd)) hD₁.measurableSet
  calc (raw.prod raw) {q | (G b q.1, G b' q.2) ∈ W}
      = ∫⁻ y', raw {y | (G b y, G b' y') ∈ W} ∂raw := Measure.prod_apply_symm m1
    _ ≤ ∫⁻ y', ENNReal.ofReal C * sideRef κ r {q | (q, G b' y') ∈ D₁} ∂raw :=
        lintegral_mono fun y' => side_le j κ hr hP hC hm
          (hW.preimage (by fun_prop : Continuous fun q : Half => (q, G b' y')))
          (hD₁.preimage (by fun_prop : Continuous fun q : Half => (q, G b' y'))).measurableSet
          (fun x y w hw hxy => h₁ x y w _ hw hxy) b hb
    _ = ENNReal.ofReal C * ∫⁻ q, raw {y' | (q, G b' y') ∈ D₁} ∂(sideRef κ r) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        exact (Measure.prod_apply_symm m2).symm.trans (Measure.prod_apply m2)
    _ ≤ ENNReal.ofReal C * ∫⁻ q, ENNReal.ofReal C * sideRef κ r {q' | (q,q') ∈ D₂} ∂(sideRef κ r) :=
        mul_le_mul_right (lintegral_mono fun q => side_le j κ hr hP hC hm
          (hD₁.preimage (by fun_prop : Continuous fun q' : Half => (q, q')))
          (measurable_prodMk_left hD₂) (fun x y w hw hxy => h₂ x y w _ hw hxy) b' hb') _
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Measure.prod_apply hD₂]
        rfl

lemma exists_thick_two {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {K : Set ((Plane × X) × (Plane × X))} (hK : IsCompact K)
    (h0 : (((volume : Measure Plane).prod μ).prod ((volume : Measure Plane).prod μ)) K = 0)
    {β : ℝ≥0∞} (hβ : 0 < β) :
    ∃ (W D₁ D₂ : Set ((Plane × X) × (Plane × X))) (B : Set (Plane × Plane)) (δ : ℝ),
      IsOpen W ∧ K ⊆ W ∧ IsOpen D₁ ∧ IsClosed D₂ ∧ MeasurableSet B ∧ volume B ≠ ∞ ∧
      (∀ q ∈ D₂, (q.1.1,q.2.1) ∈ B) ∧
      (((volume : Measure Plane).prod μ).prod ((volume : Measure Plane).prod μ)) D₂ < β ∧ 0 < δ ∧
      (∀ (x y : Plane) (w : X) (q : Plane × X), ((y,w),q) ∈ W → (∀ a, |x a - y a| ≤ δ) →
        ((x,w),q) ∈ D₁) ∧
      (∀ (x y : Plane) (w : X) (q : Plane × X), (q,(y,w)) ∈ D₁ → (∀ a, |x a - y a| ≤ δ) →
        (q,(x,w)) ∈ D₂) := by
  set ν := ((volume : Measure Plane).prod μ).prod ((volume : Measure Plane).prod μ)
  have hc : Continuous fun q : (Plane × X) × (Plane × X) => ((q.1.1,q.2.1) : Plane × Plane) := by
    fun_prop
  obtain ⟨M,hM⟩ := (hK.image hc).isBounded.subset_closedBall 0
  set B : Set (Plane × Plane) := Metric.closedBall 0 (M+1)
  have hbox : ∀ δ : ℝ, δ < 1 → ∀ q ∈ Metric.cthickening δ K, (q.1.1,q.2.1) ∈ B := by
    intro δ hδ q hq
    have h1 : q ∈ Metric.thickening 1 K := Metric.cthickening_subset_thickening' one_pos hδ K hq
    obtain ⟨q',hq',hd⟩ := Metric.mem_thickening_iff.mp h1
    have h2 : dist ((q'.1.1,q'.2.1) : Plane × Plane) 0 ≤ M :=
      Metric.mem_closedBall.mp (hM ⟨q',hq',rfl⟩)
    have h3 : dist ((q.1.1,q.2.1) : Plane × Plane) (q'.1.1,q'.2.1) ≤ dist q q' := by
      rw [Prod.dist_eq, Prod.dist_eq (x := q)]
      exact max_le_max (le_max_left _ _) (le_max_left _ _)
    exact Metric.mem_closedBall.mpr ((dist_triangle _ (q'.1.1,q'.2.1) _).trans (by linarith))
  have hBc : IsCompact B := isCompact_closedBall _ _
  have hBv : volume B ≠ ∞ := hBc.measure_lt_top.ne
  have hfin : ν (Metric.cthickening (1/2) K) ≠ ∞ := by
    have hB1 : IsCompact (Prod.fst '' B) := hBc.image continuous_fst
    have hB2 : IsCompact (Prod.snd '' B) := hBc.image continuous_snd
    refine ne_top_of_le_ne_top (b := ν (((Prod.fst '' B : Set Plane) ×ˢ (univ : Set X)) ×ˢ
      ((Prod.snd '' B : Set Plane) ×ˢ (univ : Set X)))) ?_
      (measure_mono fun q hq => ⟨⟨⟨_,hbox _ (by norm_num) q hq,rfl⟩,mem_univ _⟩,
        ⟨⟨_,hbox _ (by norm_num) q hq,rfl⟩,mem_univ _⟩⟩)
    rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, mul_one]
    exact ENNReal.mul_ne_top hB1.measure_lt_top.ne hB2.measure_lt_top.ne
  have hlim := tendsto_measure_cthickening_of_isClosed (μ := ν)
    ⟨1/2,by norm_num,hfin⟩ hK.isClosed
  rw [h0] at hlim
  have hev := (hlim.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).eventually (gt_mem_nhds hβ)
  obtain ⟨δ,hδm,hδ0,hδ1⟩ := (hev.and (Ioo_mem_nhdsGT (one_pos (α := ℝ)))).exists
  have hstep : ∀ (x y : Plane), (∀ a, |x a - y a| ≤ δ/4) → dist x y ≤ δ/4 := fun x y hxy =>
    (dist_pi_le_iff (by linarith)).mpr fun a => by rw [Real.dist_eq]; exact hxy a
  refine ⟨Metric.thickening (δ/4) K, Metric.thickening (δ/2+δ/8) K, Metric.cthickening δ K, B, δ/4,
    Metric.isOpen_thickening, Metric.self_subset_thickening (by linarith) K,
    Metric.isOpen_thickening, Metric.isClosed_cthickening,
    Metric.isClosed_closedBall.measurableSet, hBv, hbox δ hδ1, hδm, by linarith, ?_, ?_⟩
  · intro x y w q hw hxy
    obtain ⟨q',hq,hd⟩ := Metric.mem_thickening_iff.mp hw
    refine Metric.mem_thickening_iff.mpr ⟨q',hq,?_⟩
    have h5 : dist (((x,w),q) : (Plane × X) × (Plane × X)) ((y,w),q) ≤ δ/4 := by
      have h6 : dist (((x,w),q) : (Plane × X) × (Plane × X)) ((y,w),q) = dist x y := by
        simp only [Prod.dist_eq, dist_self, dist_nonneg, max_eq_left]
      exact h6.trans_le (hstep x y hxy)
    have := dist_triangle (((x,w),q) : (Plane × X) × (Plane × X)) ((y,w),q) q'
    linarith
  · intro x y w q hw hxy
    obtain ⟨q',hq,hd⟩ := Metric.mem_thickening_iff.mp hw
    refine Metric.thickening_subset_cthickening _ _ (Metric.mem_thickening_iff.mpr ⟨q',hq,?_⟩)
    have h5 : dist ((q,(x,w)) : (Plane × X) × (Plane × X)) (q,(y,w)) ≤ δ/4 := by
      have h6 : dist ((q,(x,w)) : (Plane × X) × (Plane × X)) (q,(y,w)) = dist x y := by
        simp only [Prod.dist_eq, dist_self, dist_nonneg, max_eq_left, max_eq_right]
      exact h6.trans_le (hstep x y hxy)
    have := dist_triangle ((q,(x,w)) : (Plane × X) × (Plane × X)) (q,(y,w)) q'
    linarith

/-- The event that the pair of sides lies in `W`. -/
def hit (j κ : ℕ) (r : ℝ) (W : Set (Half × Half)) : Set (ℕ → RawMove) :=
  both {q | (side j κ r q.1, side j κ r q.2) ∈ W}

lemma measurable_hit (j κ : ℕ) (r : ℝ) {W : Set (Half × Half)} (hW : MeasurableSet W) :
    MeasurableSet (hit j κ r W) :=
  measurable_both ((((measurable_side j κ r).comp measurable_fst).prodMk
    ((measurable_side j κ r).comp measurable_snd)) hW)

lemma side_dep (j κ : ℕ) {r : ℝ} (hr : 0 < r) {x y : ℕ → RawMove}
    (h : ∀ i < topAt j κ r, x i = y i) : side j κ r x = side j κ r y := by
  refine Prod.ext (funext fun e => ?_) (cut_win_dep r (perAt r) hr _ κ fun l _ hl => h l hl)
  simp only [side, startPos, walk]
  congr 2
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [h l (by have := Finset.mem_range.mp hl; unfold topAt; omega)]

lemma hit_dep (j κ : ℕ) {r : ℝ} (hr : 0 < r) (W : Set (Half × Half)) :
    Dep (Iio (2 * topAt j κ r)) (hit j κ r W) := both_dep fun x x' y y' h h' => by
  simp only [mem_ofPred_eq, side_dep j κ hr h, side_dep j κ hr h']

theorem raw_cond_two (j κ : ℕ) {K : Set (Half × Half)} (hK : IsCompact K)
    (h0 : twoRef κ K = 0) {β : ℝ≥0∞} (hβ : 0 < β) :
    ∃ W : Set (Half × Half), IsOpen W ∧ K ⊆ W ∧ ∃ r₀ : ℝ, ∀ r ≥ r₀,
      CondBound (2 * lowAt (2*j+1) r) (hit j κ r W) β := by
  obtain ⟨C,r₁,hC,hr₁,hm⟩ := walk_mass (j := j)
  set c := ENNReal.ofReal C * ENNReal.ofReal C with hc
  have hct : c ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hβ0 : 0 < β / c := ENNReal.div_pos hβ.ne' hct
  obtain ⟨W,D₁,D₂,B,δ,hW,hKW,hD₁,hD₂,hB,hBv,hDB,hDm,hδ0,h₁,h₂⟩ :
      ∃ (W D₁ D₂ : Set (Half × Half)) (B : Set (Plane × Plane)) (δ : ℝ),
      IsOpen W ∧ K ⊆ W ∧ IsOpen D₁ ∧ IsClosed D₂ ∧ MeasurableSet B ∧ volume B ≠ ∞ ∧
      (∀ q ∈ D₂, (q.1.1,q.2.1) ∈ B) ∧ twoRef κ D₂ < β / c ∧ 0 < δ ∧
      (∀ (x y : Plane) (w : VectorPath) (q : Half), ((y,w),q) ∈ W → (∀ a, |x a - y a| ≤ δ) →
        ((x,w),q) ∈ D₁) ∧
      (∀ (x y : Plane) (w : VectorPath) (q : Half), (q,(y,w)) ∈ D₁ → (∀ a, |x a - y a| ≤ δ) →
        (q,(x,w)) ∈ D₂) := by
    let _ : MetricSpace VectorPath := TopologicalSpace.metrizableSpaceMetric VectorPath
    exact exists_thick_two (limLaw κ) hK h0 hβ0
  obtain ⟨r₂,hr₂⟩ := eventually_atTop.mp (closed_bound_two κ hD₂ hB hBv hDB hDm)
  refine ⟨W, hW, hKW, max (max r₁ r₂) (max (Real.exp 8) (1/δ)), fun r hr => ?_⟩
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
  refine both_cond ((((measurable_side j κ r).comp measurable_fst).prodMk
    ((measurable_side j κ r).comp measurable_snd)) hW.measurableSet) fun b b' hb hb' => ?_
  refine (two_le j κ hr0 hP hC.le (hm r e1) hW hD₁ hD₂.measurableSet
    (fun x y w q hw hxy => h₁ x y w q hw fun a => (hxy a).trans hmesh)
    (fun x y w q hw hxy => h₂ x y w q hw fun a => (hxy a).trans hmesh) b b' hb hb').trans ?_
  rw [← mul_assoc, ← hc]
  exact (mul_le_mul_right (hr₂ r e2) c).trans ENNReal.mul_div_le

end CriticalFK.P512
