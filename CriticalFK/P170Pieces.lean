import CriticalFK.P170OccBridge
import CriticalFK.P170TwoPoint

/-! P170: integrals over pairs of bridges, and their images under a conformal chart. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE MoT.Lev MoT.S24N5A
open scoped ENNReal NNReal
namespace CriticalFK.P170

/-- A path with its duration. -/
abbrev Piece : Type := ℝ≥0 × PathC

variable {V V' : Set ℂ} {α : Type*} [MeasurableSpace α]

theorem measurable_brVi (hV : IsOpen V) {Q : α × Piece → ℝ≥0∞} (hQ : Measurable Q) {b : α → ℝ≥0} {z u : α → ℂ}
    (hb : Measurable b) (hz : Measurable z) (hu : Measurable u) :
    Measurable fun q : α × PathC =>
      {p | Stay V p}.indicator (fun p => Q (q.1, p)) (b q.1, br (z q.1) (u q.1) (b q.1) q.2) := by
  have b1 : Measurable fun q : α × PathC => b q.1 := hb.comp measurable_fst
  have m1 : Measurable fun q : α × PathC => (q.1, ((b q.1, br (z q.1) (u q.1) (b q.1) q.2) : Piece)) :=
    measurable_fst.prodMk (b1.prodMk (measurable_br (hz.comp measurable_fst) (hu.comp measurable_fst) b1 measurable_snd))
  have m2 : Measurable ({q : α × Piece | Stay V q.2}.indicator Q) := hQ.indicator (measurable_snd (measurable_stay hV))
  exact m2.comp m1

theorem measurable_brV (hV : IsOpen V) {Q : α × Piece → ℝ≥0∞} (hQ : Measurable Q) {b : α → ℝ≥0} {z u : α → ℂ}
    (hb : Measurable b) (hz : Measurable z) (hu : Measurable u) :
    Measurable fun a => brV V (fun p => Q (a, p)) (b a) (z a) (u a) :=
  (measurable_gdf hb (hu.sub hz)).mul ((measurable_brVi hV hQ hb hz hu).lintegral_prod_right' (ν := wienerC))

theorem brV_congr {H H' : Piece → ℝ≥0∞} {b : ℝ≥0} {z u : ℂ}
    (h : ∀ w, Stay V (b, br z u b w) → H (b, br z u b w) = H' (b, br z u b w)) : brV V H b z u = brV V H' b z u := by
  have e (w : PathC) : {p | Stay V p}.indicator H (b, br z u b w) = {p | Stay V p}.indicator H' (b, br z u b w) := by
    by_cases hs : Stay V (b, br z u b w)
    · rw [indicator_of_mem (show (b, br z u b w) ∈ {p | Stay V p} from hs),
        indicator_of_mem (show (b, br z u b w) ∈ {p | Stay V p} from hs), h w hs]
    · rw [indicator_of_notMem (show (b, br z u b w) ∉ {p | Stay V p} from hs),
        indicator_of_notMem (show (b, br z u b w) ∉ {p | Stay V p} from hs)]
  simp only [brV, e]

theorem brV_start {H : Piece → ℝ≥0∞} {b : ℝ≥0} {z u : ℂ} (hz : z ∉ V) : brV V H b z u = 0 := by
  have e (w : PathC) : {p | Stay V p}.indicator H (b, br z u b w) = 0 := by
    refine indicator_of_notMem (fun hs => hz ?_) _
    have := hs 0 zero_le
    simp only [br_zero] at this; exact this
  simp only [brV, e, lintegral_zero, mul_zero]

theorem brV_end {H : Piece → ℝ≥0∞} {b : ℝ≥0} (hb : 0 < b) {z u : ℂ} (hu : u ∉ V) : brV V H b z u = 0 := by
  have e (w : PathC) : {p | Stay V p}.indicator H (b, br z u b w) = 0 := by
    refine indicator_of_notMem (fun hs => hu ?_) _
    have := hs b le_rfl
    simp only [br_end _ _ hb le_rfl] at this; exact this
  simp only [brV, e, lintegral_zero, mul_zero]

/-- An integral inside the functional may be taken outside. -/
theorem brV_lint (hV : IsOpen V) {ν : Measure α} [SFinite ν] {Q : α × Piece → ℝ≥0∞} (hQ : Measurable Q) (b : ℝ≥0) (z u : ℂ) :
    brV V (fun p => ∫⁻ a, Q (a, p) ∂ν) b z u = ∫⁻ a, brV V (fun p => Q (a, p)) b z u ∂ν := by
  have m1 := measurable_brVi hV hQ (measurable_const (a := b)) (measurable_const (a := z)) (measurable_const (a := u))
  have e (w : PathC) : {p | Stay V p}.indicator (fun p => ∫⁻ a, Q (a, p) ∂ν) (b, br z u b w) =
      ∫⁻ a, {p | Stay V p}.indicator (fun p => Q (a, p)) (b, br z u b w) ∂ν := by
    by_cases hs : (b, br z u b w) ∈ {p | Stay V p}
    · simp only [indicator_of_mem hs]
    · simp only [indicator_of_notMem hs, lintegral_zero]
  have m2 : Measurable fun a => ∫⁻ w, {p | Stay V p}.indicator (fun p => Q (a, p)) (b, br z u b w) ∂wienerC :=
    m1.lintegral_prod_right' (ν := wienerC)
  simp only [brV, e]
  rw [lintegral_const_mul _ m2]
  congr 1
  exact lintegral_lintegral_swap (μ := wienerC) (ν := ν)
    (f := fun w a => {p | Stay V p}.indicator (fun p => Q (a, p)) (b, br z u b w)) (m1.comp measurable_swap).aemeasurable

theorem brV_const_mul (hV : IsOpen V) {H : Piece → ℝ≥0∞} (hH : Measurable H) (k : ℝ≥0∞) (b : ℝ≥0) (z u : ℂ) :
    brV V (fun p => k * H p) b z u = k * brV V H b z u := by
  have m1 : Measurable fun w => {p | Stay V p}.indicator H (b, br z u b w) :=
    (hH.indicator (measurable_stay hV)).comp (measurable_const.prodMk
      (measurable_br measurable_const measurable_const measurable_const measurable_id))
  have e (w : PathC) : {p | Stay V p}.indicator (fun p => k * H p) (b, br z u b w) =
      k * {p | Stay V p}.indicator H (b, br z u b w) := by
    by_cases hs : (b, br z u b w) ∈ {p | Stay V p}
    · simp only [indicator_of_mem hs]
    · simp only [indicator_of_notMem hs, mul_zero]
  have e2 : ∫⁻ w, k * {p | Stay V p}.indicator H (b, br z u b w) ∂wienerC =
    k * ∫⁻ w, {p | Stay V p}.indicator H (b, br z u b w) ∂wienerC := lintegral_const_mul k m1
  simp only [brV, e]
  rw [e2]; ring

/-- The integral over two pieces, the first from `z` to `u` in `V`, the second from `u'` to `z'` in `V'`. -/
def BB (V V' : Set ℂ) (Q : Piece × Piece → ℝ≥0∞) (b c : ℝ≥0) (z u u' z' : ℂ) : ℝ≥0∞ :=
  brV V (fun p => brV V' (fun q => Q (p, q)) c u' z') b z u

/-- The two pieces may be exchanged. -/
theorem BB_swap (hV : IsOpen V) (hV' : IsOpen V') {Q : Piece × Piece → ℝ≥0∞} (hQ : Measurable Q) (b c : ℝ≥0)
    (z u u' z' : ℂ) : BB V V' Q b c z u u' z' = brV V' (fun q => brV V (fun p => Q (p, q)) b z u) c u' z' := by
  have m1 : Measurable fun q : PathC × Piece => {p | Stay V p}.indicator (fun p => Q (p, q.2)) (b, br z u b q.1) := by
    have m2 : Measurable ({q : Piece × Piece | Stay V q.1}.indicator Q) := hQ.indicator (measurable_fst (measurable_stay hV))
    exact m2.comp ((measurable_const.prodMk (measurable_br measurable_const measurable_const measurable_const
      measurable_fst)).prodMk measurable_snd)
  have m3 : Measurable fun q : Piece => ∫⁻ w, {p | Stay V p}.indicator (fun p => Q (p, q)) (b, br z u b w) ∂wienerC :=
    (m1.comp measurable_swap).lintegral_prod_right' (ν := wienerC)
  have e1 := brV_const_mul hV' m3 (gd b (u - z)) c u' z'
  have e2 := brV_lint hV' (ν := wienerC) m1 c u' z'
  have e3 : brV V' (fun q => brV V (fun p => Q (p, q)) b z u) c u' z' =
      gd b (u - z) * ∫⁻ w, brV V' (fun q => {p | Stay V p}.indicator (fun p => Q (p, q)) (b, br z u b w)) c u' z' ∂wienerC := by
    rw [← e2, ← e1]; rfl
  rw [e3, BB]
  conv_lhs => rw [brV]
  congr 1
  refine lintegral_congr fun w => ?_
  by_cases hs : (b, br z u b w) ∈ {p | Stay V p}
  · simp only [indicator_of_mem hs]
  · simp only [indicator_of_notMem hs]
    simp [brV]

theorem measurable_BB (hV : IsOpen V) (hV' : IsOpen V') {Q : Piece × Piece → ℝ≥0∞} (hQ : Measurable Q) {b c : α → ℝ≥0}
    {z u u' z' : α → ℂ} (hb : Measurable b) (hc : Measurable c) (hz : Measurable z) (hu : Measurable u)
    (hu' : Measurable u') (hz' : Measurable z') :
    Measurable fun a => BB V V' Q (b a) (c a) (z a) (u a) (u' a) (z' a) := by
  have m1 : Measurable fun q : (α × Piece) × Piece => Q (q.1.2, q.2) :=
    hQ.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have m2 := measurable_brV (α := α × Piece) hV' m1 (hc.comp measurable_fst) (hu'.comp measurable_fst) (hz'.comp measurable_fst)
  exact measurable_brV hV m2 hb hz hu

/-- Order of integration in four variables. -/
theorem swap_in {f : (ℂ × ℝ) × ℂ × ℝ → ℝ≥0∞} (hf : Measurable f) {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] :
    ∫⁻ z : ℂ, (∫⁻ b, (∫⁻ u : ℂ, (∫⁻ c, f ((z, b), (u, c)) ∂ν)) ∂μ) =
      ∫⁻ b, (∫⁻ u : ℂ, (∫⁻ c, (∫⁻ z : ℂ, f ((z, b), (u, c))) ∂ν)) ∂μ := by
  have m3 : Measurable fun q : ((ℂ × ℝ) × ℂ) × ℝ => f (q.1.1, (q.1.2, q.2)) :=
    hf.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have m2 : Measurable fun q : (ℂ × ℝ) × ℂ => ∫⁻ c, f (q.1, (q.2, c)) ∂ν := m3.lintegral_prod_right' (ν := ν)
  have m1 : Measurable fun q : ℂ × ℝ => ∫⁻ u : ℂ, (∫⁻ c, f (q, (u, c)) ∂ν) := m2.lintegral_prod_right' (ν := volume)
  rw [lintegral_lintegral_swap (f := fun (z : ℂ) b => ∫⁻ u : ℂ, (∫⁻ c, f ((z, b), (u, c)) ∂ν)) m1.aemeasurable]
  refine lintegral_congr fun b => ?_
  rw [lintegral_lintegral_swap (f := fun (z u : ℂ) => ∫⁻ c, f ((z, b), (u, c)) ∂ν)
    (m2.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aemeasurable]
  refine lintegral_congr fun u => ?_
  exact lintegral_lintegral_swap (f := fun (z : ℂ) c => f ((z, b), (u, c)))
    (hf.comp ((measurable_fst.prodMk measurable_const).prodMk (measurable_const.prodMk measurable_snd))).aemeasurable

end CriticalFK.P170
