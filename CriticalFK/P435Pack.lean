import CriticalFK.P435First

/-! P435, second cut, part 13: the test functions of a pair of chains: products of readings, cut off by windows. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open MoT.S05M5 (Occ ob)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P435

/-- A window: a bounded continuous function which lives between two positive lengths. -/
structure Win where
  fn : ℝ≥0∞ → ℝ≥0∞
  cont : Continuous fn
  lo : ℝ
  hi : ℝ
  lo_pos : 0 < lo
  sup : ℝ≥0
  le : ∀ x, fn x ≤ sup
  out : ∀ x, x ∉ Icc (ENNReal.ofReal lo) (ENNReal.ofReal hi) → fn x = 0

/-- The product of the readings `xs`, each at most `hi`, with the window at `x`. -/
def pk (w : Win) (x : ℝ≥0∞) (xs : List ℝ≥0∞) : ℝ≥0∞ := w.fn x * (xs.map fun y => min y (ENNReal.ofReal w.hi)).prod

theorem prod_cap (b : ℝ≥0∞) (xs : List ℝ≥0∞) : (xs.map fun y => min y b).prod ≤ b ^ xs.length := by
  induction xs with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']; exact mul_le_mul' (min_le_right _ _) ih

/-- The bound. -/
def pb (w : Win) (n : ℕ) : ℝ≥0∞ := w.sup * ENNReal.ofReal w.hi ^ n

theorem pb_ne (w : Win) (n : ℕ) : pb w n ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

theorem pk_le (w : Win) (x : ℝ≥0∞) (xs : List ℝ≥0∞) : pk w x xs ≤ pb w xs.length := mul_le_mul' (w.le x) (prod_cap _ xs)

theorem pk_out (w : Win) {x : ℝ≥0∞} (xs : List ℝ≥0∞) (h : x ∉ Icc (ENNReal.ofReal w.lo) (ENNReal.ofReal w.hi)) : pk w x xs = 0 := by
  unfold pk; rw [w.out x h, zero_mul]

theorem prod_tendsto {ι κ : Type} {F : Filter ι} {b : ℝ≥0∞} (hb : b ≠ ⊤) (Ls : List κ) {a : ι → κ → ℝ≥0∞} {a₀ : κ → ℝ≥0∞}
    (h : ∀ i ∈ Ls, Tendsto (fun n => a n i) F (𝓝 (a₀ i))) :
    Tendsto (fun n => ((Ls.map (a n)).map fun y => min y b).prod) F (𝓝 ((Ls.map a₀).map fun y => min y b).prod) := by
  induction Ls with
  | nil => exact tendsto_const_nhds
  | cons c l ih =>
    simp only [List.map_cons, List.prod_cons]
    have h1 := (h c List.mem_cons_self).min (tendsto_const_nhds (x := b))
    have h2 := ih fun i hi => h i (List.mem_cons_of_mem c hi)
    refine ENNReal.Tendsto.mul h1 (Or.inr (ne_top_of_le_ne_top (ENNReal.pow_ne_top hb) (prod_cap b _))) h2 (Or.inr ?_)
    exact ne_top_of_le_ne_top hb (min_le_right _ _)

theorem pk_tendsto {ι κ : Type} {F : Filter ι} (w : Win) (Ls : List κ) {x : ι → ℝ≥0∞} {x₀ : ℝ≥0∞} (hx : Tendsto x F (𝓝 x₀)) {a : ι → κ → ℝ≥0∞}
    {a₀ : κ → ℝ≥0∞} (h : ∀ i ∈ Ls, Tendsto (fun n => a n i) F (𝓝 (a₀ i))) :
    Tendsto (fun n => pk w (x n) (Ls.map (a n))) F (𝓝 (pk w x₀ (Ls.map a₀))) :=
  ENNReal.Tendsto.mul ((w.cont.tendsto x₀).comp hx) (Or.inr (ne_top_of_le_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (prod_cap _ _)))
    (prod_tendsto ENNReal.ofReal_ne_top Ls h) (Or.inr (ne_top_of_le_ne_top ENNReal.coe_ne_top (w.le _)))

theorem measurable_pk {X κ : Type} [MeasurableSpace X] (w : Win) (Ls : List κ) {x : X → ℝ≥0∞} (hx : Measurable x) {a : X → κ → ℝ≥0∞}
    (h : ∀ i ∈ Ls, Measurable fun y => a y i) : Measurable fun y => pk w (x y) (Ls.map (a y)) := by
  refine (w.cont.measurable.comp hx).mul ?_
  induction Ls with
  | nil => simp
  | cons c l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact ((h c List.mem_cons_self).min measurable_const).mul (ih fun i hi => h i (List.mem_cons_of_mem c hi))

/-! ## Readings of a chain -/

/-- A test. -/
abbrev Tst : Type := {Θ : HField → ℝ≥0∞ // Ct Θ}
def one : Tst := ⟨fun _ => 1, ct_one⟩

/-- First bead by area. -/
def aa (Θ : Tst) : Chain (Bead 2) → ℝ≥0∞ := fst (cls (wr Θ.1))
/-- All beads by the length on the bank `s`. -/
def bb (s : Side) (q : ℕ × Tst) : Chain (Bead 2) → ℝ≥0∞ := run (cls (et s)) q.1 (cls (bt s q.1 q.2.1))

theorem measurable_aa (Θ : Tst) : Measurable (aa Θ) := measurable_fst' (measurable_cls (measurable_wr Θ.2.meas))
theorem measurable_bb (s : Side) (q : ℕ × Tst) : Measurable (bb s q) :=
  measurable_run (measurable_cls (measurable_et s)) q.1 (measurable_cls (measurable_bt s q.1 q.2.2.meas))

theorem aa_plain (Θ : Tst) {r : RawChain HField} (h : ∀ i : Occ r, Af (ob r i)) : aa Θ (plainBeads 2 r) = rawFst (wr Θ.1) r :=
  fst_plain fun i => (h i).cls_wr Θ.2.meas

theorem bb_plain (s : Side) (q : ℕ × Tst) {r : RawChain HField} (h : ∀ i : Occ r, Ry s (ob r i)) :
    bb s q (plainBeads 2 r) = rawRun (et s) q.1 (bt s q.1 q.2.1) r := run_plain q.1 (fun i => (h i).cls_et) fun i => (h i).cls_bt q.1 q.2.2.meas

/-- **The test on the left** and **the test on the right**. -/
def lf (w : Win) (Ls : List Tst) (x : Chain (Bead 2)) : ℝ≥0∞ := pk w (aa one x) (Ls.map fun Θ => aa Θ x)
def rt (w : Win) (Rs : List (ℕ × Tst)) (x : Chain (Bead 2)) : ℝ≥0∞ := pk w (bb .right (0, one) x) (Rs.map fun q => bb .right q x)
def lb (w : Win) (Rs : List (ℕ × Tst)) (x : Chain (Bead 2)) : ℝ≥0∞ := pk w (bb .left (0, one) x) (Rs.map fun q => bb .left q x)

theorem measurable_lf (w : Win) (Ls : List Tst) : Measurable (lf w Ls) := measurable_pk w Ls (measurable_aa one) fun Θ _ => measurable_aa Θ
theorem measurable_rt (w : Win) (Rs : List (ℕ × Tst)) : Measurable (rt w Rs) := measurable_pk w Rs (measurable_bb .right _) fun q _ => measurable_bb .right q

theorem lf_le (w : Win) (Ls : List Tst) (x : Chain (Bead 2)) : lf w Ls x ≤ pb w Ls.length := by
  have := pk_le w (aa one x) (Ls.map fun Θ => aa Θ x); rwa [List.length_map] at this
theorem rt_le (w : Win) (Rs : List (ℕ × Tst)) (x : Chain (Bead 2)) : rt w Rs x ≤ pb w Rs.length := by
  have := pk_le w (bb .right (0, one) x) (Rs.map fun q => bb .right q x); rwa [List.length_map] at this

theorem bt_one (s : Side) : bt s 0 (fun _ => 1) = et s := by funext g; simp [bt, et]

/-- The total length as a reading. -/
theorem bb_total (s : Side) {r : RawChain HField} (h : ∀ i : Occ r, Ry s (ob r i)) :
    bb s (0, one) (plainBeads 2 r) = ∑' n, S05M5.len (et s) r n := by
  rw [bb_plain s _ h]
  show rawRun (et s) 0 (bt s 0 fun _ => 1) r = _
  rw [bt_one]; simp [rawRun]

end CriticalFK.P435
