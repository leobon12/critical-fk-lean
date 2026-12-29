import CriticalFK.P432XSide
import CriticalFK.P432Dil

/-! P432, part 17 (second side): definitions, measurability and invariance under dilations. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open CriticalFK.S41 (len bank chainLen chainBy D1 D3 afterBead beforeBead weldInt moveStart)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P432

variable {G : Set HField}

theorem mite {A : Type} [MeasurableSpace A] {p : A → Prop} [DecidablePred p] (hp : MeasurableSet {x | p x}) {f : A → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun x => if p x then f x else 0 := Measurable.ite hp hf measurable_const
theorem mand {A : Type} [MeasurableSpace A] {p p' : A → Prop} (hp : MeasurableSet {x | p x}) (hp' : MeasurableSet {x | p' x}) :
    MeasurableSet {x | p x ∧ p' x} := hp.inter hp'

theorem mst {A : Type} [MeasurableSpace A] {f : A → HField} {g : A → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => moveStart 2 .right (g a) (f a) :=
  Measurable.comp (g := fun p : HField × ℝ => moveStart 2 .right p.2 p.1) (f := fun a => (f a, g a)) (P430.measurable_moveStart .right) (hf.prodMk hg)

/-- The length `t` of the first trunk side of the bead: `R(h) + R(x₂) - L(y₂)`. -/
def tt (hG : Ok3 G) (h : HField) (x₂ y₂ : Cn) : ℝ := rl .right h + tl hG .right x₂ - tl hG .left y₂

/-- The amount of marks between `a` and `min (a+b) (M t)`. -/
def ll (M : ℝ) (q : ℝ × ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (min (q.1 + q.2.1) (M * q.2.2) - q.1)

theorem measurable_ll (M : ℝ) : Measurable (ll M) := by unfold ll; fun_prop

theorem ll_eq (M a b t : ℝ) : ∫⁻ u : ℝ, (if a < u ∧ u < a + b ∧ u < M * t then 1 else 0) = ll M (a, b, t) := by
  have e : (fun u : ℝ => if a < u ∧ u < a + b ∧ u < M * t then (1 : ℝ≥0∞) else 0) = (Ioo a (min (a + b) (M * t))).indicator 1 := by
    funext u
    by_cases h : a < u ∧ u < a + b ∧ u < M * t
    · rw [ite_eq_left h, indicator_of_mem (show u ∈ Ioo a (min (a + b) (M * t)) from ⟨h.1, lt_min h.2.1 h.2.2⟩)]; rfl
    · rw [ite_eq_right h, indicator_of_notMem fun h' => h ⟨h'.1, lt_min_iff.1 h'.2⟩]
  rw [e, lintegral_indicator_one measurableSet_Ioo, Real.volume_Ioo]
  rfl

/-- The value on the pieces. -/
def Fv (hG : Ok3 G) (F : ℝ × Cn × Cn → ℝ≥0∞) (h : HField) (x₂ y₂ : Cn) : ℝ≥0∞ :=
  if h ∈ G ∧ 0 < tt hG h x₂ y₂ ∧ tt hG h x₂ y₂ < rl .right h then
    F (tt hG h x₂ y₂, jn (moveStart 2 .right (tt hG h x₂ y₂) h, x₂), y₂) else 0

variable {F : ℝ × Cn × Cn → ℝ≥0∞}

theorem measurable_tt (hG : Ok3 G) : Measurable fun q : HField × Cn × Cn => tt hG q.1 q.2.1 q.2.2 :=
  (((measurable_rl .right).comp measurable_fst).add ((measurable_tl hG .right).comp measurable_snd.fst)).sub ((measurable_tl hG .left).comp measurable_snd.snd)

theorem measurable_Fv (hG : Ok3 G) (hF : Measurable F) : Measurable fun q : HField × Cn × Cn => Fv hG F q.1 q.2.1 q.2.2 := by
  have mt := measurable_tt hG
  have m1 : Measurable fun q : HField × Cn × Cn => moveStart 2 .right (tt hG q.1 q.2.1 q.2.2) q.1 :=
    mst measurable_fst mt
  have m2 : Measurable fun q : HField × Cn × Cn => jn (moveStart 2 .right (tt hG q.1 q.2.1 q.2.2) q.1, q.2.1) := measurable_jn.comp (m1.prodMk measurable_snd.fst)
  have m3 : Measurable fun q : HField × Cn × Cn => F (tt hG q.1 q.2.1 q.2.2, jn (moveStart 2 .right (tt hG q.1 q.2.1 q.2.2) q.1, q.2.1), q.2.2) :=
    hF.comp (mt.prodMk (m2.prodMk measurable_snd.snd))
  have m4 : Measurable fun q : HField × Cn × Cn => rl .right q.1 := (measurable_rl .right).comp measurable_fst
  have s1 : MeasurableSet {q : HField × Cn × Cn | q.1 ∈ G} := measurable_fst hG.inv.meas
  exact mite (mand s1 (mand (measurableSet_lt measurable_const mt) (measurableSet_lt mt m4))) m3

theorem mFv (hG : Ok3 G) (hF : Measurable F) {A : Type} [MeasurableSpace A] {f : A → HField} {g g' : A → Cn} (hf : Measurable f) (hg : Measurable g)
    (hg' : Measurable g') : Measurable fun a => Fv hG F (f a) (g a) (g' a) :=
  Measurable.comp (g := fun q : HField × Cn × Cn => Fv hG F q.1 q.2.1 q.2.2) (f := fun a => (f a, g a, g' a)) (measurable_Fv hG hF)
    (hf.prodMk (hg.prodMk hg'))
theorem mtt (hG : Ok3 G) {A : Type} [MeasurableSpace A] {f : A → HField} {g g' : A → Cn} (hf : Measurable f) (hg : Measurable g)
    (hg' : Measurable g') : Measurable fun a => tt hG (f a) (g a) (g' a) :=
  Measurable.comp (g := fun q : HField × Cn × Cn => tt hG q.1 q.2.1 q.2.2) (f := fun a => (f a, g a, g' a)) (measurable_tt hG)
    (hf.prodMk (hg.prodMk hg'))

theorem Fv_dil (hG : Ok3 G) (x₂ y₂ : Cn) {a : ℝ} (ha : 0 < a) (h : HField) : Fv hG F (chg 2 hWin (mulChart (a : ℂ)) h) x₂ y₂ = Fv hG F h x₂ y₂ := by
  have h1 := hG.inv.dil a ha h
  unfold Fv
  by_cases hh : h ∈ G
  · have e : tt hG (chg 2 hWin (mulChart (a : ℂ)) h) x₂ y₂ = tt hG h x₂ y₂ := by unfold tt; rw [rl_dil hG .right hh ha]
    rw [e, rl_dil hG .right hh ha, jn_bead x₂ (start_bead (hG.inv.nice h hh) .right (tt hG h x₂ y₂) ha)]
    simp only [h1]
  · rw [ite_eq_right fun k => hh (h1.1 k.1), ite_eq_right fun k => hh k.1]

/-- The two chosen beads and the mark. -/
def E2 (hG : Ok3 G) (M : ℝ) (F : ℝ × Cn × Cn → ℝ≥0∞) (q : ((HField × Cn) × ℝ) × Cn × HField × Cn) : ℝ≥0∞ :=
  if q.2.2.1 ∈ G then Fv hG F q.1.1.1 q.1.1.2 q.2.2.2 * (if tl hG .right q.2.1 < q.1.2 ∧ q.1.2 < tl hG .right q.2.1 + rl .right q.2.2.1 ∧
    q.1.2 < M * tt hG q.1.1.1 q.1.1.2 q.2.2.2 then 1 else 0) else 0

/-- Integrated over the mark. -/
def E2b (hG : Ok3 G) (M : ℝ) (F : ℝ × Cn × Cn → ℝ≥0∞) (q : (HField × Cn) × Cn × HField × Cn) : ℝ≥0∞ :=
  if q.2.2.1 ∈ G then Fv hG F q.1.1 q.1.2 q.2.2.2 * ll M (tl hG .right q.2.1, rl .right q.2.2.1, tt hG q.1.1 q.1.2 q.2.2.2) else 0

theorem measurable_E2b (hG : Ok3 G) (M : ℝ) (hF : Measurable F) : Measurable (E2b hG M F) := by
  have a1 : Measurable fun q : (HField × Cn) × Cn × HField × Cn => q.1.1 := measurable_fst.fst
  have a2 : Measurable fun q : (HField × Cn) × Cn × HField × Cn => q.1.2 := measurable_fst.snd
  have a3 : Measurable fun q : (HField × Cn) × Cn × HField × Cn => q.2.2.2 := measurable_snd.snd.snd
  have k1 : Measurable fun q : (HField × Cn) × Cn × HField × Cn => Fv hG F q.1.1 q.1.2 q.2.2.2 := mFv hG hF a1 a2 a3
  have k2 : Measurable fun q : (HField × Cn) × Cn × HField × Cn => tt hG q.1.1 q.1.2 q.2.2.2 := mtt hG a1 a2 a3
  have k3 : Measurable fun q : (HField × Cn) × Cn × HField × Cn => q.2.2.1 := measurable_snd.snd.fst
  have k4 : Measurable fun q : (HField × Cn) × Cn × HField × Cn => tl hG .right q.2.1 := (measurable_tl hG .right).comp measurable_snd.fst
  have k5 : Measurable fun q : (HField × Cn) × Cn × HField × Cn => rl .right q.2.2.1 := (measurable_rl .right).comp k3
  have k6 : Measurable fun q : (HField × Cn) × Cn × HField × Cn => ll M (tl hG .right q.2.1, rl .right q.2.2.1, tt hG q.1.1 q.1.2 q.2.2.2) :=
    (measurable_ll M).comp (k4.prodMk (k5.prodMk k2))
  have s1 : MeasurableSet {q : (HField × Cn) × Cn × HField × Cn | q.2.2.1 ∈ G} := k3 hG.inv.meas
  exact mite s1 (k1.mul k6)

theorem measurable_E2 (hG : Ok3 G) (M : ℝ) (hF : Measurable F) : Measurable (E2 hG M F) := by
  have a1 : Measurable fun q : ((HField × Cn) × ℝ) × Cn × HField × Cn => q.1.1.1 := measurable_fst.fst.fst
  have a2 : Measurable fun q : ((HField × Cn) × ℝ) × Cn × HField × Cn => q.1.1.2 := measurable_fst.fst.snd
  have a3 : Measurable fun q : ((HField × Cn) × ℝ) × Cn × HField × Cn => q.2.2.2 := measurable_snd.snd.snd
  have k1 : Measurable fun q : ((HField × Cn) × ℝ) × Cn × HField × Cn => Fv hG F q.1.1.1 q.1.1.2 q.2.2.2 := mFv hG hF a1 a2 a3
  have k2 : Measurable fun q : ((HField × Cn) × ℝ) × Cn × HField × Cn => tt hG q.1.1.1 q.1.1.2 q.2.2.2 := mtt hG a1 a2 a3
  have k3 : Measurable fun q : ((HField × Cn) × ℝ) × Cn × HField × Cn => q.2.2.1 := measurable_snd.snd.fst
  have k4 : Measurable fun q : ((HField × Cn) × ℝ) × Cn × HField × Cn => tl hG .right q.2.1 := (measurable_tl hG .right).comp measurable_snd.fst
  have k5 : Measurable fun q : ((HField × Cn) × ℝ) × Cn × HField × Cn => q.1.2 := measurable_fst.snd
  have k6 : Measurable fun q : ((HField × Cn) × ℝ) × Cn × HField × Cn => tl hG .right q.2.1 + rl .right q.2.2.1 := k4.add ((measurable_rl .right).comp k3)
  have k7 : Measurable fun q : ((HField × Cn) × ℝ) × Cn × HField × Cn => M * tt hG q.1.1.1 q.1.1.2 q.2.2.2 := k2.const_mul M
  have s1 : MeasurableSet {q : ((HField × Cn) × ℝ) × Cn × HField × Cn | q.2.2.1 ∈ G} := k3 hG.inv.meas
  exact mite s1 (k1.mul (mite (mand (measurableSet_lt k4 k5) (mand (measurableSet_lt k5 k6) (measurableSet_lt k5 k7))) measurable_const))

theorem inv_E2b (hG : Ok3 G) (M : ℝ) : DInv (E2b hG M F) := by
  intro y A B a ha h
  have h1 := hG.inv.dil a ha h
  unfold E2b
  by_cases hh : h ∈ G
  · simp only [h1, hh, rl_dil hG .right hh ha]
  · exact (ite_eq_right fun k => hh (h1.1 k)).trans (ite_eq_right hh).symm

theorem inv_E2 (hG : Ok3 G) (M : ℝ) : DInv (E2 hG M F) := by
  intro y A B a ha h
  have h1 := hG.inv.dil a ha h
  unfold E2
  by_cases hh : h ∈ G
  · simp only [h1, hh, rl_dil hG .right hh ha]
  · exact (ite_eq_right fun k => hh (h1.1 k)).trans (ite_eq_right hh).symm

theorem Fv_zero (hG : Ok3 G) {h : HField} (hh : h ∉ G) (x₂ y₂ : Cn) : Fv hG F h x₂ y₂ = 0 := ite_eq_right fun k => hh k.1

theorem E2_dil (hG : Ok3 G) (M : ℝ) (x₂ : Cn) (u : ℝ) (q : Cn × HField × Cn) {a : ℝ} (ha : 0 < a) (h : HField) :
    E2 hG M F (((chg 2 hWin (mulChart (a : ℂ)) h, x₂), u), q) = E2 hG M F (((h, x₂), u), q) := by
  unfold E2
  dsimp only
  rw [Fv_dil hG x₂ q.2.2 ha h]
  by_cases hh : h ∈ G
  · have e : tt hG (chg 2 hWin (mulChart (a : ℂ)) h) x₂ q.2.2 = tt hG h x₂ q.2.2 := by unfold tt; rw [rl_dil hG .right hh ha]
    rw [e]
  · rw [Fv_zero hG hh, zero_mul, zero_mul]

theorem E2b_dil (hG : Ok3 G) (M : ℝ) (x₂ : Cn) (q : Cn × HField × Cn) {a : ℝ} (ha : 0 < a) (h : HField) :
    E2b hG M F ((chg 2 hWin (mulChart (a : ℂ)) h, x₂), q) = E2b hG M F ((h, x₂), q) := by
  unfold E2b
  dsimp only
  rw [Fv_dil hG x₂ q.2.2 ha h]
  by_cases hh : h ∈ G
  · have e : tt hG (chg 2 hWin (mulChart (a : ℂ)) h) x₂ q.2.2 = tt hG h x₂ q.2.2 := by unfold tt; rw [rl_dil hG .right hh ha]
    rw [e]
  · rw [Fv_zero hG hh, zero_mul, zero_mul]

theorem E2_int (hG : Ok3 G) (M : ℝ) (y : HField × Cn) (q : Cn × HField × Cn) : ∫⁻ u : ℝ, E2 hG M F ((y, u), q) = E2b hG M F (y, q) := by
  unfold E2 E2b
  by_cases hh : q.2.1 ∈ G
  · simp only [hh, if_true]
    rw [← ll_eq, lintegral_const_mul]
    exact Measurable.ite (measurableSet_Ioi.inter (measurableSet_Iio.inter measurableSet_Iio)) measurable_const measurable_const
  · simp only [hh, if_false, lintegral_zero]

/-- The function of the two lists and the mark. -/
def E1 (hG : Ok3 G) (M : ℝ) (F : ℝ × Cn × Cn → ℝ≥0∞) (q : (Cn × ℝ) × Cn × HField × Cn) : ℝ≥0∞ := pal (E2 hG M F) (((q.2.2.1, q.2.2.2), q.1.2), q.1.1)
def E1b (hG : Ok3 G) (M : ℝ) (F : ℝ × Cn × Cn → ℝ≥0∞) (q : Cn × Cn × HField × Cn) : ℝ≥0∞ := pal (E2b hG M F) ((q.2.2.1, q.2.2.2), q.1)

theorem measurable_E1 (hG : Ok3 G) (M : ℝ) (hF : Measurable F) : Measurable (E1 hG M F) :=
  (measurable_pal (measurable_E2 hG M hF)).comp (((measurable_snd.snd.fst.prodMk measurable_snd.snd.snd).prodMk measurable_fst.snd).prodMk measurable_fst.fst)
theorem measurable_E1b (hG : Ok3 G) (M : ℝ) (hF : Measurable F) : Measurable (E1b hG M F) :=
  (measurable_pal (measurable_E2b hG M hF)).comp ((measurable_snd.snd.fst.prodMk measurable_snd.snd.snd).prodMk measurable_fst)

theorem inv_E1 (hG : Ok3 G) (M : ℝ) : DInv (E1 hG M F) := fun y _ B a ha h =>
  tsum_congr fun n => congrArg (fun f => Option.elim (P437.code2 y.1 n) 0 f) (funext fun _ => E2_dil hG M B y.2 _ ha h)
theorem inv_E1b (hG : Ok3 G) (M : ℝ) : DInv (E1b hG M F) := fun y _ B a ha h =>
  tsum_congr fun n => congrArg (fun f => Option.elim (P437.code2 y n) 0 f) (funext fun _ => E2b_dil hG M B _ ha h)

/-- The function of the two lists and the mark, and its integral over the mark. -/
def Uc (hG : Ok3 G) (M : ℝ) (F : ℝ × Cn × Cn → ℝ≥0∞) (q : (Cn × Cn) × ℝ) : ℝ≥0∞ := pal (E1 hG M F) ((q.1.2, q.2), q.1.1)

theorem measurable_Uc (hG : Ok3 G) (M : ℝ) (hF : Measurable F) : Measurable (Uc hG M F) :=
  (measurable_pal (measurable_E1 hG M hF)).comp ((measurable_fst.snd.prodMk measurable_snd).prodMk measurable_fst.fst)

theorem Uc_int (hG : Ok3 G) (M : ℝ) (hF : Measurable F) (x y : Cn) : ∫⁻ u : ℝ, Uc hG M F ((x, y), u) = pal (E1b hG M F) (y, x) := by
  refine (pal_int volume (measurable_E1 hG M hF) y x).trans (pal_congr x fun q => ?_)
  refine (pal_int volume (measurable_E2 hG M hF) (q.2.1, q.2.2) y).trans (pal_congr y fun q' => E2_int hG M _ q')

end CriticalFK.P432
