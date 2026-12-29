import CriticalFK.P286Avg
import MoT.S04C2BA

/-! P286, 6: the comparison of the local time with its approximations. `U u` is the part of a Poisson chain of pairs up to the label `u`, `V u` the
rest, `X` the whole, `ℓ (U u)` the common length. `A T` is a reading at the level `T` which after `ℓ (U u)` depends on the rest only. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open MoT.POIA (nexp nexp_add nexp_le_one measurable_nexp nexp_zero)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P286

variable {Ω D : Type} [MeasurableSpace Ω] [MeasurableSpace D]

structure Walk (P : Measure Ω) (ℓ : D → ℝ≥0∞) (X : Ω → D) (U V : ℝ → Ω → D) : Prop where
  prob : IsProbabilityMeasure P
  mℓ : Measurable ℓ
  mX : Measurable X
  mU : Measurable fun q : ℝ × Ω => U q.1 q.2
  mV : ∀ u, Measurable (V u)
  zero : ∀ᵐ ω ∂P, ℓ (U 0 ω) = 0
  mono : ∀ u u' : ℝ, 0 ≤ u → u ≤ u' → ∀ᵐ ω ∂P, ℓ (U u ω) ≤ ℓ (U u' ω)
  fin : ∀ u : ℝ, 0 ≤ u → ∀ᵐ ω ∂P, ℓ (U u ω) ≠ ⊤
  mark : ∀ u u' : ℝ, 0 ≤ u → u ≤ u' → ∀ (Φ : D × D → ℝ≥0∞) (Ψ : D → ℝ≥0∞), Measurable Φ → Measurable Ψ →
    ∫⁻ ω, Φ (U u ω, U u' ω) * Ψ (V u' ω) ∂P = (∫⁻ ω, Φ (U u ω, U u' ω) ∂P) * ∫⁻ ω, Ψ (X ω) ∂P
  incr : ∀ u u' t : ℝ, 0 ≤ u → u ≤ u' → 0 ≤ t → ∀ Φ : D × D → ℝ≥0∞, Measurable Φ →
    ∫⁻ ω, Φ (U u ω, U u' ω) * nexp (ℓ (U (u' + t) ω)) ∂P =
      (∫⁻ ω, Φ (U u ω, U u' ω) * nexp (ℓ (U u' ω)) ∂P) * ∫⁻ ω, nexp (ℓ (U t ω)) ∂P

/-- The integral of the reading `A` against `e^{-T}`, over `T > s`. -/
def zet (A : ℝ → D → ℝ≥0∞) (s : ℝ) (x : D) : ℝ≥0∞ := ∫⁻ T in Ioi s, ex T * A T x

theorem meas_zet {A : ℝ → D → ℝ≥0∞} (hA : Measurable (Function.uncurry A)) (s : ℝ) : Measurable (zet A s) := by
  have h : Measurable fun q : D × ℝ => ex q.2 * A q.2 q.1 := (meas_ex.comp measurable_snd).mul (hA.comp (measurable_snd.prodMk measurable_fst))
  exact h.lintegral_prod_right'

/-- Shift of the level. -/
theorem zet_shift {A : ℝ → D → ℝ≥0∞} (hA : Measurable (Function.uncurry A)) {x v : D} {y : ℝ≥0∞} (hy : y ≠ ⊤) {s : ℝ} (hs : ENNReal.ofReal s ≤ y)
    (h : ∀ T : ℝ, 0 < T → A (y.toReal + T) x = A T v) : nexp y * zet A 0 v ≤ zet A s x := by
  have hs' : s ≤ y.toReal := by
    rcases le_total 0 s with h0 | h0
    · exact (ENNReal.ofReal_le_iff_le_toReal hy).1 hs
    · exact h0.trans ENNReal.toReal_nonneg
  have m : ∀ z : D, Measurable fun T : ℝ => ex T * A T z := fun z => meas_ex.mul (hA.comp (measurable_id.prodMk measurable_const))
  have e : ∫⁻ T in Ioi y.toReal, ex T * A T x = nexp y * zet A 0 v := by
    have h1 := MoT.S04C2B.map_add_vol 0 y.toReal
    rw [zero_add] at h1
    rw [← h1, lintegral_map (m x) (measurable_add_const _)]
    unfold zet
    rw [← lintegral_const_mul _ (m v)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun T (hT : 0 < T) => ?_
    rw [add_comm T, h T hT, ← mul_assoc]
    congr 1
    unfold ex
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hT.le, nexp_add, ENNReal.ofReal_toReal hy]
  rw [← e]
  exact lintegral_mono_set (Ioi_subset_Ioi hs')

/-- At most one step crosses the level. -/
theorem one_step {y : ℕ → ℝ≥0∞} (hy : ∀ n, y n ≤ y (n + 1)) (S : ℝ≥0∞) : ∑' k, (if y k ≤ S ∧ S < y (k + 1) then (1 : ℝ≥0∞) else 0) ≤ 1 := by
  have hm : Monotone y := monotone_nat_of_le_succ hy
  by_cases H : ∃ k, y k ≤ S ∧ S < y (k + 1)
  · obtain ⟨k, hk⟩ := H
    rw [tsum_eq_single k fun j hj => ite_eq_right fun h => ?_]
    · split_ifs <;> simp
    · rcases lt_or_gt_of_ne hj with h1 | h1
      · exact (h.2.trans_le (hm (Nat.succ_le_of_lt h1))).not_ge hk.1
      · exact (hk.2.trans_le (hm (Nat.succ_le_of_lt h1))).not_ge h.1
  · push Not at H
    rw [ENNReal.tsum_eq_zero.2 fun k => ite_eq_right fun h => (H k h.1).not_gt h.2]
    exact zero_le

variable {P : Measure Ω} {ℓ : D → ℝ≥0∞} {X : Ω → D} {U V : ℝ → Ω → D}

theorem Walk.mUu (w : Walk P ℓ X U V) (u : ℝ) : Measurable (U u) := w.mU.comp (measurable_const.prodMk measurable_id)

/-- The label number `k` of the grid. -/
def gr (ε : ℝ) (k : ℕ) : ℝ := k * ε
theorem gr_nonneg {ε : ℝ} (h : 0 < ε) (k : ℕ) : 0 ≤ gr ε k := by unfold gr; positivity
theorem gr_succ {ε : ℝ} (h : 0 < ε) (k : ℕ) : gr ε k ≤ gr ε (k + 1) := by unfold gr; push_cast; nlinarith

/-- The step in which the length crosses the level `S`, with a function of the part up to the end of this step. -/
def step (ℓ : D → ℝ≥0∞) (S : ℝ≥0∞) (g : D → ℝ≥0∞) (q : D × D) : ℝ≥0∞ := if ℓ q.1 ≤ S ∧ S < ℓ q.2 then g q.2 else 0

theorem meas_step (hℓ : Measurable ℓ) (S : ℝ≥0∞) {g : D → ℝ≥0∞} (hg : Measurable g) : Measurable (step ℓ S g) :=
  Measurable.ite ((measurableSet_le (hℓ.comp measurable_fst) measurable_const).inter (measurableSet_lt measurable_const (hℓ.comp measurable_snd)))
    (hg.comp measurable_snd) measurable_const

/-- `E [g e^{-ℓ}]` at the end of the step which crosses `S`. -/
def crossing (P : Measure Ω) (ℓ : D → ℝ≥0∞) (U : ℝ → Ω → D) (ε : ℝ) (S : ℝ≥0∞) (g : D → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' k, ∫⁻ ω, step ℓ S g (U (gr ε k) ω, U (gr ε (k + 1)) ω) * nexp (ℓ (U (gr ε (k + 1)) ω)) ∂P

/-- **Lower bound of the approximations.** -/
theorem Walk.lower (w : Walk P ℓ X U V) {A : ℝ → D → ℝ≥0∞} (hA : Measurable (Function.uncurry A))
    (hV : ∀ u : ℝ, 0 ≤ u → ∀ᵐ ω ∂P, ∀ T : ℝ, 0 < T → A ((ℓ (U u ω)).toReal + T) (X ω) = A T (V u ω))
    {s : ℝ} {k : D → D} (hk : Measurable k) (hkU : ∀ u : ℝ, 0 ≤ u → ∀ᵐ ω ∂P, ENNReal.ofReal s ≤ ℓ (U u ω) → k (X ω) = k (U u ω))
    {h : D → ℝ≥0∞} (hh : Measurable h) {ε : ℝ} (hε : 0 < ε) :
    crossing P ℓ U ε (ENNReal.ofReal s) (fun x => h (k x)) * ∫⁻ ω, zet A 0 (X ω) ∂P ≤ ∫⁻ ω, h (k (X ω)) * zet A s (X ω) ∂P := by
  set S := ENNReal.ofReal s
  have mz := meas_zet hA 0
  have mzs := meas_zet hA s
  have mst := meas_step w.mℓ S (hh.comp hk)
  unfold crossing
  rw [← ENNReal.tsum_mul_right]
  have h1 : ∀ n, (∫⁻ ω, step ℓ S (fun x => h (k x)) (U (gr ε n) ω, U (gr ε (n + 1)) ω) * nexp (ℓ (U (gr ε (n + 1)) ω)) ∂P) * ∫⁻ ω, zet A 0 (X ω) ∂P ≤
      ∫⁻ ω, (if ℓ (U (gr ε n) ω) ≤ S ∧ S < ℓ (U (gr ε (n + 1)) ω) then 1 else 0) * (h (k (X ω)) * zet A s (X ω)) ∂P := fun n => by
    have h2 := w.mark (gr ε n) (gr ε (n + 1)) (gr_nonneg hε n) (gr_succ hε n)
      (fun q => step ℓ S (fun x => h (k x)) q * nexp (ℓ q.2)) (zet A 0) (mst.mul (measurable_nexp.comp (w.mℓ.comp measurable_snd))) mz
    rw [← h2]
    refine lintegral_mono_ae ?_
    filter_upwards [hV _ (gr_nonneg hε (n + 1)), hkU _ (gr_nonneg hε (n + 1)), w.fin _ (gr_nonneg hε (n + 1))] with ω a1 a2 a3
    unfold step
    dsimp only
    by_cases hc : ℓ (U (gr ε n) ω) ≤ S ∧ S < ℓ (U (gr ε (n + 1)) ω)
    · rw [ite_eq_left hc, ite_eq_left hc, one_mul, ← a2 hc.2.le, mul_assoc]
      exact mul_le_mul_right (zet_shift hA a3 hc.2.le a1) _
    · rw [ite_eq_right hc]; simp
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  have mE : ∀ n : ℕ, Measurable fun ω => (if ℓ (U (gr ε n) ω) ≤ S ∧ S < ℓ (U (gr ε (n + 1)) ω) then (1 : ℝ≥0∞) else 0) := fun n =>
    Measurable.ite ((measurableSet_le (w.mℓ.comp (w.mUu _)) measurable_const).inter (measurableSet_lt measurable_const (w.mℓ.comp (w.mUu _))))
      measurable_const measurable_const
  have mF : Measurable fun ω => h (k (X ω)) * zet A s (X ω) := (hh.comp (hk.comp w.mX)).mul (mzs.comp w.mX)
  rw [← lintegral_tsum (f := fun (n : ℕ) ω => (if ℓ (U (gr ε n) ω) ≤ S ∧ S < ℓ (U (gr ε (n + 1)) ω) then (1 : ℝ≥0∞) else 0) *
    (h (k (X ω)) * zet A s (X ω))) fun n => ((mE n).mul mF).aemeasurable]
  have hm : ∀ᵐ ω ∂P, ∀ n, ℓ (U (gr ε n) ω) ≤ ℓ (U (gr ε (n + 1)) ω) := ae_all_iff.2 fun n => w.mono _ _ (gr_nonneg hε n) (gr_succ hε n)
  refine lintegral_mono_ae (hm.mono fun ω hω => ?_)
  rw [ENNReal.tsum_mul_right]
  exact (mul_le_mul_left (one_step hω S) _).trans (one_mul _).le

/-- The integral of the local time over `ℓ > S`. -/
def beyond (P : Measure Ω) (ℓ : D → ℝ≥0∞) (U : ℝ → Ω → D) (S : ℝ≥0∞) (g : D → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ u in Ioi 0, ∫⁻ ω, (if S < ℓ (U u ω) then g (U u ω) * nexp (ℓ (U u ω)) else 0) ∂P

/-- `E ∫ e^{-ℓ(U u)} du`. -/
def green (P : Measure Ω) (ℓ : D → ℝ≥0∞) (U : ℝ → Ω → D) : ℝ≥0∞ := ∫⁻ t in Ioi 0, ∫⁻ ω, nexp (ℓ (U t ω)) ∂P

/-- **Upper bound of the local time.** -/
theorem Walk.upper (w : Walk P ℓ X U V) {S : ℝ≥0∞} {k : D → D} (hk : Measurable k)
    (hkU : ∀ u : ℝ, 0 ≤ u → ∀ᵐ ω ∂P, S ≤ ℓ (U u ω) → k (X ω) = k (U u ω)) {h : D → ℝ≥0∞} (hh : Measurable h) (h1 : ∀ x, h x ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    beyond P ℓ U S (fun x => h (k x)) ≤ ENNReal.ofReal ε + crossing P ℓ U ε S (fun x => h (k x)) * green P ℓ U := by
  have := w.prob
  set g : D → ℝ≥0∞ := fun x => h (k x) with hg
  have mg : Measurable g := hh.comp hk
  have mst := meas_step w.mℓ S mg
  let E : ℕ → Ω → ℝ≥0∞ := fun n ω => if ℓ (U (gr ε n) ω) ≤ S ∧ S < ℓ (U (gr ε (n + 1)) ω) then 1 else 0
  have mE : ∀ n : ℕ, Measurable (E n) := fun n =>
    Measurable.ite ((measurableSet_le (w.mℓ.comp (w.mUu _)) measurable_const).inter (measurableSet_lt measurable_const (w.mℓ.comp (w.mUu _))))
      measurable_const measurable_const
  let F₁ : ℕ → ℝ → Ω → ℝ≥0∞ := fun n u ω => (Ioc (gr ε n) (gr ε (n + 1))).indicator 1 u * E n ω
  let F₂ : ℕ → ℝ → Ω → ℝ≥0∞ := fun n u ω => (Ioi (gr ε (n + 1))).indicator 1 u *
    (step ℓ S g (U (gr ε n) ω, U (gr ε (n + 1)) ω) * nexp (ℓ (U u ω)))
  have ms : ∀ n, Measurable fun ω => step ℓ S g (U (gr ε n) ω, U (gr ε (n + 1)) ω) := fun n => mst.comp ((w.mUu _).prodMk (w.mUu _))
  have mn : ∀ u, Measurable fun ω => nexp (ℓ (U u ω)) := fun u => measurable_nexp.comp (w.mℓ.comp (w.mUu u))
  have mF₁ : ∀ n u, Measurable (F₁ n u) := fun n u => (mE n).const_mul _
  have mF₂ : ∀ n u, Measurable (F₂ n u) := fun n u => ((ms n).mul (mn u)).const_mul _
  have mono' : ∀ᵐ ω ∂P, ∀ n, ℓ (U (gr ε n) ω) ≤ ℓ (U (gr ε (n + 1)) ω) := ae_all_iff.2 fun n => w.mono _ _ (gr_nonneg hε n) (gr_succ hε n)
  have hkN : ∀ᵐ ω ∂P, ∀ n, S ≤ ℓ (U (gr ε n) ω) → k (X ω) = k (U (gr ε n) ω) := ae_all_iff.2 fun n => hkU _ (gr_nonneg hε n)
  -- pointwise bound
  have pt : ∀ u : ℝ, 0 < u → ∀ᵐ ω ∂P, (if S < ℓ (U u ω) then g (U u ω) * nexp (ℓ (U u ω)) else 0) ≤ ∑' n, (F₁ n u ω + F₂ n u ω) := fun u hu => by
    have hle : ∀ᵐ ω ∂P, ∀ n, u ≤ gr ε n → ℓ (U u ω) ≤ ℓ (U (gr ε n) ω) := ae_all_iff.2 fun n => by
      by_cases hn : u ≤ gr ε n
      · exact (w.mono u _ hu.le hn).mono fun ω h _ => h
      · exact .of_forall fun ω h => absurd h hn
    filter_upwards [mono', hkN, hkU u hu.le, w.zero, hle] with ω a1 a2 a3 a4 a5
    split_ifs with hS
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, u ≤ gr ε n := by
        obtain ⟨n, hn⟩ := exists_nat_ge (u / ε)
        exact ⟨n, (div_le_iff₀ hε).1 hn⟩
      have hex : ∃ n, S < ℓ (U (gr ε n) ω) := ⟨n, hS.trans_le (a5 n hn)⟩
      obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := by
        refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
        have h2 := Nat.find_spec hex
        rw [h0, show gr ε 0 = 0 by simp [gr], a4] at h2
        exact not_lt_zero h2
      have c1 : S < ℓ (U (gr ε (m + 1)) ω) := hm ▸ Nat.find_spec hex
      have c2 : ℓ (U (gr ε m) ω) ≤ S := not_lt.1 (Nat.find_min hex (hm ▸ Nat.lt_succ_self m))
      have c3 : gr ε m < u := by
        by_contra hc
        exact ((hS.trans_le (a5 m (not_lt.1 hc))).trans_le c2).false
      refine le_trans ?_ (ENNReal.le_tsum m)
      rcases le_or_gt u (gr ε (m + 1)) with hu' | hu'
      · refine le_trans ?_ le_self_add
        show _ ≤ (Ioc (gr ε m) (gr ε (m + 1))).indicator 1 u * (if ℓ (U (gr ε m) ω) ≤ S ∧ S < ℓ (U (gr ε (m + 1)) ω) then 1 else 0)
        rw [indicator_of_mem (show u ∈ Ioc _ _ from ⟨c3, hu'⟩), ite_eq_left ⟨c2, c1⟩, Pi.one_apply, one_mul]
        exact mul_le_one' (h1 _) (nexp_le_one _)
      · refine le_trans (le_of_eq ?_) le_add_self
        show _ = (Ioi (gr ε (m + 1))).indicator 1 u * ((if ℓ (U (gr ε m) ω) ≤ S ∧ S < ℓ (U (gr ε (m + 1)) ω) then g (U (gr ε (m + 1)) ω) else 0) * _)
        rw [indicator_of_mem (show u ∈ Ioi _ from hu'), ite_eq_left ⟨c2, c1⟩, Pi.one_apply, one_mul]
        congr 1
        show h (k _) = h (k _)
        rw [← a3 hS.le, a2 _ c1.le]
    · exact zero_le
  -- integrate
  have i1 : ∀ n, ∫⁻ u in Ioi 0, ∫⁻ ω, F₁ n u ω ∂P ≤ ENNReal.ofReal ε * ∫⁻ ω, E n ω ∂P := fun n => by
    have e : ∀ u, ∫⁻ ω, F₁ n u ω ∂P = (Ioc (gr ε n) (gr ε (n + 1))).indicator 1 u * ∫⁻ ω, E n ω ∂P := fun u => lintegral_const_mul _ (mE n)
    simp_rw [e]
    rw [lintegral_mul_const _ (measurable_one.indicator measurableSet_Ioc)]
    refine mul_le_mul_left ((setLIntegral_le_lintegral _ _).trans ?_) _
    rw [lintegral_indicator_one measurableSet_Ioc, Real.volume_Ioc]
    exact ENNReal.ofReal_le_ofReal (by unfold gr; push_cast; linarith)
  have i2 : ∀ n, ∫⁻ u in Ioi 0, ∫⁻ ω, F₂ n u ω ∂P =
      (∫⁻ ω, step ℓ S g (U (gr ε n) ω, U (gr ε (n + 1)) ω) * nexp (ℓ (U (gr ε (n + 1)) ω)) ∂P) * green P ℓ U := fun n => by
    set c := gr ε (n + 1)
    have hc : 0 ≤ c := gr_nonneg hε _
    have mj : Measurable fun q : ℝ × Ω => step ℓ S g (U (gr ε n) q.2, U c q.2) * nexp (ℓ (U q.1 q.2)) :=
      ((ms n).comp measurable_snd).mul (measurable_nexp.comp (w.mℓ.comp w.mU))
    have mI : Measurable fun u => ∫⁻ ω, step ℓ S g (U (gr ε n) ω, U c ω) * nexp (ℓ (U u ω)) ∂P := mj.lintegral_prod_right'
    have e : ∀ u, ∫⁻ ω, F₂ n u ω ∂P = (Ioi c).indicator (fun u => ∫⁻ ω, step ℓ S g (U (gr ε n) ω, U c ω) * nexp (ℓ (U u ω)) ∂P) u := fun u => by
      show ∫⁻ ω, (Ioi c).indicator 1 u * _ ∂P = _
      rw [lintegral_const_mul (f := fun ω => step ℓ S g (U (gr ε n) ω, U (gr ε (n + 1)) ω) * nexp (ℓ (U u ω))) _ ((ms n).mul (mn u))]
      by_cases hu : u ∈ Ioi c
      · rw [indicator_of_mem hu, indicator_of_mem hu, Pi.one_apply, one_mul]
      · rw [indicator_of_notMem hu, indicator_of_notMem hu, zero_mul]
    simp_rw [e]
    rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.2 (Ioi_subset_Ioi hc)]
    have h2 := MoT.S04C2B.map_add_vol 0 c
    rw [zero_add] at h2
    rw [← h2, lintegral_map mI (measurable_add_const _), green]
    have mt : Measurable fun t => ∫⁻ ω, nexp (ℓ (U t ω)) ∂P := (measurable_nexp.comp (w.mℓ.comp w.mU)).lintegral_prod_right'
    rw [← lintegral_const_mul _ mt]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    rw [add_comm t]
    exact w.incr _ c t (gr_nonneg hε n) (gr_succ hε n) ht.le _ mst
  calc beyond P ℓ U S g ≤ ∫⁻ u in Ioi 0, ∑' n, ((∫⁻ ω, F₁ n u ω ∂P) + ∫⁻ ω, F₂ n u ω ∂P) := by
        refine setLIntegral_mono' measurableSet_Ioi fun u hu => (lintegral_mono_ae (pt u hu)).trans (le_of_eq ?_)
        rw [lintegral_tsum (f := fun n ω => F₁ n u ω + F₂ n u ω) fun n => ((mF₁ n u).add (mF₂ n u)).aemeasurable]
        exact tsum_congr fun n => lintegral_add_left (mF₁ n u) _
    _ = ∑' n, ((∫⁻ u in Ioi 0, ∫⁻ ω, F₁ n u ω ∂P) + ∫⁻ u in Ioi 0, ∫⁻ ω, F₂ n u ω ∂P) := by
        have m1 : ∀ n, Measurable fun u => ∫⁻ ω, F₁ n u ω ∂P := fun n =>
          Measurable.lintegral_prod_right' (f := fun q : ℝ × Ω => F₁ n q.1 q.2)
            (((measurable_one.indicator measurableSet_Ioc).comp measurable_fst).mul ((mE n).comp measurable_snd))
        have m2 : ∀ n, Measurable fun u => ∫⁻ ω, F₂ n u ω ∂P := fun n =>
          Measurable.lintegral_prod_right' (f := fun q : ℝ × Ω => F₂ n q.1 q.2)
            (((measurable_one.indicator measurableSet_Ioi).comp measurable_fst).mul
              (((ms n).comp measurable_snd).mul (measurable_nexp.comp (w.mℓ.comp w.mU))))
        rw [lintegral_tsum (f := fun n u => (∫⁻ ω, F₁ n u ω ∂P) + ∫⁻ ω, F₂ n u ω ∂P) fun n => ((m1 n).add (m2 n)).aemeasurable]
        exact tsum_congr fun n => lintegral_add_left (m1 n) _
    _ ≤ ∑' n, (ENNReal.ofReal ε * (∫⁻ ω, E n ω ∂P) + (∫⁻ ω, step ℓ S g (U (gr ε n) ω, U (gr ε (n + 1)) ω) *
          nexp (ℓ (U (gr ε (n + 1)) ω)) ∂P) * green P ℓ U) := ENNReal.tsum_le_tsum fun n => add_le_add (i1 n) (i2 n).le
    _ ≤ _ := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
        refine add_le_add ?_ le_rfl
        rw [← lintegral_tsum fun n => (mE n).aemeasurable]
        have : ∫⁻ ω, ∑' n, E n ω ∂P ≤ 1 := (lintegral_mono_ae (mono'.mono fun ω hω => one_step hω S)).trans (by simp)
        exact (mul_le_mul_right this _).trans (mul_one _).le

end CriticalFK.P286
