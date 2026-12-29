import CriticalFK.P492Addresses
import CriticalFK.P492AreaScale

/-! Uniform, measurable numerical tests for the masses of finitely many cells. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P492
open S48
variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω}

def radius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

theorem radius_tendsto : Tendsto radius atTop (𝓝 0) := by
  exact tendsto_one_div_add_atTop_nhds_zero_nat

def Guard (T : TreeSpace Ω) (δ : ℝ) : {d : ℕ} → Addr d → Ω → Prop
  | 0, _, _ => True
  | _ + 1, a, ω => δ ≤ S07.jumpSize (T.path ω) a.1 ∧ Guard T δ a.2 (T.shift a.1 ω)

def Chain (T : TreeSpace Ω) (δ : ℝ) : {d : ℕ} → Addr d → Ω → ℕ → ℕ → Prop
  | 0, _, _, k, p => p = k
  | _ + 1, a, ω, k, p => ∃ r : ℕ, |(r : ℝ) / k - S07.jumpSize (T.path ω) a.1| < δ ∧
      Chain T δ a.2 (T.shift a.1 ω) r p

theorem guard_eventually {d : ℕ} {a : Addr d} {ω : Ω} (ha : active T a ω) :
    ∀ᶠ n in atTop, Guard T (radius n) a ω := by
  induction d generalizing ω with
  | zero => exact Filter.Eventually.of_forall fun _ => trivial
  | succ d ih =>
    filter_upwards [radius_tendsto.eventually (eventually_lt_nhds ha.1), ih ha.2] with n hn hrest
    exact ⟨hn.le, hrest⟩

theorem guard_active {d : ℕ} {a : Addr d} {ω : Ω} {δ : ℝ} (hδ : 0 < δ)
    (h : Guard T δ a ω) : active T a ω := by
  induction d generalizing ω with
  | zero => trivial
  | succ d ih => exact ⟨hδ.trans_le h.1, ih h.2⟩

theorem guard_measurable (hT : IsDiskTree T) (δ : ℝ) {d : ℕ} (a : Addr d) :
    MeasurableSet {ω | Guard T δ a ω} := by
  induction d with
  | zero => exact MeasurableSet.univ
  | succ d ih =>
    exact (measurableSet_le measurable_const ((P156.measurable_jumpSize a.1).comp hT.2.2.1)).inter
      ((hT.2.2.2.1 a.1) (ih a.2))

theorem chain_measurable (hT : IsDiskTree T) (δ : ℝ) {d : ℕ} (a : Addr d) (k p : ℕ) :
    MeasurableSet {ω | Chain T δ a ω k p} := by
  induction d generalizing k with
  | zero =>
    by_cases h : p = k <;> simp [Chain, h]
  | succ d ih =>
    change MeasurableSet {ω | ∃ r : ℕ, _}
    simp only [setOf_exists]
    apply MeasurableSet.iUnion
    intro r
    exact (measurableSet_lt ((measurable_const.sub
      ((P156.measurable_jumpSize a.1).comp hT.2.2.1)).abs) measurable_const).inter
      ((hT.2.2.2.1 a.1) (ih a.2 r))

theorem tendsto_of_abs_error {f e : ℕ → ℝ} {a : ℝ} (he : Tendsto e atTop (𝓝 0))
    (hf : ∀ n, |f n - a| < e n) : Tendsto f atTop (𝓝 a) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  apply Filter.eventually_atTop.1
  filter_upwards [he.eventually (eventually_lt_nhds hε)] with n hn
  simpa only [Real.dist_eq] using (hf n).trans hn

theorem chain_ratio_tendsto {d : ℕ} {a : Addr d} {ω : Ω} (ha : active T a ω)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) {k p : ℕ → ℕ}
    (hk : Tendsto k atTop atTop) (hc : ∀ n, Chain T (e n) a ω (k n) (p n)) :
    Tendsto (fun n => (p n : ℝ) / k n) atTop (𝓝 (scale T a ω)) := by
  induction d generalizing ω k p with
  | zero =>
    have hp : p = k := funext hc
    subst p
    apply tendsto_const_nhds.congr'
    filter_upwards [hk.eventually (eventually_ge_atTop 1)] with n hn
    have hk0 : (k n : ℝ) ≠ 0 := by positivity
    simp [scale, hk0]
  | succ d ih =>
    choose r hr hrest using hc
    have hratio := tendsto_of_abs_error he hr
    have hrtop := perimeter_tendsto ha.1 hk hratio
    have hp := ih ha.2 hrtop hrest
    apply (hratio.mul hp).congr'
    filter_upwards [hrtop.eventually (eventually_ge_atTop 1)] with n hn
    have hr0 : (r n : ℝ) ≠ 0 := by positivity
    field_simp

def UniformMass (T : TreeSpace Ω) {d : ℕ} (a : Addr d) (N : ℕ) (η : ℝ) (ω : Ω) : Prop :=
  ∀ k p V : ℕ, N ≤ k → Chain T (radius N) a ω k p →
    |(V : ℝ) * areaUnit p - (T.disk (node T a ω)).totalArea| < radius N →
    |(V : ℝ) * areaUnit k - mass T a ω| < η

theorem uniformMass_eventually {d : ℕ} {a : Addr d} {ω : Ω} (ha : active T a ω)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ N in atTop, UniformMass T a N η ω := by
  by_contra h
  obtain ⟨r, hr, hbad⟩ := extraction_of_frequently_atTop (Filter.not_eventually.mp h)
  have hex (n : ℕ) : ∃ k p V : ℕ, r n ≤ k ∧ Chain T (radius (r n)) a ω k p ∧
      |(V : ℝ) * areaUnit p - (T.disk (node T a ω)).totalArea| < radius (r n) ∧
      ¬ |(V : ℝ) * areaUnit k - mass T a ω| < η := by
    simpa only [UniformMass, not_forall, not_imp, exists_prop] using hbad n
  choose k p V hk hc hv hfail using hex
  have hkt : Tendsto k atTop atTop := tendsto_atTop_mono hk hr.tendsto_atTop
  have he := radius_tendsto.comp hr.tendsto_atTop
  have hp := chain_ratio_tendsto ha he hkt hc
  have hpos := (scale_pos_iff T a ω).2 ha
  have hvol := tendsto_of_abs_error he hv
  have hout := child_mass_tendsto hpos hkt hp hvol
  have hh : ∀ᶠ n in atTop, |(V n : ℝ) * areaUnit (k n) - mass T a ω| < η := by
    simpa only [Real.dist_eq, mass] using (Filter.eventually_atTop.2 (Metric.tendsto_atTop.1 hout η hη))
  obtain ⟨n, hn⟩ := hh.exists
  exact hfail n hn

#print axioms uniformMass_eventually
end CriticalFK.P492
