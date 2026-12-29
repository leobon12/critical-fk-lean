import CriticalFK.S31StatementsBrownian

/-! Shared pathwise reductions for late low visits. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P41
open S31

lemma continuous_rho (δ a s : ℝ) :
    Continuous (fun p : ℝ × MoT.HalfPath => brownRho δ a p.1 p.2 s) := by
  unfold brownRho
  exact (continuous_fst.add continuous_const).sub
    ((continuous_eval_const _).comp continuous_snd)

lemma measurable_rho (δ a R s : ℝ) :
    Measurable (fun w => brownRho δ a R w s) :=
  ((continuous_rho δ a s).comp (continuous_const.prodMk continuous_id)).measurable

lemma isClosed_good (δ a T : ℝ) :
    IsClosed {p : ℝ × MoT.HalfPath | p.2 ∈ brownGood δ a T p.1} := by
  change IsClosed {p : ℝ × MoT.HalfPath | ∀ s ∈ Icc a T,
    barrier s ≤ brownRho δ a p.1 p.2 s}
  simp only [setOf_forall]
  exact isClosed_biInter fun s _ => isClosed_le continuous_const (continuous_rho δ a s)

lemma measurableSet_good (δ a T R : ℝ) : MeasurableSet (brownGood δ a T R) :=
  ((isClosed_good δ a T).preimage (continuous_const.prodMk continuous_id)).measurableSet

lemma isOpen_low (δ a v T : ℝ) (b : ℝ → ℝ) :
    IsOpen {p : ℝ × MoT.HalfPath | ∃ s ∈ Icc v T, brownRho δ a p.1 p.2 s < b s} := by
  simp only [setOf_exists, ← exists_prop]
  exact isOpen_iUnion fun s => isOpen_iUnion fun _ =>
    isOpen_lt (continuous_rho δ a s) continuous_const

lemma measurableSet_low (δ a v T R : ℝ) (b : ℝ → ℝ) :
    MeasurableSet {w | ∃ s ∈ Icc v T, brownRho δ a R w s < b s} :=
  ((isOpen_low δ a v T b).preimage (continuous_const.prodMk continuous_id)).measurableSet

def rhoPath (δ R : ℝ) (w : MoT.HalfPath) : MoT.HalfPath :=
  MoT.S04L1.lin 1 δ R (-w)

lemma rho_eq_path {δ a R s : ℝ} (w : MoT.HalfPath) (hs : a ≤ s) :
    brownRho δ a R w s = rhoPath δ R w (s - a).toNNReal := by
  simp [brownRho, rhoPath, MoT.S04L1.lin, Real.toNNReal_of_nonneg (sub_nonneg.mpr hs)]
  ring

lemma measurable_rhoPath (δ R : ℝ) : Measurable (rhoPath δ R) :=
  (MoT.S04L1.measurable_lin_right 1 δ R).comp (by fun_prop)

lemma alive_eq_preimage {δ a T R : ℝ} (hT : a ≤ T) :
    brownAlive δ a T R = rhoPath δ R ⁻¹' MoT.S04L1.alive (T - a).toNNReal := by
  ext w
  constructor
  · intro h t ht
    have ht' : (t : ℝ) ≤ T - a := by
      simpa [Real.toNNReal_of_nonneg (sub_nonneg.mpr hT)] using
        (show (t : ℝ) ≤ ((T - a).toNNReal : ℝ) from ht)
    have hs : a + t ∈ Icc a T := ⟨by linarith [t.coe_nonneg], by linarith⟩
    have H := h (a + t) hs
    simpa [rho_eq_path w hs.1] using H
  · intro h s hs
    rw [rho_eq_path w hs.1]
    apply h
    exact Real.toNNReal_mono (sub_le_sub_right hs.2 a)

lemma measurableSet_alive (δ a T R : ℝ) : MeasurableSet (brownAlive δ a T R) := by
  by_cases hT : a ≤ T
  · rw [alive_eq_preimage hT]
    exact measurable_rhoPath δ R (MoT.S04L1.measurableSet_alive _)
  · have : brownAlive δ a T R = univ := by simp [brownAlive, Icc_eq_empty_of_lt (lt_of_not_ge hT)]
    rw [this]
    exact MeasurableSet.univ

lemma measurableSet_bad (δ a v T R : ℝ) : MeasurableSet (brownBad δ a v T R) :=
  (measurableSet_alive δ a T R).inter (measurableSet_low δ a v T R barrier)

lemma barrier_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : barrier s ≤ barrier t :=
  Real.rpow_le_rpow hs hst (by norm_num)

lemma good_subset_alive {δ a T R : ℝ} (ha : 0 < a) :
    brownGood δ a T R ⊆ brownAlive δ a T R := by
  intro w hw s hs
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos (ha.trans_le hs.1) _) (hw s hs)

lemma alive_mono {δ a S T R : ℝ} (hST : S ≤ T) :
    brownAlive δ a T R ⊆ brownAlive δ a S R :=
  fun _ h s hs => h s ⟨hs.1, hs.2.trans hST⟩

lemma good_mono {δ a S T R : ℝ} (hST : S ≤ T) :
    brownGood δ a T R ⊆ brownGood δ a S R :=
  fun _ h s hs => h s ⟨hs.1, hs.2.trans hST⟩

/-- Survival to the specified horizon and a visit in one (possibly truncated) unit interval. -/
def unitLow (δ a T R : ℝ) (n : ℕ) : Set MoT.HalfPath :=
  brownAlive δ a T R ∩
    {w | ∃ s ∈ Icc (n : ℝ) (min (n + 1) T), brownRho δ a R w s < barrier (n + 1)}

lemma measurableSet_unitLow (δ a T R : ℝ) (n : ℕ) :
    MeasurableSet (unitLow δ a T R n) :=
  (measurableSet_alive δ a T R).inter
    (measurableSet_low δ a n (min (n + 1) T) R (fun _ => barrier (n + 1)))

/-- Countable unit-interval cover, retaining the survival condition and the terminal horizon. -/
lemma bad_subset_iUnion_unitLow {δ a v T R : ℝ} (hv : 0 ≤ v) :
    brownBad δ a v T R ⊆
      ⋃ n : ℕ, ⋃ (_ : v - 1 < (n : ℝ) ∧ (n : ℝ) ≤ T), unitLow δ a T R n := by
  rintro w ⟨halive, s, hs, hlow⟩
  have hs0 : 0 ≤ s := hv.trans hs.1
  have hn := Nat.floor_le hs0
  have hn' := Nat.lt_floor_add_one s
  refine mem_iUnion.mpr ⟨⌊s⌋₊, mem_iUnion.mpr ⟨⟨by linarith [hs.1], hn.trans hs.2⟩, ?_⟩⟩
  exact ⟨halive, s, ⟨hn, le_min hn'.le hs.2⟩,
    hlow.trans_le (barrier_mono hs0 hn'.le)⟩

lemma unitLow_prefix {δ a T R : ℝ} {n : ℕ} (hn : (n : ℝ) ≤ T) :
    unitLow δ a T R n ⊆ brownAlive δ a n R :=
  fun _ hw => alive_mono hn hw.1

end CriticalFK.P41
