import CriticalFK.P576Typical
import CriticalFK.P576Raw
import CriticalFK.P574Assemble

/-! Absolute continuity of the windows of the helper records in every joint limit. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P576
open I01 S08 P574

/-- A finite measure on a good space which charges a set charges a compact part of it. -/
lemma exists_compact_pos {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {A : Set X} (hA : MeasurableSet A) (h : μ A ≠ 0) :
    ∃ K ⊆ A, IsCompact K ∧ μ K ≠ 0 := by
  obtain ⟨C,hCA,hC,hCm⟩ := hA.exists_lt_isClosed_of_ne_top (measure_ne_top μ A)
    (pos_iff_ne_zero.mpr h)
  obtain ⟨L,hL,hLm⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (tight_singleton μ) (μ C / 2) (ENNReal.half_pos hCm.ne')
  refine ⟨C ∩ L, inter_subset_left.trans hCA, hL.inter_left hC, fun h0 => ?_⟩
  have h1 : μ C ≤ μ (C ∩ L) + μ Lᶜ := (measure_mono fun x hx => by
    by_cases hxL : x ∈ L
    · exact Or.inl ⟨hx,hxL⟩
    · exact Or.inr hxL).trans (measure_union_le _ _)
  rw [h0, zero_add] at h1
  exact absurd (h1.trans (hLm μ rfl)) (not_le.mpr (ENNReal.half_lt_self hCm.ne' (measure_ne_top _ _)))

/-- The lower bound of the portmanteau theorem for the weak limits of the skeleton. -/
lemma weak_open_le {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] {μ : ℕ → Measure X} {ν : Measure X} (h : S03.WeakLimit μ ν)
    (hν : IsProbabilityMeasure ν) (hp : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    {O : Set X} (hO : IsOpen O) : ν O ≤ liminf (fun n => μ n O) atTop := by
  let ν' : ProbabilityMeasure X := ⟨ν,hν⟩
  have hex : ∀ n, ∃ ρ : ProbabilityMeasure X, IsProbabilityMeasure (μ n) →
      (ρ : Measure X) = μ n := fun n => by
    by_cases h : IsProbabilityMeasure (μ n)
    · exact ⟨⟨μ n,h⟩,fun _ => rfl⟩
    · exact ⟨ν',fun h' => absurd h' h⟩
  choose μ' hμ' using hex
  have he : ∀ᶠ n in atTop, (μ' n : Measure X) = μ n := hp.mono fun n hn => hμ' n hn
  have ht : Tendsto μ' atTop (𝓝 ν') := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    refine (h.2.2 f).congr' (he.mono fun n hn => ?_)
    dsimp only
    rw [hn]
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht hO).trans (le_of_eq ?_)
  exact liminf_congr (he.mono fun n hn => by rw [hn])

/-- An available reading comes from an actual run. -/
lemma charge_of_available {d : ℕ} {z : HelperSample} {t : Fin d → ℤ} {r P : ℝ} {a : Fin d}
    {coordinate : Fin 2} {past : Bool} {k : ℕ}
    (h : (helperReading z t r P a coordinate past k).available = true) :
    ∃ q, chargeAt z t r a coordinate past k = some q ∧
      (helperReading z t r P a coordinate past k).record =
        S20.observeTangent (q.run.path q.tail) 0 r P := by
  unfold helperReading at h ⊢
  dsimp only at h ⊢
  split at h
  · exact absurd h (by simp [noReading])
  · cases hq : chargeAt z t r a coordinate past k with
    | none => rw [hq] at h; exact absurd h (by simp [noReading])
    | some q => exact ⟨q,rfl,rfl⟩

/-- The helper reading `k` in one aperture. -/
abbrev helperAt {d : ℕ} (a : Fin d) (coordinate : Fin 2) (past : Bool) (k : Fin (2*d))
    (h : ℤ) (w : PassageArray d) : HelperReading :=
  ((w h a).aperture coordinate past).helper k

lemma continuous_helperAt {d : ℕ} (a : Fin d) (coordinate : Fin 2) (past : Bool) (k : Fin (2*d))
    (h : ℤ) : Continuous (helperAt a coordinate past k h) := by
  have h1 : Continuous fun w : PassageArray d => w h a := by fun_prop
  have h2 := (continuous_snd.comp (baseHomeo d).continuous).comp h1
  have h3 : Continuous fun w : PassageArray d => (w h a).aperture coordinate past :=
    (continuous_apply past).comp ((continuous_apply coordinate).comp h2)
  exact (continuous_apply k).comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
    ((apertureHomeo d).continuous.comp h3))))

lemma continuous_record : Continuous HelperReading.record :=
  continuous_fst.comp helperHomeo.continuous
lemma continuous_available : Continuous HelperReading.available :=
  continuous_fst.comp (continuous_snd.comp helperHomeo.continuous)
lemma continuous_offset (j : ℕ) (b : Bool) (i : Fin 2) :
    Continuous fun x : S20.TangentRecord => x.offsets j b i :=
  (continuous_apply i).comp ((continuous_apply b).comp ((continuous_apply j).comp
    (continuous_fst.comp (continuous_snd.comp tangentHomeo.continuous))))
lemma continuous_window (j : ℕ) (b : Bool) :
    Continuous fun x : S20.TangentRecord => x.windows j b :=
  (continuous_apply b).comp ((continuous_apply j).comp
    (continuous_fst.comp tangentHomeo.continuous))

/-- Readings of an available run whose position at window `j` is finite. -/
def FiniteAt (j : ℕ) : Set HelperReading :=
  {x | x.available = true ∧ ∀ i, x.record.offsets j true i ∈ ({⊥,⊤}ᶜ : Set EReal)}

lemma finiteAt_open (j : ℕ) : IsOpen (FiniteAt j) := by
  refine ((isOpen_discrete ({true} : Set Bool)).preimage continuous_available).inter
    (t := {x | ∀ i, x.record.offsets j true i ∈ ({⊥,⊤}ᶜ : Set EReal)}) ?_
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun i => (Set.toFinite _).isClosed.isOpen_compl.preimage
    ((continuous_offset j true i).comp continuous_record)

/-- Position and cut window. -/
def pairOf (j κ : ℕ) (x : HelperReading) : Plane × VectorPath :=
  (fun i => (x.record.offsets j true i).toReal, cut κ (x.record.windows j true))

lemma pairOf_continuousOn (j κ : ℕ) : ContinuousOn (pairOf j κ) (FiniteAt j) := by
  refine ContinuousOn.prodMk (continuousOn_pi.mpr fun i => ?_) ?_
  · exact EReal.continuousOn_toReal.comp
      ((continuous_offset j true i).comp continuous_record).continuousOn fun x hx => hx.2 i
  · exact ((continuous_cut κ).comp ((continuous_window j true).comp continuous_record)).continuousOn

lemma pairOf_measurable (j κ : ℕ) : Measurable (pairOf j κ) := by
  refine Measurable.prodMk (measurable_pi_iff.mpr fun i => ?_) ?_
  · exact measurable_ereal_toReal.comp
      ((continuous_offset j true i).comp continuous_record).measurable
  · exact ((continuous_cut κ).comp
      ((continuous_window j true).comp continuous_record)).measurable

/-- The pair in terms of the letters of the run. -/
lemma pairOf_charge (q : HelperRun) (tail : List RawMove) {r : ℝ} (hr : 0 ≤ r) (j κ : ℕ)
    (x : HelperReading) (hx : x.record = S20.observeTangent (q.path tail) 0 r (perAt r)) :
    pairOf j κ x = (startPos j r (q.increment tail),
      cut κ (win r (perAt r) (lowAt j r) (q.increment tail))) := by
  unfold pairOf
  rw [hx, window_forward _ _ hr]
  refine Prod.ext (funext fun i => ?_) rfl
  have hw : 0 ≤ S20.windowInner j * r := by unfold S20.windowInner; positivity
  have hfl : ⌊S20.windowInner j * r⌋ = (lowAt j r : ℤ) := (Int.natCast_floor_eq_floor hw).symm
  simp only [S20.observeTangent, S20.directionSign, ite_true, one_mul, zero_add, hfl, path_walk,
    EReal.toReal_coe, startPos]
  simp [walk]

section limit
variable {c : S20.ScaleParameters} {buffers : S19.Buffers} {s : ℕ → S20.LargeParameters}
  {interval : ℕ → ℕ}

theorem pair_null (hs : S20.AdmissibleSequence c s) (hl : LiftFacts c buffers s interval)
    {C : ℝ≥0∞} (hC : C < ∞) {p₀ : ℕ} (hF : Fresh C p₀) {φ : ℕ → ℕ}
    {ν : Measure (PassageArray c.moment)} (hν : IsPassageExtraction c buffers s interval φ ν)
    (h : ℤ) (a : Fin c.moment) (coordinate : Fin 2) (past : Bool) (k : Fin (2*c.moment))
    (j κ : ℕ) {A : Set (Plane × VectorPath)} (hA : MeasurableSet A) (hA0 : pairRef κ A = 0) :
    ν {w | helperAt a coordinate past k h w ∈ FiniteAt j ∧
      pairOf j κ (helperAt a coordinate past k h w) ∈ A} = 0 := by
  have hP : IsProbabilityMeasure ν := hν.2.1
  set g := helperAt a coordinate past k h with hg
  have hgc : Continuous g := continuous_helperAt a coordinate past k h
  have hG : IsOpen (g ⁻¹' FiniteAt j) := (finiteAt_open j).preimage hgc
  have hpm : Measurable fun w => pairOf j κ (g w) := (pairOf_measurable j κ).comp hgc.measurable
  set Θ := (ν.restrict (g ⁻¹' FiniteAt j)).map fun w => pairOf j κ (g w) with hΘ
  have hΘA : ∀ B, MeasurableSet B → Θ B = ν {w | g w ∈ FiniteAt j ∧ pairOf j κ (g w) ∈ B} := by
    intro B hB
    rw [hΘ, Measure.map_apply hpm hB, Measure.restrict_apply (hpm hB)]
    congr 1; ext w; exact and_comm
  rw [← hΘA A hA]
  by_contra hne
  obtain ⟨K,hKA,hK,hK0⟩ := exists_compact_pos Θ hA hne
  have hKr : pairRef κ K = 0 := measure_mono_null hKA hA0
  -- the mass of `K` is below every positive number
  refine hK0 (le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le)
  rw [zero_add]
  have hε' : (0:ℝ) < ε := hε
  obtain ⟨β,hβ,hrare⟩ := seen_typical_adaptive hs hl hC hF a coordinate past k h j κ hε'
  obtain ⟨W,hW,hKW,r₀,hr₀⟩ := raw_cond j κ hK hKr hβ
  have hev := hrare (fun n i => {x | (startPos j (unitAt c (s n) h i) x,
      cut κ (win (unitAt c (s n) h i) (perAt (unitAt c (s n) h i))
        (lowAt j (unitAt c (s n) h i)) x)) ∈ W}) (fun n i => ?_) ?_
  · let O : Set (PassageArray c.moment) := {w | g w ∈ FiniteAt j ∧ pairOf j κ (g w) ∈ W}
    have hO : IsOpen O := ((pairOf_continuousOn j κ).comp hgc.continuousOn
      fun w hw => hw).isOpen_inter_preimage hG hW
    have hKO : Θ K ≤ ν O := by
      rw [hΘA K hK.measurableSet]
      exact measure_mono fun w hw => ⟨hw.1,hKW hw.2⟩
    have hprob : ∀ᶠ n in atTop, IsProbabilityMeasure
        (passageArrayLaw c buffers s interval (φ n)) := by
      filter_upwards [hν.1.tendsto_atTop.eventually (typical_prob hs hl)] with n hn
      exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2 hn
    have hport := weak_open_le hν.2.2 hP hprob hO
    refine hKO.trans (hport.trans ?_)
    refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
    filter_upwards [hν.1.tendsto_atTop.eventually hev] with n hn
    unfold passageArrayLaw
    rw [Measure.map_apply (measurable_of_countable _) hO.measurableSet]
    refine (measure_mono ?_).trans (hn.trans (by rw [ENNReal.ofReal_coe_nnreal]))
    intro x hx
    obtain ⟨⟨hav,-⟩,hxW⟩ := hx
    have hr : 0 ≤ unitAt c (s (φ n)) h x.2 := mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
    have hgx : g (passageReading c (s (φ n)) x) = helperReading x.1.1 x.1.2
        (unitAt c (s (φ n)) h x.2) (perAt (unitAt c (s (φ n)) h x.2)) a coordinate past k := rfl
    rw [hgx] at hav hxW
    obtain ⟨q,hq,hrec⟩ := charge_of_available hav
    refine ⟨q,hq,?_⟩
    have := pairOf_charge q.run q.tail hr j κ _ hrec
    rw [this] at hxW
    exact hxW
  · refine hW.measurableSet.preimage (Measurable.prodMk (measurable_pi_iff.mpr fun i => ?_)
      (measurable_cutWin κ _ _))
    exact ((measurable_of_countable fun z : ℤ => (z:ℝ)).comp (measurable_walk _ i)).div_const _
  · filter_upwards [units_large hs h (le_max_left 1 r₀)] with n hn i hi
    have hr1 : 1 ≤ unitAt c (s n) h i := (le_max_left _ _).trans (hn i hi).1
    refine ⟨fun x y hxy => ?_, hr₀ _ ((le_max_right _ _).trans (hn i hi).1)⟩
    have h1 : startPos j (unitAt c (s n) h i) x = startPos j (unitAt c (s n) h i) y := by
      funext e
      unfold startPos walk
      congr 2
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [hxy l (by have := Finset.mem_range.mp hl; change l < topAt j κ _; unfold topAt; omega)]
    have h2 := cut_win_dep (unitAt c (s n) h i) (perAt (unitAt c (s n) h i)) (by linarith)
      (lowAt j (unitAt c (s n) h i)) κ fun l _ hl => hxy l hl
    simp only [mem_ofPred_eq, h1, h2]

end limit

end CriticalFK.P576
