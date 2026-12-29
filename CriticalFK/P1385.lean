import CriticalFK.P703Plan
import CriticalFK.P1445
import CriticalFK.P543Main

/-! P1385: the quarter turn for maps of random size with all readings (`P703.Gap4Shared` follows in `P1383Final.lean`). The directional reading of Section 8.5 at z in direction v is the reading `P541.reading` in the
coordinate v⁻¹(· - z), for every sequence of charts and every z (squeeze, with the ratio moved by one on each side). By L8.2
the latter has one value for all directions, at almost every z. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P1385
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P541

/-- Moving the ratio by one does not change the limit order "size, then ratio". -/
theorem limsup_shift {A B : ℕ → ℝ≥0∞} (h : ∀ N, A N ≤ B (N + 1)) :
    limsup (fun N : ℕ => A N / ENNReal.ofReal ((N : ℝ) + 1)) atTop ≤
      limsup (fun N : ℕ => B N / ENNReal.ofReal ((N : ℝ) + 1)) atTop := by
  let e : ℕ → ℝ≥0∞ := fun N => ENNReal.ofReal (((N : ℝ) + 2) / ((N : ℝ) + 1))
  have he : limsup e atTop = 1 := by
    have h1 : Tendsto (fun N : ℕ => ((N : ℝ) + 2) / ((N : ℝ) + 1)) atTop (𝓝 1) := by
      have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
      rw [add_zero] at h2
      refine h2.congr fun N => ?_
      field_simp; ring
    have h3 := (ENNReal.continuous_ofReal.tendsto 1).comp h1
    rw [ENNReal.ofReal_one] at h3
    exact h3.limsup_eq
  have h1 : ∀ N : ℕ, A N / ENNReal.ofReal ((N : ℝ) + 1) ≤
      ((fun N : ℕ => B (N + 1) / ENNReal.ofReal (((N + 1 : ℕ) : ℝ) + 1)) * e) N := fun N => by
    have p1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have p2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    have e2 : ((N + 1 : ℕ) : ℝ) + 1 = (N : ℝ) + 2 := by push_cast; ring
    simp only [Pi.mul_apply, e, e2]
    rw [ENNReal.ofReal_div_of_pos p1, ← mul_div_assoc,
      ENNReal.div_mul_cancel (ENNReal.ofReal_pos.2 p2).ne' ENNReal.ofReal_ne_top]
    exact ENNReal.div_le_div_right (h N) _
  refine (limsup_le_limsup (Eventually.of_forall h1)).trans ?_
  refine (ENNReal.limsup_mul_le' (Or.inr (by rw [he]; exact ENNReal.one_ne_top))
    (Or.inr (by rw [he]; exact one_ne_zero))).trans ?_
  rw [he, mul_one]
  exact (limsup_nat_add (fun N : ℕ => B N / ENNReal.ofReal ((N : ℝ) + 1)) 1).le

variable (f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere) (z v : ℂ)

/-- Upper limit of the readings of one rectangle. -/
def prof (r L : ℝ) : ℝ≥0∞ := limsup (fun n => S16.imageEL (f n) (S16.rectangleFamily z r L v)) atTop

/-- The charts in the coordinate v⁻¹(· - z). -/
def turned (n : ℕ) : ST2.Sphere ≃ₜ ST2.Sphere := (gaugeHomeo (recentering v⁻¹ z)).trans (f n)

variable {v}

theorem prof_mono (hv : v ≠ 0) {r r' L L' : ℝ} (hr : 0 < r) (hrr : r < r') (hL' : 0 < L')
    (hLL : r' * L' < r * L) : prof f z v r' L' ≤ prof f z v r L := by
  obtain ⟨q, k, h⟩ := P703.exists_test z hv hr hrr hL' hLL
  exact limsup_le_limsup (Eventually.of_forall fun n => (h (f n)).1.trans (h (f n)).2)

theorem turned_EL (hv : v ≠ 0) {L : ℝ} (hL : 0 < L) (r : ℝ) (n : ℕ) :
    S16.imageEL (turned f z v n) (S16.rectangleFamily 0 r L 1) = S16.imageEL (f n) (S16.rectangleFamily z r L v) := by
  rw [turned, P543.imageEL_gauge _ (inv_ne_zero hv) z hL, inv_inv]

theorem upper_le (hv : v ≠ 0) (m N : ℕ) :
    upper (turned f z v) (code m N) ≤ prof f z v (1 / ((m : ℝ) + 1)) ((N : ℝ) + 2) := by
  refine iSup_le fun k => limsup_le_limsup (Eventually.of_forall fun n => ?_)
  exact ((isCode_code m N).2.1 k _).trans (turned_EL f z hv (by positivity) _ n).le

theorem le_upper (hv : v ≠ 0) (m N : ℕ) :
    prof f z v (1 / ((m : ℝ) + 1) * (((N : ℝ) + 3 / 2) / ((N : ℝ) + 1))) ((N : ℝ) + 1) ≤
      upper (turned f z v) (code m N) := by
  obtain ⟨k, hk⟩ := (isCode_code m N).2.2
  refine le_trans ?_ (le_iSup _ k)
  exact limsup_le_limsup (Eventually.of_forall fun n =>
    (turned_EL f z hv (by positivity) _ n).ge.trans (hk _))

/-- Both limits over the size, for one ratio. -/
def D (v : ℂ) (N : ℕ) : ℝ≥0∞ := limsup (fun k : ℕ => prof f z v (1 / ((k : ℝ) + 1)) ((N : ℝ) + 1)) atTop
def U (v : ℂ) (N : ℕ) : ℝ≥0∞ := limsup (fun m : ℕ => upper (turned f z v) (code m N)) atTop

theorem U_le (hv : v ≠ 0) (N : ℕ) : U f z v N ≤ D f z v (N + 1) := by
  refine limsup_le_limsup (Eventually.of_forall fun m => (upper_le f z hv m N).trans_eq ?_)
  congr 1; push_cast; ring

theorem D_le (hv : v ≠ 0) (N : ℕ) : D f z v N ≤ U f z v (N + 1) := by
  let c : ℝ := ((N : ℝ) + 5 / 2) / ((N : ℝ) + 2)
  have hc1 : 1 ≤ c := (one_le_div (by positivity)).2 (by linarith)
  let m : ℕ → ℕ := fun k => ⌊c * ((k : ℝ) + 1)⌋₊
  have hm : Tendsto m atTop atTop := tendsto_atTop_mono (fun k => Nat.le_floor (by
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    change (k : ℝ) ≤ _
    nlinarith)) tendsto_id
  have h1 : ∀ k : ℕ, N + 1 ≤ k → prof f z v (1 / ((k : ℝ) + 1)) ((N : ℝ) + 1) ≤
      upper (turned f z v) (code (m k) (N + 1)) := fun k hk => by
    refine le_trans ?_ (le_upper f z hv (m k) (N + 1))
    have hk' : (N : ℝ) + 1 ≤ k := by exact_mod_cast hk
    have hlow : c * ((k : ℝ) + 1) < (m k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hup : (m k : ℝ) ≤ c * ((k : ℝ) + 1) := Nat.floor_le (by positivity)
    have e : (((N + 1 : ℕ) : ℝ) + 3 / 2) / (((N + 1 : ℕ) : ℝ) + 1) = c := by
      simp only [c]; push_cast; congr 1 <;> ring
    rw [e]
    have hc2 : c * ((N : ℝ) + 2) = (N : ℝ) + 5 / 2 := div_mul_cancel₀ _ (by positivity)
    refine prof_mono f z hv (by positivity) ?_ (by positivity) ?_
    · rw [one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    · have e3 : 1 / ((m k : ℝ) + 1) * c * (((N + 1 : ℕ) : ℝ) + 1) = ((N : ℝ) + 5 / 2) / ((m k : ℝ) + 1) := by
        rw [← hc2]; push_cast; ring
      rw [e3, one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      have h2 : ((N : ℝ) + 1) * ((m k : ℝ) + 1) ≤ ((N : ℝ) + 1) * (c * ((k : ℝ) + 1) + 1) := by gcongr
      have h3 : ((N : ℝ) + 1) * (c * ((k : ℝ) + 1)) = ((N : ℝ) + 5 / 2) * ((k : ℝ) + 1) - c * ((k : ℝ) + 1) := by
        rw [← hc2]; ring
      have h4 : (N : ℝ) + 5 / 2 ≤ c * ((k : ℝ) + 1) := by
        rw [← hc2]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
  calc D f z v N ≤ limsup ((fun m => upper (turned f z v) (code m (N + 1))) ∘ m) atTop :=
        limsup_le_limsup ((eventually_ge_atTop (N + 1)).mono h1)
    _ ≤ U f z v (N + 1) := by
        rw [Filter.limsup_comp]
        exact limsup_le_limsup_of_le hm

/-- **The directional reading is the reading of L8.2 in a turned coordinate.** -/
theorem reader_eq (i : Fin 4) : S16.directionalReader (S16.rectangleProfile f z) i =
    (reading (turned f z (S16.axis i))).toReal := by
  have hv : S16.axis i ≠ 0 := norm_ne_zero_iff.1 (by rw [P30.norm_axis i]; exact one_ne_zero)
  exact congrArg ENNReal.toReal (le_antisymm (limsup_shift (D_le f z hv)) (limsup_shift (U_le f z hv)))

/-- In the experiment of random size, with the shared input and all readings, all directional readings agree. -/
theorem readers_agree (hg : I01.L8_2_similarity_actual) (hc : I01.FieldCompanionExtension)
    (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (hx : IsRawChartExtraction x) (hs : IsSharedInput (inputLaw x))
    {T : CostUnits} (hTp : T.Positive) (hT : ∀ j, T.length 0 j = 1) (hl : HasSurfaceLimits x T) : ∀ᵐ ω ∂x.primary.law, ∀ᵐ z ∂(volume : Measure ℂ), ∀ i j,
      S16.directionalReader (S16.rectangleProfile (primaryCoordinate x.primary ω) z) i =
        S16.directionalReader (S16.rectangleProfile (primaryCoordinate x.primary ω) z) j := by
  have g5 : P541.Gap5 := P543.Gap5_of_P541
  have hμ : IsProbabilityMeasure (rawGermLaw x) := P555.probability_rawGermLaw hc x hx
  have hu : T.length 0 = fun _ => 1 := funext hT
  obtain ⟨c, h1⟩ := hg Ω x hx hs T hTp hl (P1445.Phi (rawGermLaw x))
    (P1445.measurable_Phi g5 _) ⟨1, fun s => P1445.squash_bound _⟩ (by rw [hu]; exact P1445.local_Phi _)
  have hax : ∀ i, (S16.axis i)⁻¹ ≠ 0 := fun i =>
    inv_ne_zero (norm_ne_zero_iff.1 (by rw [P30.norm_axis i]; exact one_ne_zero))
  have key : ∀ i, ∀ᵐ ω ∂x.primary.law, ∀ᵐ z ∂(volume : Measure ℂ),
      P1445.squash (reading (turned (primaryCoordinate x.primary ω) z (S16.axis i))) = c := by
    intro i
    filter_upwards [P543.ae_sample hc x hx (P1445.ae_swap (P1445.measurable_Phi g5 _) (h1 _ (hax i)))]
      with ω ⟨w, hw⟩
    filter_upwards [hw] with z hz
    rw [← hz, P1445.Phi]
    exact congrArg _ (P1445.rho_eq _ _ _ (P1445.regauge_chart (g := recentering (S16.axis i)⁻¹ z) (hax i)
      (P543.sampleOf x ω w) (primaryCoordinate x.primary ω) fun _ _ => rfl)).symm
  filter_upwards [ae_all_iff.2 key] with ω hω
  filter_upwards [ae_all_iff.2 hω] with z hz i j
  rw [reader_eq, reader_eq, P1445.squash_injective ((hz i).trans (hz j).symm)]

end CriticalFK.P1385

#print axioms CriticalFK.P1385.reader_eq
#print axioms CriticalFK.P1385.readers_agree
