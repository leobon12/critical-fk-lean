import CriticalFK.P213Chord
import CriticalFK.S10StatementsEnergy

/-! P213: U6.2e. A long cell which touches the tent crosses about `c j` separated rings around
`ζ`; each ring is blocked by its own chord with probability at least one half, and the bands of the
strip are almost independent (E6.3). Of L6.5 only the identification clause is used. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped ENNReal
namespace CriticalFK.P213
open IGBlueprint IGBlueprint.Lib

/-- **U6.2e.** -/
theorem U6_2e_of (h1 : CriticalFK.S10.L6_5_identification) : CriticalFK.S10.U6_2e := by
  intro width depth hw _
  obtain ⟨r, s, hs, hsr, hr1, hmod⟩ := model
  have hr : 0 < r := hs.trans hsr
  set ℓ := Real.log ((2 + s) / s) with hℓ
  have hℓ0 : 0 < ℓ := Real.log_pos (by rw [lt_div_iff₀ hs]; linarith)
  obtain ⟨g, hg, hfail⟩ := bands_fail (w := 2 * ℓ) (by linarith)
  set σ := 2 * ℓ + g with hσ
  have hσ0 : 0 < σ := by linarith
  set K := (2 + r) / r with hK
  have hK0 : 0 < K := by positivity
  have hKr : K * r = 2 + r := by rw [hK]; field_simp
  set L := Real.log (32 * width * K ^ 2) with hL
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨Real.exp (bandRate * (L / σ + 1)), bandRate * Real.log 2 / σ, 1 / (2 * width), Real.exp_pos _,
    by have := bandRate_pos; positivity, by positivity, ?_⟩
  intro c ζ hζ t ht ht0 j
  have hwt : 2 * width * t ≤ 1 := by
    have := mul_le_mul_of_nonneg_left ht0 (by positivity : 0 ≤ 2 * width)
    rwa [mul_one_div_cancel (by positivity)] at this
  -- the radii
  set ρ : ℕ → ℝ := fun k => 4 * width * t * K * Real.exp (σ * k) with hρdef
  have hρ : ∀ k, 0 < ρ k := fun k => by positivity
  choose y hy hy0 using fun k => exists_targets hζ (hρ k)
  have hL65 := h1.fixed S10.round_isJordanWindow c (fun k => pt (ac ζ (-ρ k : ℝ))) y hy
  rw [← map_toDisc hζ (c * S10.heightGap)] at hL65
  have hL65' := ae_of_ae_map (measurable_toDisc hζ _).aemeasurable hL65
  choose F hFm hFP hFae using fun k => one_chord hr hs hmod hζ (hρ k) c (hy0 k)
  set m := ⌊(j * Real.log 2 - L) / σ⌋₊ with hm
  have hmk : ∀ k : ℕ, k < m → σ * k < j * Real.log 2 - L := by
    intro k hk
    have h2 : 0 < m := by omega
    have h3 : (m : ℝ) ≤ (j * Real.log 2 - L) / σ := Nat.floor_le (by
      by_contra hn
      push Not at hn
      rw [hm, Nat.floor_of_nonpos hn.le] at h2
      exact lt_irrefl _ h2)
    have h4 : (k : ℝ) < (j * Real.log 2 - L) / σ := lt_of_lt_of_le (by exact_mod_cast hk) h3
    rwa [lt_div_iff₀ hσ0, mul_comm] at h4
  have hloghρ : ∀ k, Real.log (ρ k) = Real.log (4 * width * t * K) + σ * k := fun k => by
    rw [hρdef]; simp only []
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  -- the measurable event in which every ring is open
  set T : Fin m → Set (Fld P07.strip) := fun i =>
    {f | restrictField (P07.band (2 * ℓ) (Real.log (ρ i) - ℓ)) f ∈ F i} with hT
  have hbound : P07.stripLaw (⋂ i, T i) ≤ ENNReal.ofReal (Real.exp (-bandRate * m)) := by
    have := hfail m (fun i => Real.log (ρ i) - ℓ) (fun i i' hii => by
        show Real.log (ρ i) - ℓ + 2 * ℓ + g ≤ Real.log (ρ i') - ℓ
        rw [hloghρ, hloghρ]
        have : ((i : ℕ) : ℝ) + 1 ≤ ((i' : ℕ) : ℝ) := by exact_mod_cast (Fin.lt_def.1 hii)
        have := mul_le_mul_of_nonneg_left this hσ0.le
        rw [hσ] at this ⊢
        linarith) (fun i => F i) (fun i => hFm i) (fun i => hFP i)
    refine le_trans (le_of_eq (congrArg _ ?_)) this
    ext f; simp [hT]
  -- the bad event of the disc is almost surely inside
  have hae : ∀ᵐ f ∂P07.stripLaw, S10.LongTentContact width depth ζ t j c (toDisc ζ (c * S10.heightGap) f) → f ∈ ⋂ i, T i := by
    filter_upwards [hL65', ae_all_iff.2 hFae] with f hid hch hlong
    refine mem_iInter.2 fun i => ?_
    by_contra hni
    obtain ⟨n, hn, ⟨z, hzc, -, hzζ, -⟩, hdiam⟩ := hlong
    set A := S10.halfLayer dWin c (toDisc ζ (c * S10.heightGap) f)
    set S := points (S10.cell dWin A n)
    obtain ⟨hSc, hSD, hSne⟩ := cell_shape hn (hid.2.2.1 n hn).1
    have hSD' : S ⊆ D := fun z hz => (hSD hz).1
    -- a point near `ζ`
    obtain ⟨u, hu, hzu⟩ := Metric.mem_closure_iff.1 hzc (width * t) (by positivity)
    have huζ : dist u ζ < 2 * width * t := by
      have := dist_triangle u z ζ
      rw [dist_comm u z] at this; linarith
    -- a point far from `ζ`
    obtain ⟨v, hv, hvζ⟩ : ∃ v ∈ S, (2 : ℝ) ^ j * t / 4 ≤ dist v ζ := by
      by_contra hn'
      push Not at hn'
      have h2 : closure S ⊆ closedBall ζ ((2 : ℝ) ^ j * t / 4) :=
        closure_minimal (fun v hv => (hn' v hv).le) isClosed_closedBall
      have h3 := (Metric.diam_mono h2 isBounded_closedBall).trans (Metric.diam_closedBall (by positivity))
      have : 0 < (2 : ℝ) ^ j * t := by positivity
      linarith
    have hu1 : ‖ca ζ u‖ < 2 * width * t := by
      have h2 : 1 ≤ ‖ζ + u‖ := by
        have h3 : ‖ζ + ζ‖ ≤ ‖ζ + u‖ + ‖ζ - u‖ := by
          rw [show ζ + ζ = (ζ + u) + (ζ - u) by ring]; exact norm_add_le _ _
        rw [← two_mul, norm_mul, hζ, ← dist_eq_norm, dist_comm ζ u] at h3
        norm_num at h3
        linarith
      rw [norm_ca]
      exact (div_le_self dist_nonneg h2).trans_lt huζ
    have hv1 : (2 : ℝ) ^ j * t / 8 ≤ ‖ca ζ v‖ := by
      have hvD : ‖v‖ < 1 := by simpa [D] using hSD' hv
      have h2 : ‖ζ + v‖ ≤ 2 := (norm_add_le _ _).trans (by rw [hζ]; linarith)
      have h3 : 0 < ‖ζ + v‖ := norm_pos_iff.2 (ca_den hζ hvD)
      rw [norm_ca, le_div_iff₀ h3]
      have : 0 ≤ (2 : ℝ) ^ j * t / 8 := by positivity
      nlinarith
    obtain ⟨w, hwS, hwt'⟩ := hch i hni S hSc hSD' u hu v hv (by
        have h2 : 4 * width * t * K ≤ ρ i := le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
        have h3 := mul_le_mul_of_nonneg_right h2 hr.le
        have h4 : 4 * width * t * K * r = 4 * width * t * (2 + r) := by rw [mul_assoc _ K r, hKr]
        have h5 := mul_lt_mul_of_pos_right hu1 (by linarith : 0 < 2 + r)
        have h6 : 0 < 2 * width * t * (2 + r) := by positivity
        nlinarith) (by
        have h2 : Real.exp (σ * (i : ℕ)) * (32 * width * K ^ 2) < 2 ^ j := by
          have h3 := Real.exp_lt_exp.2 (hmk i i.2)
          rw [Real.exp_sub, hL, Real.exp_log (by positivity), mul_comm (j : ℝ), Real.exp_mul (Real.log 2), Real.exp_log two_pos,
            Real.rpow_natCast, lt_div_iff₀ (by positivity)] at h3
          exact h3
        have h4 : ρ i * (2 + r) = (Real.exp (σ * (i : ℕ)) * (32 * width * K ^ 2)) * (t / 8 * r) := by
          rw [hρdef]; simp only []; rw [← hKr]; ring
        rw [h4]
        have h5 := mul_lt_mul_of_pos_right h2 (by positivity : 0 < t / 8 * r)
        have h6 := mul_le_mul_of_nonneg_right hv1 hr.le
        calc _ < _ := h5
          _ = (2 : ℝ) ^ j * t / 8 * r := by ring
          _ ≤ _ := h6)
    rw [hid.1 i] at hwt'
    obtain ⟨w', hw', he⟩ := hwt'
    rw [OnePoint.coe_injective he] at hw'
    exact (hSD hwS).2 hw'
  rw [disc_apply hζ]
  refine (measure_mono_ae (hae.mono fun f hf => hf)).trans (hbound.trans (ENNReal.ofReal_le_ofReal ?_))
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hfl : (j * Real.log 2 - L) / σ < m + 1 := Nat.lt_floor_add_one _
  have hfl' := mul_le_mul_of_nonneg_left hfl.le bandRate_pos.le
  have e : (j * Real.log 2 - L) / σ = Real.log 2 / σ * j - L / σ := by ring
  rw [e] at hfl'
  have e2 : bandRate * Real.log 2 / σ = bandRate * (Real.log 2 / σ) := by ring
  rw [e2]
  nlinarith

end CriticalFK.P213
