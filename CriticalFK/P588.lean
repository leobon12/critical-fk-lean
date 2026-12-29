import CriticalFK.I01StatementsActual11

/-! P588, part 1: the number of address codes (p.210). The mass of all codes is a sum over
tag tables, over the three dimensions (polynomially many) and over the total count. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P588
open I01 I01.AddressFrame

section Counting
variable {d : ℕ} (f : AddressFrame d) (w : TagTable d f.scales.J)

theorem links_le {J : ℕ} (w : TagTable d J) : w.links ≤ (J+1) * d := by
  have h := Finset.card_le_univ w.linkSet
  simpa [TagTable.links] using h

variable {f w} in
theorem dims_chunk {c : f.Code w} (q : f.Assignment w c) :
    (dims q).1 ≤ (d + w.links) * (d + w.links) := by
  have h := Finset.card_le_univ (chunkSet (leavesOf q))
  simpa [dims] using h

variable {f w} in
/-- The corrected count of tests (reader H12). -/
theorem dims_test {c : f.Code w} (q : f.Assignment w c) :
    (dims q).2.1 ≤ (d + w.links) * (f.scales.J + 1) := by
  have h := Finset.card_le_univ (testSet (f := f) (graphOf q))
  simpa [dims] using h

theorem indices_card {m H budget : ℕ} (q : S21.ExactAssignment m H budget) :
    q.indices.card ≤ m := by
  have h : q.indices.map Function.Embedding.some ⊆ Finset.univ.image q.forced := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨e, he⟩ := (Finset.mem_filter.mp hk).2
    exact Finset.mem_image.mpr ⟨e, Finset.mem_univ _, he⟩
  have h1 := (Finset.card_le_card h).trans Finset.card_image_le
  simpa using h1

variable {f w} in
theorem dims_forced {c : f.Code w} (q : f.Assignment w c) : (dims q).2.2 ≤ w.links :=
  indices_card q

/-- A common bound for the three dimensions. -/
def side (d J : ℕ) : ℕ := (d * (J+2)) ^ 2 + 1

def box (d J : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Finset.range (side d J) ×ˢ Finset.range (side d J) ×ˢ Finset.range (side d J)

variable {f w} in
theorem dims_mem (hd : 0 < d) {c : f.Code w} (q : f.Assignment w c) :
    dims q ∈ box d f.scales.J := by
  have hl := links_le w
  have h1 := dims_chunk q
  have h2 := dims_test q
  have h3 := dims_forced q
  have hn : d + w.links ≤ d * (f.scales.J+2) := by nlinarith
  have hJ : f.scales.J + 1 ≤ d * (f.scales.J+2) := by nlinarith
  have hM : 1 ≤ d * (f.scales.J+2) := by nlinarith
  have k1 := h1.trans (Nat.mul_le_mul hn hn)
  have k2 := h2.trans (Nat.mul_le_mul hn hJ)
  have k3 : (dims q).2.2 ≤ d * (f.scales.J+2) * (d * (f.scales.J+2)) := by nlinarith
  simp only [box, side, Finset.mem_product, Finset.mem_range, pow_two]
  exact ⟨by omega, by omega, by omega⟩

theorem countMass_zero (hd : 0 < d) (δ : ℕ × ℕ × ℕ) (hδ : δ ∉ box d f.scales.J)
    (ρ lambda A a Cp Cs : ℝ) (v : ℕ) :
    countMassAt (f.family w δ) ρ lambda A a Cp Cs 0 v = 0 := by
  refine Finset.sum_eq_zero fun c _ => ?_
  have h : f.admissible w δ c = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun q hq => hδ ?_
    rw [← (Finset.mem_filter.mp hq).2.1]
    exact dims_mem hd q
  have : IsEmpty (Fin ((f.family w δ).assignments 0 c)) :=
    ⟨fun i => by
      have hi : i.val < (f.admissible w δ c).card := i.isLt
      simp [h] at hi⟩
  exact Finset.sum_of_isEmpty _

/-- All codes: tag tables times dimensions times the sum over the total count. -/
theorem totalMass_le (hd : 0 < d) (lambda A a Cp Cs : ℝ) (X : ℝ≥0∞)
    (hX : ∀ w, f.Proper w → ∀ δ, ∑' v : ℕ,
      countMassAt (f.family w δ) f.offset lambda A a Cp Cs 0 v ≤ X) :
    f.totalMass lambda A a Cp Cs ≤
      (Fintype.card (TagTable d f.scales.J) : ℝ≥0∞) * ((side d f.scales.J : ℝ≥0∞) ^ 3 * X) := by
  unfold AddressFrame.totalMass
  have h1 : ∀ w ∈ Finset.univ.filter f.Proper, ∑' (δ : ℕ × ℕ × ℕ) (v : ℕ),
      countMassAt (f.family w δ) f.offset lambda A a Cp Cs 0 v ≤
        (side d f.scales.J : ℝ≥0∞) ^ 3 * X := by
    intro w hw
    rw [tsum_eq_sum (s := box d f.scales.J) fun δ hδ => by
      simp [countMass_zero f w hd δ hδ]]
    refine (Finset.sum_le_card_nsmul _ _ X fun δ _ => hX w (Finset.mem_filter.mp hw).2 δ).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_left ?_ _ |>.trans le_rfl
    simp only [box, Finset.card_product, Finset.card_range]
    push_cast
    exact le_of_eq (by ring)
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [nsmul_eq_mul]
  gcongr
  exact Finset.card_le_univ _

end Counting

/-! ### The sum over the total count -/

/-- Below 1/4 the errors are absorbed by the term `-(V-M)₊/2`. -/
theorem exponent_le {ε V M : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1/4) :
    -(1/2 : ℝ) * max (V - M) 0 + ε * V ≤ 2 * ε * M - ε * V := by
  rcases le_total (V - M) 0 with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

theorem geometric_lt {ε : ℝ} (hε : 0 < ε) {R : ℕ} (hR : 2 ≤ R) :
    (1 - ENNReal.ofReal (Real.exp (-(ε * Real.log R))))⁻¹ < ∞ := by
  have hl : 0 < Real.log R := Real.log_pos (by exact_mod_cast hR)
  have h : ENNReal.ofReal (Real.exp (-(ε * Real.log R))) < 1 := by
    rw [ENNReal.ofReal_lt_one, Real.exp_lt_one_iff]
    have := mul_pos hε hl
    linarith
  rw [ENNReal.inv_lt_top]
  exact tsub_pos_of_lt h

theorem sum_counts {ε C aPlus bMinus b N ε₁ err : ℝ} {d R : ℕ}
    (hε1 : ε ≤ 1/4) (hN : 0 ≤ N) (hR : 2 ≤ R)
    (he : ε₁ + err ≤ ε) (hε0 : 0 ≤ ε) (m : ℕ → ℝ≥0∞)
    (hm : ∀ v : ℕ, m v ≤ ENNReal.ofReal (Real.exp
      (S22.addressExponent C d aPlus bMinus b N (Real.log R * v) +
        ε₁ * (N + Real.log R * v) + err * (N + Real.log R * v)))) :
    ∑' v, m v ≤ ENNReal.ofReal (Real.exp
      ((C + d * ((aPlus - 1) + (b - bMinus)) + 1/4 * d * (b - 1) + ε * (1 + 4 * d * b)) * N)) *
        (1 - ENNReal.ofReal (Real.exp (-(ε * Real.log R))))⁻¹ := by
  have hl : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ R))
  rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun v => (hm v).trans ?_
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_nat_mul, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have hV : 0 ≤ Real.log R * v := by positivity
  have h1 := exponent_le (V := Real.log R * v) (M := 2 * d * b * N) hε0 hε1
  have h2 : (ε₁ + err) * (N + Real.log R * v) ≤ ε * (N + Real.log R * v) :=
    mul_le_mul_of_nonneg_right he (by linarith)
  unfold S22.addressExponent
  linarith

/-! ### Polynomials against exponentials -/

theorem eventually_poly (K q κ : ℝ) (hκ : 0 < κ) (hK : 0 ≤ K) :
    ∀ᶠ N : ℕ in atTop, K * (q * N) ^ 6 ≤ Real.exp (κ * N) := by
  have h := (isLittleO_pow_exp_pos_mul_atTop (k := 6) hκ).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hc : (0:ℝ) < 1 / (K * q^6 + 1) := by positivity
  filter_upwards [h.def hc] with N hN
  simp only [Function.comp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hN
  rw [abs_of_nonneg (by positivity)] at hN
  have hp : 0 < K * q^6 + 1 := by positivity
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hp] at hN
  have h6 : (0:ℝ) ≤ (N:ℝ)^6 := by positivity
  calc K * (q * N) ^ 6 = (N:ℝ)^6 * (K * q^6) := by ring
    _ ≤ (N:ℝ)^6 * (K * q^6 + 1) := by nlinarith
    _ ≤ _ := hN

theorem side_le {d J : ℕ} {β N : ℝ} (hN : 1 ≤ N) (hJ : (J : ℝ) ≤ β * N) :
    (side d J : ℝ) ^ 3 ≤ ((d * (β + 2) + 1) * N) ^ 6 := by
  have hd : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have h0 : (0:ℝ) ≤ d * (J+2) := by positivity
  have h1 : (d:ℝ) * (J+2) + 1 ≤ (d * (β + 2) + 1) * N := by
    have : (d:ℝ) * (J+2) ≤ d * ((β + 2) * N) := mul_le_mul_of_nonneg_left (by nlinarith) hd
    nlinarith
  have h2 : (side d J : ℝ) ≤ ((d * (β + 2) + 1) * N) ^ 2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by linarith) h1 2)
    unfold side; push_cast; nlinarith
  calc (side d J : ℝ) ^ 3 ≤ (((d * (β + 2) + 1) * N) ^ 2) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) h2 3
    _ = _ := by ring

theorem card_tables (d J : ℕ) : (Fintype.card (TagTable d J) : ℝ) =
    Real.exp ((J+1) * (d * Real.log (Fintype.card (S21.WitnessTag d)))) := by
  have : Nonempty (S21.WitnessTag d) := ⟨.failed⟩
  have h : (0:ℝ) < Fintype.card (S21.WitnessTag d) := by exact_mod_cast Fintype.card_pos
  have h1 : Fintype.card (TagTable d J) =
      (Fintype.card (S21.WitnessTag d) ^ d) ^ (J+1) := by
    simp [TagTable]
  rw [h1]
  push_cast
  rw [show ((J:ℝ)+1) = ((J+1 : ℕ) : ℝ) by push_cast; ring, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log h]

/-! ### The core: the sum over all codes at one size -/

/-- The last step in real numbers: all factors in front of the exponential are smaller than
`exp(ε' N/2)`, and the exceptional mass is at most one. -/
theorem mass_final {d J : ℕ} {β ε' N Y c₁ G : ℝ} {tot μ : ℝ≥0∞}
    (hN : 1 ≤ N) (hNε : 2 ≤ ε' * N) (hY : 0 ≤ Y) (hc₁ : 0 ≤ c₁) (hG : 0 ≤ G)
    (hJ : (J : ℝ) ≤ β * N)
    (hβ : β * (d * Real.log (Fintype.card (S21.WitnessTag d))) ≤ ε' / 8)
    (hpoly : c₁ * G * Real.exp (d * Real.log (Fintype.card (S21.WitnessTag d))) *
      ((d * (β + 2) + 1) * N) ^ 6 ≤ Real.exp (ε' / 8 * N))
    (htot : tot ≤ (Fintype.card (TagTable d J) : ℝ≥0∞) * ((side d J : ℝ≥0∞) ^ 3 *
      (ENNReal.ofReal (Real.exp Y) * ENNReal.ofReal G)))
    (hμ : μ ≤ ENNReal.ofReal c₁ * tot + ENNReal.ofReal (Real.exp (-1 * N))) :
    μ ≤ ENNReal.ofReal (Real.exp (Y + 3/4 * ε' * N)) := by
  set A := (d : ℝ) * Real.log (Fintype.card (S21.WitnessTag d)) with hA
  have hA0 : 0 ≤ A := mul_nonneg (Nat.cast_nonneg d) (Real.log_natCast_nonneg _)
  have hcast : (Fintype.card (TagTable d J) : ℝ≥0∞) * ((side d J : ℝ≥0∞) ^ 3 *
      (ENNReal.ofReal (Real.exp Y) * ENNReal.ofReal G)) = ENNReal.ofReal
        (Real.exp ((J+1) * A) * ((side d J : ℝ) ^ 3 * (Real.exp Y * G))) := by
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, ← card_tables, ENNReal.ofReal_natCast]
  have h1 : μ ≤ ENNReal.ofReal (c₁ * (Real.exp ((J+1) * A) *
      ((side d J : ℝ) ^ 3 * (Real.exp Y * G))) + Real.exp (-1 * N)) := by
    rw [ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le, ENNReal.ofReal_mul hc₁]
    refine hμ.trans ?_
    gcongr
    exact htot.trans hcast.le
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  have h2 : Real.exp ((J+1) * A) ≤ Real.exp A * Real.exp (ε' / 8 * N) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have k1 : (J:ℝ) * A ≤ β * N * A := mul_le_mul_of_nonneg_right hJ hA0
    have k2 : β * A * N ≤ ε' / 8 * N := mul_le_mul_of_nonneg_right hβ (by linarith)
    nlinarith
  have h3 := side_le (d := d) hN hJ
  have h4 : c₁ * (Real.exp ((J+1) * A) * ((side d J : ℝ) ^ 3 * (Real.exp Y * G))) ≤
      Real.exp (Y + 1/4 * ε' * N) := by
    calc c₁ * (Real.exp ((J+1) * A) * ((side d J : ℝ) ^ 3 * (Real.exp Y * G)))
        ≤ c₁ * ((Real.exp A * Real.exp (ε' / 8 * N)) *
          (((d * (β + 2) + 1) * N) ^ 6 * (Real.exp Y * G))) := by gcongr
      _ = (c₁ * G * Real.exp A * ((d * (β + 2) + 1) * N) ^ 6) *
          (Real.exp (ε' / 8 * N) * Real.exp Y) := by ring
      _ ≤ Real.exp (ε' / 8 * N) * (Real.exp (ε' / 8 * N) * Real.exp Y) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h5 : Real.exp (-1 * N) ≤ Real.exp (Y + 1/4 * ε' * N) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h6 : Real.exp (Y + 1/4 * ε' * N) * 2 ≤ Real.exp (Y + 3/4 * ε' * N) := by
    have h7 : (2:ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1:ℝ); linarith
    calc _ ≤ Real.exp (Y + 1/4 * ε' * N) * Real.exp 1 := by gcongr
      _ = Real.exp (Y + 1/4 * ε' * N + 1) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  linarith

/-- p.210 for test constants `C,c₀` and any sequence which has sparse witnesses. -/
theorem core (hR : RetainedProbability_actual) (hD : CodeDomination_actual) (hE : E11_21_actual)
    {C c₀ : ℝ} (hC : 0 < C) (hc : 0 < c₀) (ξ : ℝ) (e : S19.Exponents) (buffers : S19.Buffers)
    (B Cb aPlus bMinus : ℝ) (he : e.Admissible ξ) (hb : buffers.Admissible) (hB : 0 < B)
    (hCb : 0 < Cb) (h1 : e.a < aPlus) (h2 : aPlus < bMinus) (h3 : bMinus < e.b) :
    ∃ Cabs : ℝ, 0 < Cabs ∧ ∀ d : ℕ, 0 < d → ∀ ε' : ℝ, 0 < ε' → ∃ R : ℕ, 2 ≤ R ∧
      ∀ (s : ℕ → S20.LargeParameters) (interval : ℕ → ℕ),
        S20.AdmissibleSequence (failureScales ξ e B Cb aPlus bMinus d R) s →
        PersistentFailure (failureScales ξ e B Cb aPlus bMinus d R) buffers s interval →
        (∃ (h : ℕ) (K : ℕ → ℕ) (η α : ℕ → ℝ), SparseWitnesses C c₀
          (failureScales ξ e B Cb aPlus bMinus d R) buffers s interval h K η α) →
        ∀ᶠ n in atTop, ∃ E : Set (HelperSample × (Fin d → ℤ)),
          (1/2 : ℝ≥0∞) ≤ S20.liftedLaw (failureScales ξ e B Cb aPlus bMinus d R)
            (helperExperiment (failureScales ξ e B Cb aPlus bMinus d R) buffers s interval) n E ∧
          ((helperLaw d (s n).p).prod Measure.count) E ≤ ENNReal.ofReal (Real.exp
            ((Cabs + d * ((aPlus - 1) + (e.b - bMinus)) + 1/4 * d * (e.b - 1) + ε') *
              (s n).N)) := by
  obtain ⟨slope, hslope, R₁, hR⟩ := hR
  obtain ⟨A, a, hA, ha, hD⟩ := hD C c₀ hC hc
  have hD := hD ξ e B Cb aPlus bMinus hB he h1 h2 h3 hCb
  have hsh : ∀ x y z : ℝ, ∃ S : ℝ, 0 ≤ S ∧ (ShellExponents x y z → ∀ d : ℕ, 0 < d →
      ∃ R₀ : ℕ, 64 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R → ∃ (Cpath : ℝ) (C₁ : ℝ≥0∞), C₁ < ∞ ∧
      ∀ tolerance base slope : ℝ, 0 < tolerance → ∀ h : ℕ,
        let c := failureScales ξ e B Cb aPlus bMinus d R
        ∀ (s : ℕ → S20.LargeParameters) (K : ℕ → ℕ) (η α : ℕ → ℝ), S20.AdmissibleSequence c s →
          S20.SlowStride c s K → S21.UniformError η → S21.UniformError α →
        ∀ A₀ : ℝ, ∀ᶠ n in atTop, ∀ interval, ∀ φ < K n, ∀ U ∈ Set.Ico 0 (s n).T,
          let f := addressFrame c (s n) interval (K n) h φ U tolerance base slope (η n)
          ((helperLaw d (s n).p).prod Measure.count) (retainedEvent c (s n) f C c₀ (α n)) ≤
            C₁ * f.totalMass x A a Cpath S + ENNReal.ofReal (Real.exp (-A₀ * (s n).N))) := by
    intro x y z
    by_cases h : ShellExponents x y z
    · obtain ⟨S, hS, hS'⟩ := hD x y z h
      exact ⟨S, hS, fun _ => hS'⟩
    · exact ⟨0, le_rfl, fun h' => absurd h' h⟩
  choose Cshell hCs0 hCs using hsh
  obtain ⟨Cabs, hCabs, hE⟩ := hE ξ e B Cb aPlus bMinus A a slope Cshell hB he h1 h2 h3 hA ha
    hslope hCs0
  have hb1 : 1 < e.b := he.2.2.2.2.2.2.2.1.trans he.2.2.2.2.2.2.2.2.1
  have ha1 : 1 < aPlus := he.2.2.2.2.2.2.2.1.trans h1
  refine ⟨Cabs, hCabs, fun d hd ε' hε' => ?_⟩
  have hd0 : (0:ℝ) ≤ d := Nat.cast_nonneg d
  -- the error of (11.21)
  obtain ⟨ε, hε0, hε4, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧ ε * (1 + 4 * d * e.b) ≤ ε' / 4 := by
    have hq : 0 < 1 + 4 * d * e.b := by nlinarith [mul_nonneg hd0 (by linarith : (0:ℝ) ≤ e.b)]
    refine ⟨min (1/4) (ε' / 4 / (1 + 4 * d * e.b)), by positivity, min_le_left _ _, ?_⟩
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hq.le).trans
      (div_mul_cancel₀ _ hq.ne').le
  obtain ⟨lambda, θ, β, tolerance, hshell, htol, R₂, hR₂, hE⟩ := hE d hd (ε/2) (by linarith)
  obtain ⟨R₃, hR₃, hD⟩ := hCs lambda θ β hshell d hd
  -- `R` is so large that the tags cost little
  set LA := (d : ℝ) * Real.log (Fintype.card (S21.WitnessTag d)) with hLA
  have hLA0 : 0 ≤ LA := mul_nonneg hd0 (Real.log_natCast_nonneg _)
  obtain ⟨R₄, hR₄⟩ : ∃ R₄ : ℕ, ∀ R : ℕ, R₄ ≤ R → 8 * e.b * LA / ε' ≤ Real.log R :=
    eventually_atTop.mp ((Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (8 * e.b * LA / ε'))
  obtain ⟨R, hRdef⟩ : ∃ R, R = max (max R₁ R₂) (max R₃ R₄) := ⟨_, rfl⟩
  have k1 : R₁ ≤ R := by rw [hRdef]; exact (le_max_left _ _).trans (le_max_left _ _)
  have k2 : R₂ ≤ R := by rw [hRdef]; exact (le_max_right _ _).trans (le_max_left _ _)
  have k3 : R₃ ≤ R := by rw [hRdef]; exact (le_max_left _ _).trans (le_max_right _ _)
  have k4 : R₄ ≤ R := by rw [hRdef]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hR2 : 2 ≤ R := by omega
  have hlog : 0 < Real.log R := Real.log_pos (by exact_mod_cast hR2)
  have hβ : e.b / Real.log R * LA ≤ ε' / 8 := by
    have := (div_le_iff₀ hε').mp (hR₄ R k4)
    rw [div_mul_eq_mul_div, div_le_iff₀ hlog]
    linarith
  obtain ⟨Cpath, C₁, hC₁, hD⟩ := hD R k3
  refine ⟨R, hR2, fun s interval hs hf hsp => ?_⟩
  obtain ⟨h, K, η, α, hsp⟩ := hsp
  obtain ⟨base, hbase⟩ := hR C c₀ hC hc _ buffers s interval hb hs hf k1
  have hret := hbase h K η α hsp tolerance
  have hslow : S20.SlowStride (failureScales ξ e B Cb aPlus bMinus d R) s K := hsp.1
  have hη := hsp.2.1
  have hα := hsp.2.2.1
  have hdom := hD tolerance base slope htol h s K η α hs hslow hη hα 1
  obtain ⟨err, herr, hcount⟩ := hE R k2 base Cpath h s K η hs hslow hη
  -- the constant of the geometric series
  have hGtop := geometric_lt hε0 hR2
  set Gi := (1 - ENNReal.ofReal (Real.exp (-(ε * Real.log R))))⁻¹ with hGi
  have hNtop : Tendsto (fun n => (s n).N) atTop atTop := hs.2.2.2.1
  have hNreal : Tendsto (fun n => ((s n).N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hNtop
  have hpoly := hNtop.eventually (eventually_poly (C₁.toReal * Gi.toReal * Real.exp LA)
    (d * (e.b / Real.log R + 2) + 1) (ε'/8) (by linarith) (by positivity))
  filter_upwards [hret, hdom, hcount, hpoly, hNreal.eventually_ge_atTop 1,
    hNreal.eventually_ge_atTop (2/ε'), herr.2.eventually_le_const (show (0:ℝ) < ε/2 by linarith)]
    with n hret hdom hcount hpoly hN1 hN2 herrn
  obtain ⟨φ, hφ, U, hU, hhalf⟩ := hret
  refine ⟨_, hhalf, ?_⟩
  have hdom := hdom (interval n) φ hφ U hU
  have hcount := hcount (interval n) φ hφ U hU
  set f := addressFrame (failureScales ξ e B Cb aPlus bMinus d R) (s n) (interval n) (K n) h φ U
    tolerance base slope (η n) with hfdef
  have hN0 : (0:ℝ) ≤ (s n).N := Nat.cast_nonneg _
  set Y := (Cabs + d * ((aPlus - 1) + (e.b - bMinus)) + 1/4 * d * (e.b - 1) +
    ε * (1 + 4 * d * e.b)) * ((s n).N : ℝ) with hYdef
  have hY : 0 ≤ Y := by
    have q1 : 0 ≤ (d:ℝ) * ((aPlus - 1) + (e.b - bMinus)) := mul_nonneg hd0 (by linarith)
    have q2 : 0 ≤ 1/4 * (d:ℝ) * (e.b - 1) := mul_nonneg (by linarith) (by linarith)
    have q3 : 0 ≤ ε * (1 + 4 * d * e.b) := mul_nonneg hε0.le
      (by nlinarith [mul_nonneg hd0 (by linarith : (0:ℝ) ≤ e.b)])
    exact mul_nonneg (by linarith) hN0
  have htot := totalMass_le f hd lambda A a Cpath (Cshell lambda θ β)
    (ENNReal.ofReal (Real.exp Y) * Gi) fun w hw δ =>
      sum_counts (ε₁ := ε/2) (err := err n) hε4 hN0 hR2 (by linarith) hε0.le _ (hcount w hw δ)
  have hGr : ENNReal.ofReal Gi.toReal = Gi := ENNReal.ofReal_toReal hGtop.ne
  have hCr : ENNReal.ofReal C₁.toReal = C₁ := ENNReal.ofReal_toReal hC₁.ne
  have hJ : (f.scales.J : ℝ) ≤ e.b / Real.log R * (s n).N := by
    have : (0:ℝ) ≤ e.b * (s n).N / Real.log R := by
      have : 0 ≤ e.b := by linarith
      positivity
    refine (Nat.floor_le this).trans (le_of_eq ?_)
    ring
  have hfin := mass_final (d := d) (J := f.scales.J) (ε' := ε') (Y := Y)
    (tot := f.totalMass lambda A a Cpath (Cshell lambda θ β))
    (μ := ((helperLaw d (s n).p).prod Measure.count) (retainedEvent
      (failureScales ξ e B Cb aPlus bMinus d R) (s n) f C c₀ (α n)))
    (c₁ := C₁.toReal) (G := Gi.toReal) hN1 (by rwa [div_le_iff₀' hε'] at hN2) hY
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg hJ hβ hpoly (by rw [hGr]; exact htot)
    (by rw [hCr]; exact hdom)
  refine hfin.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  rw [hYdef]
  have := mul_le_mul_of_nonneg_right hε hN0
  linarith

end CriticalFK.P588
