import CriticalFK.P1302Codes

/-! P1302: the peeling product from four facts: mass of a code, no forgotten step, sum of the
weights of the codes of one key, number of possible places. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1302
open I01

/-- The mass of a finite tree of callers in ONE critical disk with fresh numbers. -/
def FanMass : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (A : Finset (List ℕ)) (E : List ℕ → List ℕ) (L : List ℕ → ℕ)
    (src tgt : List ℕ → Bool) (o : List ℕ → CallerCode), [] ∈ A →
    (∀ a i, a ++ [i] ∈ A ↔ a ∈ A ∧ i ∈ E a) → (∀ a ∈ A, ∀ i ∈ E a, i < L a) →
    S48.fanLaw n {v | ∃ J, joinedDisk v.1.2 = some J ∧ ∀ a ∈ A, ∃ d,
      stepCaller (S48.seeded J v.2) (S48.startCaller J v.2 none) a = some d ∧
        codeOf (S48.seeded J v.2) d (L a) (E a) (src a) (tgt a) = o a} ≤ ∏ a ∈ A, callerMass (o a)

/-- The mass of a chart with a given code. -/
def PeelingMass : Prop :=
  ∀ c : FiniteChartCode, c.Separable → P1118.TerminalsOnce c →
    ∃ C P₀ : ℝ, ∀ P ≥ P₀, ∀ (K : ℝ) (m : MosaicMarks) (k : RawChartKey c) (s : List (ℕ × ℕ))
      (o : ChartOutcome), 1 ≤ K →
      ∑' l, pairLaw P (ShadowAt c K P m k l s o) ≤ ENNReal.ofReal C * chartMass P o

/-- Good charts forget nothing. -/
def AllFilled : Prop :=
  ∀ (c : FiniteChartCode) (K P : ℝ) (x : PalmSample) (m : MosaicMarks), c.Separable → 1 ≤ K →
    1 < P → c.Realized x P m → Proper c x P m → InBounds c K P x m → Filled c x P m

/-- Codes of the good charts with key k, places s and N steps. -/
def Codes (c : FiniteChartCode) (K P : ℝ) (m : MosaicMarks) (k : RawChartKey c) (s : List (ℕ × ℕ))
    (N : ℕ) : Set ChartOutcome :=
  {o | totalSteps o = N ∧ ∃ x, Fits c K P m k s x ∧ chartCode c x P m = o}

/-- Inverse size of the mark cell of one key: a cut of a clock has room `1/peelingTime P`,
a cut of a ring has room `1/P`. -/
def markUnit (c : FiniteChartCode) (P : ℝ) : ℝ :=
  F05.peelingTime P ^ clockMarks c * P ^ ringMarks c

/-- The weights of the codes of one key sum up to the envelope; each forgotten step costs a factor. -/
def WeightSum : Prop :=
  ∀ c : FiniteChartCode, c.Separable → P1118.TerminalsOnce c → ∀ K : ℝ, 1 ≤ K →
    ∃ C P₀ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ P ≥ P₀, ∀ (k : RawChartKey c) (s : List (ℕ × ℕ))
      (m : MosaicMarks) (N : ℕ), MarksSeparate (mosaicRequests c.key.requests) m →
      ∑' o : Codes c K P m k s N, chartMass P o ≤ ENNReal.ofReal (C * θ ^ (N - keySteps c k)) *
        (ENNReal.ofReal (markUnit c P) * envelope c P k)

/-- The places of the cuts are fixed by the key up to the forgotten steps. -/
def PlacesFew : Prop :=
  ∀ c : FiniteChartCode, c.Separable → ∃ C d : ℕ, ∀ (K P : ℝ) (k : RawChartKey c) (N : ℕ),
    1 ≤ K → 1 < P →
    ((∃ s m, (Codes c K P m k s N).Nonempty) → keySteps c k ≤ N) ∧
    {s | ∃ m, (Codes c K P m k s N).Nonempty}.encard ≤ (C * (N - keySteps c k + 1) ^ d : ℕ)

theorem geometric_moment {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (C : ℝ) (B d n : ℕ) :
    ∃ D : ℝ, ∑' N : ℕ, (if n ≤ N then ((B * (N - n + 1) ^ d : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal (C * θ ^ (N - n)) else 0) ≤ ENNReal.ofReal D ∧
      D = ∑' g : ℕ, (B * (g + 1 : ℕ) ^ d : ℕ) * (|C| * θ ^ g) := by
  refine ⟨_, ?_, rfl⟩
  have hs : Summable fun g : ℕ => ((B * (g + 1 : ℕ) ^ d : ℕ) : ℝ) * (|C| * θ ^ g) := by
    have h2 : Summable fun g : ℕ => ((g + 1 : ℕ) : ℝ) ^ d * θ ^ g := by
      by_cases hθ : θ = 0
      · refine summable_of_ne_finset_zero (s := {0}) fun g hg => ?_
        simp only [Finset.mem_singleton] at hg
        simp [hθ, hg]
      have h3 := (summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one d
        (r := θ) (by rwa [Real.norm_of_nonneg h0]))
      refine (h3.mul_left θ⁻¹).congr fun g => ?_
      rw [pow_succ]; field_simp
    refine (h2.mul_left (B * |C|)).congr fun g => ?_
    push_cast; ring
  rw [ENNReal.ofReal_tsum_of_nonneg (fun g => by positivity) hs]
  have hinj : Function.Injective fun g : ℕ => g + n := add_left_injective n
  rw [← hinj.tsum_eq (f := fun N : ℕ => if n ≤ N then ((B * (N - n + 1) ^ d : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal (C * θ ^ (N - n)) else 0)]
  · refine ENNReal.tsum_le_tsum fun g => ?_
    simp only [Nat.le_add_left, ite_true, Nat.add_sub_cancel]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg (B * (g + 1) ^ d)), ENNReal.ofReal_natCast]
    gcongr
    exact le_abs_self C
  · intro N hN
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hN
    exact ⟨N - n, Nat.sub_add_cancel hN.1⟩

/-- THE PEELING PRODUCT from the pieces. -/
theorem peeling_of (h₁ : PeelingMass) (h₂ : AllFilled) (h₃ : WeightSum) (h₄ : PlacesFew)
    (c : FiniteChartCode) (hc : c.Separable) (ht : P1118.TerminalsOnce c) (K : ℝ) (hK : 1 ≤ K) :
    ∃ C P₀ : ℝ, ∀ P ≥ P₀, ∀ k : RawChartKey c,
      ∑' s, ⨆ m : {m // MarksSeparate (mosaicRequests c.key.requests) m},
        ∑' l, pairLaw P (Shadow c K P m.1 k l s) ≤
          ENNReal.ofReal C * (ENNReal.ofReal (markUnit c P) * envelope c P k) := by
  obtain ⟨C₁, P₁, h1⟩ := h₁ c hc ht
  obtain ⟨C₃, P₃, θ, hθ0, hθ1, h3⟩ := h₃ c hc ht K hK
  obtain ⟨B, d, h4⟩ := h₄ c hc
  obtain ⟨D, -, hD⟩ := geometric_moment hθ0 hθ1 C₃ B d 0
  refine ⟨max C₁ 0 * D, max (max P₁ P₃) 2, fun P hP k => ?_⟩
  have hP1 : P ≥ P₁ := (le_max_left _ _).trans ((le_max_left _ _).trans hP)
  have hP3 : P ≥ P₃ := (le_max_right _ _).trans ((le_max_left _ _).trans hP)
  have hP2 : 1 < P := by have := (le_max_right _ _).trans hP; linarith
  set W := ENNReal.ofReal (markUnit c P) * envelope c P k with hW
  set T : List (ℕ × ℕ) → ℕ → ℝ≥0∞ := fun s N =>
    if (∃ m, (Codes c K P m k s N).Nonempty) then
      ENNReal.ofReal (C₃ * θ ^ (N - keySteps c k)) * W else 0 with hT
  -- fixed marks and places
  have hA : ∀ s (m : {m // MarksSeparate (mosaicRequests c.key.requests) m}),
      ∑' l, pairLaw P (Shadow c K P m.1 k l s) ≤ ENNReal.ofReal C₁ * ∑' N, T s N := by
    rintro s ⟨m, hm⟩
    let G : Set ChartOutcome := {o | ∃ x, Fits c K P m k s x ∧ chartCode c x P m = o}
    have e1 : ∀ l, pairLaw P (Shadow c K P m k l s) ≤
        ∑' o : ChartOutcome, pairLaw P (ShadowAt c K P m k l s o) := by
      intro l
      refine le_trans (measure_mono ?_) (measure_iUnion_le _)
      rintro x ⟨u, hu, hq⟩
      exact mem_iUnion.2 ⟨_, u, hu, rfl, hq⟩
    have e2 : ∀ o, ∑' l, pairLaw P (ShadowAt c K P m k l s o) ≤
        ENNReal.ofReal C₁ * G.indicator (chartMass P) o := by
      intro o
      by_cases ho : o ∈ G
      · rw [indicator_of_mem ho]; exact h1 P hP1 K m k s o hK
      · rw [indicator_of_notMem ho, mul_zero, nonpos_iff_eq_zero, ENNReal.tsum_eq_zero]
        intro l
        convert measure_empty (μ := pairLaw P)
        refine eq_empty_of_forall_notMem fun x hx => ho ?_
        obtain ⟨u, hu, hcode, -⟩ := hx
        exact ⟨setTape x u, ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.2,
          h₂ c K P _ m hc hK hP2 hu.1 hu.2.1 hu.2.2.1⟩, hcode⟩
    calc _ ≤ ∑' l, ∑' o, pairLaw P (ShadowAt c K P m k l s o) := ENNReal.tsum_le_tsum e1
      _ = ∑' o, ∑' l, pairLaw P (ShadowAt c K P m k l s o) := ENNReal.tsum_comm
      _ ≤ ∑' o, ENNReal.ofReal C₁ * G.indicator (chartMass P) o := ENNReal.tsum_le_tsum e2
      _ = ENNReal.ofReal C₁ * ∑' o, G.indicator (chartMass P) o := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal C₁ * ∑' o, ∑' N, (Codes c K P m k s N).indicator (chartMass P) o := by
          gcongr with o
          by_cases ho : o ∈ G
          · refine le_trans ?_ (ENNReal.le_tsum (totalSteps o))
            rw [indicator_of_mem ho, indicator_of_mem (show o ∈ Codes c K P m k s _ from ⟨rfl, ho⟩)]
          · rw [indicator_of_notMem ho]; exact zero_le
      _ = ENNReal.ofReal C₁ * ∑' N, ∑' o : Codes c K P m k s N, chartMass P o := by
          rw [ENNReal.tsum_comm]; simp only [tsum_subtype]
      _ ≤ _ := by
          gcongr with N
          by_cases hn : (Codes c K P m k s N).Nonempty
          · rw [hT]; dsimp only
            rw [ite_eq_left ⟨m, hn⟩]
            exact h3 P hP3 k s m N hm
          · rw [not_nonempty_iff_eq_empty.1 hn]; simp
  -- number of places
  have hB : ∀ N, ∑' s, T s N ≤ (if keySteps c k ≤ N then
      ((B * (N - keySteps c k + 1) ^ d : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (C₃ * θ ^ (N - keySteps c k)) else 0) * W := by
    intro N
    obtain ⟨hn, hcard⟩ := h4 K P k N hK hP2
    set S : Set (List (ℕ × ℕ)) := {s | ∃ m, (Codes c K P m k s N).Nonempty} with hS
    by_cases hN : keySteps c k ≤ N
    · rw [ite_eq_left hN, mul_assoc]
      have e : ∀ s, T s N = S.indicator
          (fun _ => ENNReal.ofReal (C₃ * θ ^ (N - keySteps c k)) * W) s := fun s => rfl
      simp only [e]
      rw [← tsum_subtype, ENNReal.tsum_const]
      gcongr
      have : (ENat.card S : ℕ∞) ≤ (B * (N - keySteps c k + 1) ^ d : ℕ) := hcard
      exact_mod_cast (ENat.toENNReal_mono this)
    · rw [ite_eq_right hN, zero_mul, nonpos_iff_eq_zero, ENNReal.tsum_eq_zero]
      intro s
      exact ite_eq_right fun h => hN (hn ⟨s, h⟩)
  calc _ ≤ ∑' s, ENNReal.ofReal C₁ * ∑' N, T s N :=
        ENNReal.tsum_le_tsum fun s => iSup_le (hA s)
    _ = ENNReal.ofReal C₁ * ∑' N, ∑' s, T s N := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
    _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal D * W) := by
        gcongr
        obtain ⟨D', h5, h6⟩ := geometric_moment hθ0 hθ1 C₃ B d (keySteps c k)
        rw [hD, ← h6]
        refine (ENNReal.tsum_le_tsum hB).trans ?_
        rw [ENNReal.tsum_mul_right]
        gcongr
    _ ≤ _ := by
        rw [ENNReal.ofReal_mul (le_max_right _ _), mul_assoc]
        gcongr
        exact le_max_left _ _

end CriticalFK.P1302
