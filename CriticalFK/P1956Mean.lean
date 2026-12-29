import CriticalFK.P1956Fibre
import CriticalFK.P1956Free
import CriticalFK.P1956Paths
import CriticalFK.P1406

/-! P1956: mean over the blocks of the scaled mass of the stages with a hit in sweep number i₀. All powers of P cancel, a factor ε is left. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1956
open I01 P1298 P1431

/-- The form at the scales of the integers Y. -/
def form (c : FiniteChartCode) (w : Fin c.firsts → ℝ) (P : ℝ) (Y : F07.IntVec c.firsts) : ℝ := ∑ i, w i * ((Y i : ℝ) / P)

theorem form_eq (c : FiniteChartCode) (w : Fin c.firsts → ℝ) (P : ℝ) (k : RawChartKey c) :
    P1923.lin c w (keyScales c P k) = form c w P k.2.2.1 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact dite_eq_left i.isLt

/-- The property of the word number i: a hit if i = i₀. -/
def prop (c : FiniteChartCode) (w : Fin c.firsts → ℝ) (i₀ : ℕ) (κ lam ε P : ℝ) (Y : F07.IntVec c.firsts) (i : ℕ) (u : List S08.RawMove) : Prop :=
  i = i₀ → lam < form c w P Y ∧ Hit P ε (κ * form c w P Y) u

def factor (i₀ : ℕ) (ε : ℝ) (i : ℕ) : ℝ := if i = i₀ then ε else 1

theorem factor_mem {i₀ : ℕ} {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (i : ℕ) : 0 ≤ factor i₀ ε i ∧ factor i₀ ε i ≤ 1 := by
  unfold factor; split_ifs <;> constructor <;> linarith

/-- Layers of all sweeps. -/
theorem prop_layer (c : FiniteChartCode) (w : Fin c.firsts → ℝ) (i₀ : ℕ) {κ lam δ : ℝ} (hκ : 0 < κ) (hl : 0 < lam) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ κ * lam / 2 → ∃ P₀ : ℝ, ∀ P ≥ P₀, 1 < P → ∀ Y i z,
      layer P δ (prop c w i₀ κ lam ε P Y i) z ≤ ENNReal.ofReal (C * factor i₀ ε i * (F05.peelingTime P / P ^ 2)) := by
  obtain ⟨C₁, hC₁, H1⟩ := layer_all hδ
  obtain ⟨C₂, hC₂, H2⟩ := layer_hit hδ (show 0 < κ * lam / 2 by positivity)
  refine ⟨C₁ + C₂, by positivity, fun ε hε hε' => ?_⟩
  obtain ⟨P₀, H2⟩ := H2 ε hε
  refine ⟨P₀, fun P hP h1 Y i z => ?_⟩
  have hP0 : 0 < P := by linarith
  have hT := peelingTime_pos h1
  have hr : 0 < F05.peelingTime P / P ^ 2 := by positivity
  by_cases hi : i = i₀
  · rw [factor, ite_eq_left hi]
    by_cases hL : lam < form c w P Y
    · refine (layer_mono (fun u hu => (hu hi).2) z).trans ((H2 P hP h1 (κ * form c w P Y) ?_ z).trans (ENNReal.ofReal_le_ofReal ?_))
      · have : κ * lam < κ * form c w P Y := by gcongr
        linarith
      · gcongr; linarith
    · have : layer P δ (prop c w i₀ κ lam ε P Y i) z = 0 := by
        simp [layer, event, prop, hi, hL]
      rw [this]; exact zero_le
  · rw [factor, ite_eq_right hi]
    refine (layer_mono (fun _ _ => trivial) z).trans ((H1 P h1 z).trans (ENNReal.ofReal_le_ofReal ?_))
    gcongr; linarith

/-- One of the factors is ε. -/
theorem factor_prod (c : FiniteChartCode) {i₀ : ℕ} (hi : i₀ < c.key.schema.sweeps) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    (∏ i : FreeSweep c, factor i₀ ε i.1.val) * ∏ b : Fin c.blocks, ∏ j : Fin (compiledLayout c b).sweeps.length, factor i₀ ε (compiledLayout c b).sweeps[j] ≤ ε := by
  have g0 := fun i => (factor_mem (i₀ := i₀) h0 h1 i).1
  have g1 := fun i => (factor_mem (i₀ := i₀) h0 h1 i).2
  have one : ∀ {ι : Type} [Fintype ι] (f : ι → ℝ) (i : ι), (∀ i, 0 ≤ f i) → (∀ i, f i ≤ 1) → ∏ i, f i ≤ f i := by
    intro ι _ f i a0 a1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact mul_le_of_le_one_right (a0 i) (Finset.prod_le_one₀ (fun _ _ => a0 _) fun _ _ => a1 _)
  have p1 : ∏ i : FreeSweep c, factor i₀ ε i.1.val ≤ 1 := Finset.prod_le_one₀ (fun _ _ => g0 _) fun _ _ => g1 _
  have p0 : 0 ≤ ∏ i : FreeSweep c, factor i₀ ε i.1.val := Finset.prod_nonneg fun _ _ => g0 _
  have q0 : ∀ b : Fin c.blocks, 0 ≤ ∏ j : Fin (compiledLayout c b).sweeps.length, factor i₀ ε (compiledLayout c b).sweeps[j] :=
    fun b => Finset.prod_nonneg fun _ _ => g0 _
  have q1 : ∀ b : Fin c.blocks, ∏ j : Fin (compiledLayout c b).sweeps.length, factor i₀ ε (compiledLayout c b).sweeps[j] ≤ 1 :=
    fun b => Finset.prod_le_one₀ (fun _ _ => g0 _) fun _ _ => g1 _
  have he : factor i₀ ε i₀ = ε := ite_eq_left rfl
  by_cases h : c.sweepRetained i₀
  · obtain ⟨b, hb⟩ := h
    obtain ⟨j, hj, hq⟩ := List.getElem_of_mem hb
    refine (mul_le_of_le_one_left (Finset.prod_nonneg fun b _ => q0 b) p1).trans ((one _ b q0 q1).trans ((one _ ⟨j, hj⟩ (fun _ => g0 _) fun _ => g1 _).trans (le_of_eq ?_)))
    change factor i₀ ε (compiledLayout c b).sweeps[j] = ε
    rw [hq, he]
  · exact (mul_le_of_le_one_right p0 (Finset.prod_le_one₀ (fun b _ => q0 b) fun b _ => q1 b)).trans
      ((one _ (⟨⟨i₀, hi⟩, h⟩ : FreeSweep c) (fun _ => g0 _) fun _ => g1 _).trans (le_of_eq he))

/-- Keys with long words and a hit in the word number i₀. -/
def hitKeys (c : FiniteChartCode) (w : Fin c.firsts → ℝ) (i₀ : ℕ) (κ lam ε δ P : ℝ) : Set (RawChartKey c) :=
  {k | k.2 ∈ goodStage c δ P (prop c w i₀ κ lam ε P) ∧ k.1 ∈ goodBlocks c δ P (prop c w i₀ κ lam ε P k.2.2.1)}

def hitTotal (c : FiniteChartCode) (w : Fin c.firsts → ℝ) (i₀ : ℕ) (κ lam ε δ P : ℝ) (a : BlockAtoms c) : ℝ≥0∞ :=
  completionScale c P * ∑' n, if (a, n) ∈ hitKeys c w i₀ κ lam ε δ P then nuisanceMass c P a n else 0

/-- All powers of P, √P and T cancel. -/
theorem powers (P T S a M B : ℝ) (hP : 1 ≤ P) (hT : 0 < T) (hS : 0 < S) (ha : 0 ≤ a) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (k s D r R : ℕ) (hr : D ≤ r + R) :
    (P ^ r)⁻¹ * (S ^ k)⁻¹ * (P ^ 2 / T) ^ s * ((a * S) ^ k * ((a * P) ^ D * (M * (T / P ^ 2) ^ s))) * (B * (P ^ R)⁻¹) ≤
      a ^ k * a ^ D * (M * B) := by
  have hP0 : 0 < P := by linarith
  have e0 : (P ^ 2 / T) ^ s * (T / P ^ 2) ^ s = 1 := by
    rw [← mul_pow, show P ^ 2 / T * (T / P ^ 2) = 1 by field_simp, one_pow]
  have e : (P ^ r)⁻¹ * (S ^ k)⁻¹ * (P ^ 2 / T) ^ s * ((a * S) ^ k * ((a * P) ^ D * (M * (T / P ^ 2) ^ s))) * (B * (P ^ R)⁻¹) =
      a ^ k * a ^ D * (M * B) * (P ^ D / P ^ (r + R)) * ((P ^ 2 / T) ^ s * (T / P ^ 2) ^ s) := by
    simp only [mul_pow, pow_add]; field_simp
  rw [e, e0, mul_one]
  exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (pow_le_pow_right₀ hP hr))

/-- **Mean of the hits.** -/
theorem hit_mean (c : FiniteChartCode) (hc : c.Separable) (w : Fin c.firsts → ℝ) {i₀ : ℕ} (hi : i₀ < c.key.schema.sweeps)
    {κ lam δ : ℝ} (hκ : 0 < κ) (hl : 0 < lam) (hδ : 0 < δ) : ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ κ * lam / 2 → ε ≤ 1 → ∃ P₀ : ℝ,
      ∀ P ≥ P₀, 1 < P → ∫⁻ a, hitTotal c w i₀ κ lam ε δ P a ∂(Measure.pi fun b => referenceBlockLaw c b P) ≤ ENNReal.ofReal (C * ε) := by
  obtain ⟨C, hC, H⟩ := prop_layer c w i₀ hκ hl hδ
  choose G hG hblock using block_event c hc
  refine ⟨(4 * Real.exp 1) ^ Fintype.card (FreeChunk c) * (4 * Real.exp 1) ^ c.firsts *
    (C ^ Fintype.card (FreeSweep c) * ∏ b, G b * C ^ (compiledLayout c b).sweeps.length), ?_, fun ε hε h1 h2 => ?_⟩
  · have := Finset.prod_pos (s := Finset.univ) fun b _ => mul_pos (hG b) (pow_pos hC (compiledLayout c b).sweeps.length)
    positivity
  obtain ⟨P₀, H⟩ := H ε hε h1
  refine ⟨P₀, fun P hP₀ hP => ?_⟩
  have := fun b => blockLaw_probability c b P
  set μ := Measure.pi fun b => referenceBlockLaw c b P
  have hT : 0 < F05.peelingTime P := peelingTime_pos hP
  set T := F05.peelingTime P with hTdef
  have hP0 : 0 < P := by linarith
  have hS : 0 < Real.sqrt P := Real.sqrt_pos.2 hP0
  have hlay := H P hP₀ hP
  have hf := fun i => (factor_mem (i₀ := i₀) hε.le h2 i).1
  let q := prop c w i₀ κ lam ε P
  let B (b : Fin c.blocks) : ℝ := G b * ∏ j : Fin (compiledLayout c b).sweeps.length, C * factor i₀ ε (compiledLayout c b).sweeps[j]
  have hB : ∀ b, 0 ≤ B b := fun b => mul_nonneg (hG b).le (Finset.prod_nonneg fun j _ => mul_nonneg hC.le (hf _))
  set K : ℝ≥0∞ := ∏ b, ENNReal.ofReal (B b * (P ^ Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) with hK
  let sh (n : NuisanceStage c) : ℝ≥0∞ := if n ∈ goodStage c δ P q then freeMass c P n else 0
  have a1 : ∀ n : NuisanceStage c, ∫⁻ a, (if (a, n) ∈ hitKeys c w i₀ κ lam ε δ P then nuisanceMass c P a n else 0) ∂μ ≤ sh n * K := by
    intro n
    let V : Set (BlockAtoms c) := {a | a ∈ goodBlocks c δ P (q n.2.1) ∧ n.2.1 ∈ completionFiber c a n.1}
    have e : ∀ a : BlockAtoms c, (if (a, n) ∈ hitKeys c w i₀ κ lam ε δ P then nuisanceMass c P a n else 0) = V.indicator (fun _ => sh n) a := by
      intro a
      rw [nuisance_free, indicator_apply]
      have e1 : (a, n) ∈ hitKeys c w i₀ κ lam ε δ P ↔ n ∈ goodStage c δ P q ∧ a ∈ goodBlocks c δ P (q n.2.1) := Iff.rfl
      have e2 : a ∈ V ↔ a ∈ goodBlocks c δ P (q n.2.1) ∧ n.2.1 ∈ completionFiber c a n.1 := Iff.rfl
      simp only [e1, e2, sh]
      by_cases b1 : n ∈ goodStage c δ P q <;> by_cases b2 : a ∈ goodBlocks c δ P (q n.2.1) <;>
        by_cases b3 : n.2.1 ∈ completionFiber c a n.1 <;> simp [b1, b2, b3]
    rw [lintegral_congr e, lintegral_indicator_const (Set.to_countable _).measurableSet]
    refine mul_le_mul_right (fibre_event c hc δ P hP (q n.2.1) B (fun b o n' d => ?_) n.1 n.2.1) _
    exact hblock b P δ hP (fun j => q n.2.1 (compiledLayout c b).sweeps[j]) (fun j => C * factor i₀ ε (compiledLayout c b).sweeps[j])
      (fun j => mul_nonneg hC.le (hf _)) (fun j z => hlay _ _ z) o n' d
  have a2 : ∫⁻ a, hitTotal c w i₀ κ lam ε δ P a ∂μ ≤ completionScale c P * ((∑' n, sh n) * K) := by
    unfold hitTotal
    rw [lintegral_const_mul _ (measurable_of_countable _), lintegral_tsum fun n => (measurable_of_countable _).aemeasurable, ← ENNReal.tsum_mul_right]
    exact mul_le_mul_right (ENNReal.tsum_le_tsum a1) _
  have a3 : K = ENNReal.ofReal ((∏ b, B b) * (P ^ ∑ b, Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) := by
    rw [hK, ← ENNReal.ofReal_prod_of_nonneg fun b _ => mul_nonneg (hB b) (by positivity)]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  have a4 : (∏ i : FreeSweep c, ENNReal.ofReal (C * factor i₀ ε i.1.val * (T / P ^ 2))) =
      ENNReal.ofReal ((∏ i : FreeSweep c, C * factor i₀ ε i.1.val) * (T / P ^ 2) ^ Fintype.card (FreeSweep c)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => mul_nonneg (mul_nonneg hC.le (hf _)) (by positivity), Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hM : 0 ≤ ∏ i : FreeSweep c, C * factor i₀ ε i.1.val := Finset.prod_nonneg fun _ _ => mul_nonneg hC.le (hf _)
  have hBB : 0 ≤ ∏ b, B b := Finset.prod_nonneg fun b _ => hB b
  refine a2.trans ((mul_le_mul_right (mul_le_mul_left (free_event c δ P hP q _ hlay) _) _).trans ?_)
  rw [a3, a4, completionScale, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
  refine ENNReal.ofReal_le_ofReal ((powers P T (Real.sqrt P) (4 * Real.exp 1) _ _ hP.le hT hS (by positivity) hM hBB _ _ _ _ _ (rank_le c)).trans ?_)
  rw [mul_assoc ((4 * Real.exp 1) ^ Fintype.card (FreeChunk c) * (4 * Real.exp 1) ^ c.firsts)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have e5 : (∏ i : FreeSweep c, C * factor i₀ ε i.1.val) * ∏ b, B b = (C ^ Fintype.card (FreeSweep c) * ∏ b, G b * C ^ (compiledLayout c b).sweeps.length) *
      ((∏ i : FreeSweep c, factor i₀ ε i.1.val) * ∏ b : Fin c.blocks, ∏ j : Fin (compiledLayout c b).sweeps.length, factor i₀ ε (compiledLayout c b).sweeps[j]) := by
    simp only [B, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  rw [e5]
  refine mul_le_mul_of_nonneg_left (factor_prod c hi hε.le h2) ?_
  exact mul_nonneg (by positivity) (Finset.prod_nonneg fun b _ => mul_nonneg (hG b).le (by positivity))

end CriticalFK.P1956
