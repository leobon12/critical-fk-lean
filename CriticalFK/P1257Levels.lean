import CriticalFK.P1257Nodes
import CriticalFK.P1257Decay
import CriticalFK.P1257Joins
import CriticalFK.I01StatementsActual11Failure

/-! P1257: no bad level at any node of one critical disk, uniformly in the window of its
perimeter (p. 178, "with B large, M0 can give arbitrarily high joint success probability over
nodes and levels"). For an arbitrary drawing `G` of the disks. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology
namespace CriticalFK.P1257
open I01 F14 S19

/-- Codes of the disks whose level `N` fails in band `k`. -/
def BadCode (G : Geometry) (ξ : ℝ) (e : Exponents) (c : Buffers) (P : ℝ) (k N : ℕ) :
    Set DiskCode :=
  {d | ∃ (q : ℕ) (y : S03.Disk q × (ℕ → Bool)), diskCode y.1 y.2 = d ∧
    ¬ BadTimeSuccess ((experiment G ξ).geometry q y) e c (S18.scale A P)
      (segmentBudget q) k N}

theorem code_perimeter {q : ℕ} (y : S03.Disk q × (ℕ → Bool)) :
    (diskCode y.1 y.2).perimeter = q := (P504.tape_pathwise q y).2.1

theorem badCode_event {G : Geometry} (hG : Drawing G) (ξ : ℝ) (e : Exponents) (c : Buffers) (P : ℝ) (k N q : ℕ) :
    diskLaw q {x | diskCode x.1 x.2 ∈ BadCode G ξ e c P k N} ≤
      diskLaw q {x | ¬ BadTimeSuccess ((experiment G ξ).geometry q x) e c (S18.scale A P)
        (segmentBudget q) k N} := by
  refine measure_mono ?_
  rintro x ⟨q', y, hy, hb⟩
  have hq : q' = q := by rw [← code_perimeter y, hy, code_perimeter x]
  subst hq
  change ¬ _
  rwa [show (experiment G ξ).geometry q' x = _ from hG.code _ _ _ hy.symm]

/-! ### All bands and all levels -/

/-- Some node of band `k`, reached before a crossing, fails at some tested level. -/
def BadLevels (G : Geometry) (ξ : ℝ) (e : Exponents) (c : Buffers) (P : ℝ) (M p : ℕ) :
    Set (S03.Disk p × (ℕ → Bool)) :=
  {x | ∃ k N : ℕ, firstLevel M k ≤ N ∧ (k + N : ℝ) ≤ (1 - e.delta) * Real.log P ∧
    ∃ a d, codeAt a (diskCode x.1 x.2) = some d ∧ Reached P k (codeLine (diskCode x.1 x.2) a) ∧
      d ∈ BadCode G ξ e c P k N}

theorem level_weight {A₀ A₁ δ : ℝ} (h0 : 0 ≤ A₀) (h1 : 0 ≤ A₁) (hδ : δ ≤ 1) {M k N : ℕ}
    (h : firstLevel M k ≤ N) :
    A₀ * Real.exp (-512 * N) * (A₁ * Real.exp ((2 + δ) * k)) ≤
      A₀ * A₁ * Real.exp (-M) * (Real.exp (-k) * Real.exp (-N)) := by
  have hk := band_le_level h
  have hM : (M:ℝ) ≤ N := by exact_mod_cast (le_max_left _ _).trans h
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hd : δ * (k:ℝ) ≤ 1 * k := mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg k)
  have hx : Real.exp (-512 * N) * Real.exp ((2 + δ) * k) ≤
      Real.exp (-M) * (Real.exp (-k) * Real.exp (-N)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc _ = A₀ * A₁ * (Real.exp (-512 * N) * Real.exp ((2 + δ) * k)) := by ring
    _ ≤ A₀ * A₁ * (Real.exp (-M) * (Real.exp (-k) * Real.exp (-N))) :=
      mul_le_mul_of_nonneg_left hx (mul_nonneg h0 h1)
    _ = _ := by ring

theorem exp_double_sum : ∃ S : ℝ, 0 < S ∧
    ∑' k : ℕ, ∑' N : ℕ, ENNReal.ofReal (Real.exp (-(k:ℝ)) * Real.exp (-(N:ℝ))) =
      ENNReal.ofReal S := by
  have hs : Summable fun k : ℕ => Real.exp (-(k:ℝ)) := Real.summable_exp_neg_nat
  have hpos : 0 < ∑' k : ℕ, Real.exp (-(k:ℝ)) :=
    hs.tsum_pos (fun k => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  refine ⟨(∑' k : ℕ, Real.exp (-(k:ℝ))) * ∑' k : ℕ, Real.exp (-(k:ℝ)), mul_pos hpos hpos, ?_⟩
  have h1 : ∀ k : ℕ, ∑' N : ℕ, ENNReal.ofReal (Real.exp (-(k:ℝ)) * Real.exp (-(N:ℝ))) =
      ENNReal.ofReal (Real.exp (-(k:ℝ))) * ENNReal.ofReal (∑' N : ℕ, Real.exp (-(N:ℝ))) := by
    intro k
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) hs, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun N => ENNReal.ofReal_mul (Real.exp_pos _).le
  simp only [h1]
  rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) hs,
    ← ENNReal.ofReal_mul hpos.le]

/-- **No bad level in one critical disk**, with probability as close to one as desired. -/
theorem levels_bound (hP : S19.ExpectedBandCounts) {G : Geometry} (hG : Drawing G) (ξ : ℝ) (e : Exponents)
    (c : Buffers) (hb : S19.BadTimeBound (experiment G ξ) e c 512 64)
    {a b C : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbC : b < C) {η : ℝ} (hη : 0 < η) :
    ∃ M₁ : ℕ, ∀ M ≥ M₁, ∀ᶠ n in atTop, ∀ p, PerimeterWindow a b n p →
      diskLaw p (BadLevels G ξ e c (C * S03.B n) M p) ≤ ENNReal.ofReal η := by
  obtain ⟨A₀, P₀, hA₀, hP₀, N₀, hbad⟩ := hb
  obtain ⟨δ₀, hδ₀, hcount⟩ := hP a b C ha hab hbC
  obtain ⟨A₁, hA₁, hcount⟩ := hcount (min 1 (δ₀/2)) ⟨by positivity, (min_le_right _ _).trans_lt
    (by linarith)⟩
  obtain ⟨S, hS, hsum⟩ := exp_double_sum
  obtain ⟨M₂, hM₂⟩ := exp_small (A₀ * A₁ * S / (4*η)) one_pos
  refine ⟨max N₀ M₂, fun M hM => ?_⟩
  have hC : 0 < C := by linarith
  have hB : Tendsto (fun n => C * S03.B n) atTop atTop :=
    P70.B_tendsto.const_mul_atTop hC
  filter_upwards [hcount, hB.eventually_ge_atTop P₀] with n hn hPn p hp
  have hP1 : 1 < C * S03.B n := hP₀.trans_le hPn
  set P := C * S03.B n
  have hsub : BadLevels G ξ e c P M p ⊆ ⋃ k : ℕ, ⋃ N : ℕ,
      {x | (firstLevel M k ≤ N ∧ (k + N : ℝ) ≤ (1 - e.delta) * Real.log P) ∧
        ∃ a d, codeAt a (diskCode x.1 x.2) = some d ∧
          Reached P k (codeLine (diskCode x.1 x.2) a) ∧ d ∈ BadCode G ξ e c P k N} := by
    rintro x ⟨k, N, h1, h2, h3⟩
    exact mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨N, ⟨h1, h2⟩, h3⟩⟩
  have hterm : ∀ k N : ℕ, diskLaw p
      {x | (firstLevel M k ≤ N ∧ (k + N : ℝ) ≤ (1 - e.delta) * Real.log P) ∧
        ∃ a d, codeAt a (diskCode x.1 x.2) = some d ∧
          Reached P k (codeLine (diskCode x.1 x.2) a) ∧ d ∈ BadCode G ξ e c P k N} ≤
      ENNReal.ofReal (A₀ * A₁ * Real.exp (-M)) *
        ENNReal.ofReal (Real.exp (-(k:ℝ)) * Real.exp (-(N:ℝ))) := by
    intro k N
    by_cases hN : firstLevel M k ≤ N ∧ (k + N : ℝ) ≤ (1 - e.delta) * Real.log P
    swap
    · simp [hN]
    simp only [hN, and_self, true_and]
    refine (node_union hp.1 (BadCode G ξ e c P k N) (ENNReal.ofReal (A₀ * Real.exp (-512 * N)))
      fun q hq => ?_).trans ?_
    · exact (badCode_event hG ξ e c P k N q).trans (hbad P hPn q k N
        ((le_max_left _ _).trans (hM.trans ((le_max_left _ _).trans hN.1)))
        ⟨hP1, hq, band_le_level hN.1, hN.2⟩)
    · refine (mul_le_mul_right (hn p hp k) _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (level_weight hA₀.le hA₁.le (min_le_left _ _) hN.1)
  calc diskLaw p (BadLevels G ξ e c P M p) ≤ _ := measure_mono hsub
    _ ≤ ∑' k : ℕ, ∑' N : ℕ, ENNReal.ofReal (A₀ * A₁ * Real.exp (-M)) *
        ENNReal.ofReal (Real.exp (-(k:ℝ)) * Real.exp (-(N:ℝ))) :=
      (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun k =>
        (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun N => hterm k N))
    _ = ENNReal.ofReal (A₀ * A₁ * Real.exp (-M) * S) := by
      simp only [ENNReal.tsum_mul_left]
      rw [hsum, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal η := by
      refine ENNReal.ofReal_le_ofReal ?_
      have h := hM₂ M ((le_max_right _ _).trans hM)
      have h2 : A₀ * A₁ * S / (4*η) * Real.exp (-1 * M) * (4*η) =
          A₀ * A₁ * Real.exp (-M) * S := by
        rw [neg_one_mul]; field_simp
      have := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ 4*η)
      linarith

#print axioms levels_bound
end CriticalFK.P1257
