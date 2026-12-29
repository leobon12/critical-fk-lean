import CriticalFK.P1431
import CriticalFK.P1955Sums
import CriticalFK.P1430First

/-! P2088: point masses. The sum of n geometric runs has no value of large mass, so one retained slice of the first stage of a block
gives small mass to every value of its discrepancy, and so does a linear form of the discrepancies of the blocks. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P2088
open I01 P1431 P1298

theorem central_sq (n : ℕ) : (Nat.centralBinom n : ℝ) ^ 2 * (2 * n + 1) ≤ 16 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.succ_mul_centralBinom_succ n
    have h' : ((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ) = 2 * (2 * n + 1) * Nat.centralBinom n := by exact_mod_cast h
    set a : ℝ := (Nat.centralBinom n : ℝ)
    set b : ℝ := (Nat.centralBinom (n + 1) : ℝ)
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have h1 : ((n : ℝ) + 1) ^ 2 * (b ^ 2 * (2 * ((n + 1 : ℕ) : ℝ) + 1)) = 4 * (2 * n + 1) * (2 * n + 3) * (a ^ 2 * (2 * n + 1)) := by
      push_cast
      linear_combination (2 * (n : ℝ) + 3) * (((n : ℝ) + 1) * b + 2 * (2 * n + 1) * a) * h'
    have h2 : 4 * (2 * (n : ℝ) + 1) * (2 * n + 3) * (a ^ 2 * (2 * n + 1)) ≤ ((n : ℝ) + 1) ^ 2 * 16 ^ (n + 1) := by
      calc _ ≤ 4 * (2 * (n : ℝ) + 1) * (2 * n + 3) * 16 ^ n := by gcongr
        _ ≤ _ := by
          rw [pow_succ (16 : ℝ)]
          have : (0 : ℝ) < 16 ^ n := by positivity
          nlinarith
    rw [← h1] at h2
    exact le_of_mul_le_mul_left h2 (by positivity)

theorem choose_sq (N s : ℕ) : (Nat.choose N s : ℝ) ^ 2 * (N + 1) ≤ 2 * 4 ^ N := by
  have he : ∀ n s : ℕ, (Nat.choose (2 * n) s : ℝ) ≤ Nat.centralBinom n := fun n s => by exact_mod_cast Nat.choose_le_centralBinom s n
  have h16 : ∀ n : ℕ, (4 : ℝ) ^ (2 * n) = 16 ^ n := fun n => by rw [pow_mul]; norm_num
  rcases Nat.even_or_odd' N with ⟨n, rfl | rfl⟩
  · have h := central_sq n
    have := he n s
    rw [h16]; push_cast
    calc _ ≤ (Nat.centralBinom n : ℝ) ^ 2 * (2 * n + 1) := by gcongr
      _ ≤ _ := by have : (0 : ℝ) < 16 ^ n := by positivity
                  linarith
  · have h := central_sq n
    have h1 : (Nat.choose (2 * n + 1) s : ℝ) ≤ 2 * Nat.centralBinom n := by
      cases s with
      | zero =>
        have : (1 : ℝ) ≤ Nat.centralBinom n := by exact_mod_cast Nat.centralBinom_pos n
        rw [Nat.choose_zero_right]; push_cast; linarith
      | succ s => rw [Nat.choose_succ_succ]; push_cast; linarith [he n s, he n (s + 1)]
    rw [pow_succ (4 : ℝ), h16]; push_cast
    calc _ ≤ (2 * (Nat.centralBinom n : ℝ)) ^ 2 * (2 * n + 1 + 1) := by gcongr
      _ ≤ 8 * ((Nat.centralBinom n : ℝ) ^ 2 * (2 * n + 1)) := by
        have : (0 : ℝ) ≤ (Nat.centralBinom n : ℝ) ^ 2 * n := by positivity
        nlinarith
      _ ≤ _ := by linarith

/-- Bound of the point masses of n + 1 runs. -/
def peak (n : ℕ) : ℝ := √(2 / ((n : ℝ) + 1))

theorem peak_lim : Tendsto peak atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  have h1 := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at h1
  exact h1

theorem peak_anti {m n : ℕ} (h : m ≤ n) : peak n ≤ peak m := by
  unfold peak; gcongr

theorem choose_half (N s : ℕ) : (Nat.choose N s : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ N ≤ ENNReal.ofReal (peak N) := by
  have e : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rw [e, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
  have h := choose_sq N s
  rw [le_div_iff₀ (by positivity), mul_pow, ← pow_mul, mul_comm N 2, pow_mul]
  have e2 : ((1 / 2 : ℝ) ^ 2) ^ N * 4 ^ N = 1 := by rw [← mul_pow]; norm_num
  have h4 : 0 < ((1 / 2 : ℝ) ^ 2) ^ N := by positivity
  calc _ = ((1 / 2 : ℝ) ^ 2) ^ N * ((Nat.choose N s : ℝ) ^ 2 * (N + 1)) := by ring
    _ ≤ ((1 / 2 : ℝ) ^ 2) ^ N * (2 * 4 ^ N) := by gcongr
    _ = 2 := by linear_combination 2 * e2

/-- A sum of n + 1 geometric runs has small point masses. -/
theorem sum_point (n s : ℕ) : ∑' t : List ℕ, (if t.sum = s then S13.chunkMass (n + 1) t else 0) ≤ ENNReal.ofReal (peak n) := by
  have e : ∀ t : List ℕ, (if t.sum = s then S13.chunkMass (n + 1) t else 0) =
      if t.length = n + 1 then (fun l => if l = s then (1 / 2 : ℝ≥0∞) ^ (n + 1 + l) else 0) t.sum else 0 := fun t => by
    by_cases h : t.length = n + 1
    · by_cases h2 : t.sum = s
      · simp only [S13.chunkMass, h, h2, ite_true, geometric_product]
      · simp only [h2, ite_false, ite_self]
    · simp only [S13.chunkMass, h, ite_false, ite_self]
  rw [tsum_congr e]
  refine (P161.lenSum_sum (n + 1) fun l => if l = s then (1 / 2 : ℝ≥0∞) ^ (n + 1 + l) else 0).le.trans ?_
  rw [tsum_eq_single s fun l hl => by rw [ite_eq_right hl, mul_zero], ite_eq_left rfl, show n + 1 + s - 1 = n + s by omega,
    show n + 1 + s = n + s + 1 by omega, pow_succ, ← mul_assoc]
  refine (mul_le_of_le_one_right zero_le (by simp)).trans ((choose_half _ _).trans (ENNReal.ofReal_le_ofReal (peak_anti (by omega))))

theorem mix_mean : ∑' a, S13.geometricRunMass a * (((a : ℝ≥0∞) + 3) / 4) = 1 := by
  have h := P1402.head_sum (fun a => ((a : ℝ≥0∞) + 3) / 4) (fun _ => 1) 0 1
  have h1 := P1402.mixFactor_mean 1
  simp only [mul_one] at h
  have h2 : ∑' r, S13.chunkMass 0 r = 1 := P309.D7_14_raw_of.1 0
  rw [h2, mul_one] at h
  exact h.symm.trans h1

/-- **The discrepancy of a long slice has small point masses.** -/
theorem run_point (n : ℕ) (d : ℤ) : runLaw (n + 2) d ≤ ENNReal.ofReal (peak n) := by
  unfold runLaw
  rw [P161.tsum_list_cons _ (by simp [S13.chunkMass])]
  have e : ∀ (a : ℕ) (w : List ℕ), (if (((a :: w).sum : ℕ) : ℤ) - (n + 2 : ℕ) = d then
      S13.chunkMass (n + 2) (a :: w) * P1402.mixFactor (a :: w) else 0) =
      S13.geometricRunMass a * (((a : ℝ≥0∞) + 3) / 4) * (if ((a + w.sum : ℕ) : ℤ) - (n + 2 : ℕ) = d then S13.chunkMass (n + 1) w else 0) := by
    intro a w
    rw [List.sum_cons]
    split_ifs
    · by_cases hw : w.length = n + 1
      · simp only [S13.chunkMass, List.length_cons, hw, ite_true, List.map_cons, List.prod_cons, P1402.mixFactor, List.headD_cons]
        ring
      · simp [S13.chunkMass, hw]
    · simp
  simp_rw [e, ENNReal.tsum_mul_left]
  have h : ∀ a : ℕ, ∑' w : List ℕ, (if ((a + w.sum : ℕ) : ℤ) - (n + 2 : ℕ) = d then S13.chunkMass (n + 1) w else 0) ≤ ENNReal.ofReal (peak n) := by
    intro a
    refine le_trans (ENNReal.tsum_le_tsum fun w => ?_) (sum_point n (d + (n + 2 : ℕ) - a).toNat)
    by_cases h : ((a + w.sum : ℕ) : ℤ) - (n + 2 : ℕ) = d
    · rw [ite_eq_left h, ite_eq_left (by rw [Nat.cast_add a] at h; omega)]
    · rw [ite_eq_right h]; exact zero_le
  refine (ENNReal.tsum_le_tsum fun a => mul_le_mul_right (h a) _).trans ?_
  rw [ENNReal.tsum_mul_right, mix_mean, one_mul]

/-- Mass of the outer number and the runs of one slice. -/
def slice (P : ℝ) (y : ℕ × List ℕ) : ℝ≥0∞ := S13.positiveCountMass P y.1 * (S13.chunkMass y.1 y.2 * P1402.mixFactor y.2)

theorem slice_sum (P : ℝ) : ∑' y, slice P y = ∑' n, S13.positiveCountMass P n := by
  rw [ENNReal.tsum_prod']
  simp only [slice, ENNReal.tsum_mul_left, P1402.mixFactor_mean, mul_one]

/-- One slice of random length. -/
theorem slice_point {ε : ℝ} (hε : 0 < ε) : ∃ P₀ : ℝ, ∀ P ≥ P₀, 1 < P → ∀ w : ℤ, w ≠ 0 → ∀ x : ℤ,
    ∑' y : ℕ × List ℕ, (if w * ((y.2.sum : ℤ) - y.1) + x = 0 then slice P y else 0) ≤
      ENNReal.ofReal ε * ∑' n, S13.positiveCountMass P n := by
  obtain ⟨K, hK⟩ := (peak_lim.eventually (gt_mem_nhds (half_pos hε))).exists
  refine ⟨(K + 2) * (4 * Real.exp 1) / ε, fun P hP hP1 w hw x => ?_⟩
  have hP0 : 0 < P := by linarith
  set Z := ∑' n, S13.positiveCountMass P n
  rw [ENNReal.tsum_prod']
  have h1 : ∀ n : ℕ, ∑' r : List ℕ, (if w * ((r.sum : ℤ) - n) + x = 0 then slice P (n, r) else 0) ≤
      (if (n : ℝ) < K + 2 then S13.positiveCountMass P n else 0) + S13.positiveCountMass P n * ENNReal.ofReal (ε / 2) := by
    intro n
    obtain ⟨d, hd⟩ : ∃ d : ℤ, ∀ r : List ℕ, w * ((r.sum : ℤ) - n) + x = 0 → (r.sum : ℤ) - n = d :=
      ⟨-x / w, fun r hr => by rw [show -x = w * ((r.sum : ℤ) - n) by linarith, Int.mul_ediv_cancel_left _ hw]⟩
    have h2 : ∑' r : List ℕ, (if w * ((r.sum : ℤ) - n) + x = 0 then slice P (n, r) else 0) ≤
        S13.positiveCountMass P n * runLaw n d := by
      rw [runLaw, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun r => ?_
      by_cases hr : w * ((r.sum : ℤ) - n) + x = 0
      · rw [ite_eq_left hr, ite_eq_left (hd r hr)]; rfl
      · rw [ite_eq_right hr]; exact zero_le
    refine h2.trans ?_
    by_cases hn : (n : ℝ) < K + 2
    · rw [ite_eq_left hn]
      refine le_trans (mul_le_of_le_one_right zero_le ?_) le_self_add
      rw [← runLaw_sum n]; exact ENNReal.le_tsum d
    · rw [ite_eq_right hn, zero_add]
      have hn' : K + 2 ≤ n := by exact_mod_cast not_lt.1 hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      exact mul_le_mul_right ((run_point m d).trans (ENNReal.ofReal_le_ofReal ((peak_anti (by omega)).trans hK.le))) _
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
  have h3 : ENNReal.ofReal ((K : ℝ) + 2) ≤ ENNReal.ofReal (ε / 2) * Z := by
    refine le_trans ?_ (mul_le_mul_right (count_lower P hP1) _)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [ge_iff_le, div_le_iff₀ hε] at hP
    have he : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    calc (K : ℝ) + 2 = (K + 2) * (4 * Real.exp 1) * (Real.exp (-1) / 4) := by linear_combination (-(K : ℝ) - 2) * he
      _ ≤ P * ε * (Real.exp (-1) / 4) := by gcongr
      _ = _ := by ring
  refine (add_le_add ((count_short P _ (by positivity)).trans h3) (mul_comm Z _).le).trans (le_of_eq ?_)
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- **A linear relation between the slices of one block** has small mass, if one slice occurs in it. -/
theorem first_relation (c : FiniteChartCode) (b : Fin c.blocks) {ε : ℝ} (hε : 0 < ε) : ∃ P₀ : ℝ, ∀ P ≥ P₀, 1 < P →
    ∀ (w : Fin (compiledLayout c b).chunks.length → ℤ) (i₀ : Fin (compiledLayout c b).chunks.length), w i₀ ≠ 0 → ∀ x : ℤ,
      S13.firstLaw (chartReferenceRecipe c b) P {a | ∑ i, w i * rawDiscrepancy a i + x = 0} ≤ ENNReal.ofReal ε := by
  set t := (compiledLayout c b).chunks.length
  set s := (compiledLayout c b).sweeps.length
  obtain ⟨P₀, h⟩ := slice_point (show 0 < ε / 2 ^ t by positivity)
  refine ⟨P₀, fun P hP hP1 w i₀ hw x => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S : Set (ReferenceRaw s t), S = {a | ∑ i, w i * rawDiscrepancy a i + x = 0} := ⟨_, rfl⟩
  change S13.firstLaw _ P ({a | ∑ i, w i * rawDiscrepancy a i + x = 0} : Set (ReferenceRaw s t)) ≤ _
  rw [← hS]
  have hT : 0 < F05.peelingTime P := peelingTime_pos hP1
  have hA := P308.D7_14_counts_of _ hT
  have hB := P308.D7_14_counts_of P (by linarith)
  set A := ∑' n, S13.positiveCountMass (F05.peelingTime P) n
  set Z := ∑' n, S13.positiveCountMass P n
  let M := S13.atomicLaw (P1402.blockMass (compiledLayout c b) P)
  have hN : M univ = A ^ s * Z ^ t := (P1402.block_total _ P).trans (P1430.normalizer raw_law s t P)
  have h0 : M univ ≠ 0 := by rw [hN]; exact mul_ne_zero (pow_ne_zero _ hA.1.ne') (pow_ne_zero _ hB.1.ne')
  have htop : M univ ≠ ∞ := by rw [hN]; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top hA.2.ne) (ENNReal.pow_ne_top hB.2.ne)
  let fw (a : Σ lengths : Fin s → ℕ, ∀ i, Fin (lengths i) → S08.RawMove × StepDecoration) : ℝ≥0∞ :=
    ∏ i, S13.positiveCountMass (F05.peelingTime P) (a.1 i) *
      ∏ k, ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde (a.2 i k).1) * stepDecorationMass (a.2 i k).1 (a.2 i k).2
  obtain ⟨R, hR⟩ : ∃ R : (Fin t → ℕ × List ℕ) → Prop, ∀ y, R y ↔ ∑ i, w i * (((y i).2.sum : ℤ) - (y i).1) + x = 0 := ⟨_, fun _ => Iff.rfl⟩
  let cw (a : Σ _ : Fin t → ℕ, Fin t → List ℕ) : ℝ≥0∞ := (fun y => if R y then ∏ j, slice P (y j) else 0) fun j => (a.1 j, a.2 j)
  have hc : ∑' a, cw a ≤ ENNReal.ofReal (ε / 2 ^ t) * Z ^ t := by
    have hinj : Function.Injective fun (a : Σ _ : Fin t → ℕ, Fin t → List ℕ) (j : Fin t) => (a.1 j, a.2 j) := by
      rintro ⟨n, r⟩ ⟨n', r'⟩ h
      have h1 : n = n' := funext fun j => congrArg Prod.fst (congrFun h j)
      have h2 : r = r' := funext fun j => congrArg Prod.snd (congrFun h j)
      rw [h1, h2]
    refine (ENNReal.tsum_comp_le_tsum_of_injective hinj fun y => if R y then ∏ j, slice P (y j) else 0).trans ?_
    refine (P1955.prod_slab (fun _ => slice P) R i₀ Z _ (fun _ => (slice_sum P).le) fun y => ?_).trans (by rw [Fintype.card_fin])
    refine le_trans (le_of_eq (tsum_congr fun z => ?_)) (h P hP hP1 (w i₀) hw (∑ j ∈ Finset.univ.erase i₀, w j * (((y j).2.sum : ℤ) - (y j).1) + x))
    refine if_congr ((hR _).trans (iff_of_eq (congrArg (· = 0) ?_))) rfl rfl
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), add_assoc]
    refine congrArg₂ (· + ·) (congrArg (fun u : ℕ × List ℕ => w i₀ * ((u.2.sum : ℤ) - u.1)) (dite_eq_left rfl)) (congrArg (· + x) ?_)
    exact Finset.sum_congr rfl fun j hj => congrArg (fun u : ℕ × List ℕ => w j * ((u.2.sum : ℤ) - u.1)) (dite_eq_right (Finset.ne_of_mem_erase hj))
  have hM : M S ≤ 2 ^ t * (A ^ s * (ENNReal.ofReal (ε / 2 ^ t) * Z ^ t)) := by
    change S13.atomicLaw _ _ ≤ _
    rw [P1402.atomic_apply]
    have h1 : ∀ a : ReferenceRaw s t, (if a ∈ S then P1402.blockMass (compiledLayout c b) P a else 0) ≤ 2 ^ t * (fw a.1 * cw a.2) := by
      intro a
      split_ifs with ha
      · refine (P1402.block_le_mix _ P a).trans (le_of_eq ?_)
        have hR' : R fun j => (a.2.1 j, a.2.2 j) := (hR _).2 (by rw [hS] at ha; exact ha)
        simp only [cw]
        rw [ite_eq_left hR']
        simp only [slice, Finset.prod_mul_distrib, S13.rawReferenceMass, fw]
        ring
      · exact zero_le
    refine (ENNReal.tsum_le_tsum h1).trans ?_
    rw [ENNReal.tsum_mul_left]
    refine mul_le_mul_right ?_ _
    refine le_trans (le_of_eq (ENNReal.tsum_prod' (f := fun a : ReferenceRaw s t => fw a.1 * cw a.2))) ?_
    simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    refine mul_le_mul' (le_of_eq ?_) hc
    exact (P562.decorated_words_sum raw_law s P).trans (by simp [A])
  change S13.normalizeOr _ M S ≤ _
  rw [S13.normalizeOr, ite_eq_right (not_or.2 ⟨h0, htop⟩), Measure.smul_apply, smul_eq_mul]
  have h2 : (2 : ℝ≥0∞) ^ t * ENNReal.ofReal (ε / 2 ^ t) = ENNReal.ofReal ε := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  calc _ ≤ (M univ)⁻¹ * (2 ^ t * (A ^ s * (ENNReal.ofReal (ε / 2 ^ t) * Z ^ t))) := mul_le_mul_right hM _
    _ = (2 ^ t * ENNReal.ofReal (ε / 2 ^ t)) * ((M univ)⁻¹ * (A ^ s * Z ^ t)) := by ring
    _ = _ := by rw [h2, ← hN, ENNReal.inv_mul_cancel h0 htop, mul_one]

/-- The discrepancies which the blocks give to the slices. -/
def blockDisc (c : FiniteChartCode) (a : BlockAtoms c) (j : Fin c.key.schema.chunks) : ℤ :=
  ∑ b, localDiscrepancy (compiledLayout c b) (a b).1.1 j

/-- **The same for all blocks together.** -/
theorem blocks_relation (c : FiniteChartCode) (v : Fin c.key.schema.chunks → ℤ) (j₀ : Fin c.key.schema.chunks) (hv : v j₀ ≠ 0)
    (hj : c.chunkRetained j₀) {ε : ℝ} (hε : 0 < ε) : ∃ P₀ : ℝ, ∀ P ≥ P₀, 1 < P → ∀ q : ℤ,
      (Measure.pi fun b => referenceBlockLaw c b P) {a | ∑ j, v j * blockDisc c a j = q} ≤ ENNReal.ofReal ε := by
  obtain ⟨b₀, hb⟩ := hj
  obtain ⟨i, hi, hij⟩ := List.getElem_of_mem hb
  obtain ⟨P₀, h⟩ := first_relation c b₀ hε
  refine ⟨P₀, fun P hP hP1 q => ?_⟩
  have := fun b => blockLaw_probability c b P
  have hm : ∀ S : Set (BlockAtoms c), MeasurableSet S := fun S => (Set.to_countable _).measurableSet
  set S : Set (BlockAtoms c) := {a | ∑ j, v j * blockDisc c a j = q}
  rw [← lintegral_indicator_one (hm S)]
  refine le_trans (lintegral_le_of_lmarginal_le {b₀} (g := fun _ => ENNReal.ofReal ε) (measurable_of_countable _) measurable_const
    fun a => ?_) (le_of_eq ((lintegral_const _).trans (by rw [measure_univ, mul_one])))
  rw [lmarginal_singleton, lmarginal_singleton]
  simp only [lintegral_const, measure_univ, mul_one]
  let w (i : Fin (compiledLayout c b₀).chunks.length) : ℤ := v (compiledLayout c b₀).chunks[i]
  let x : ℤ := ∑ j, v j * ∑ b ∈ Finset.univ.erase b₀, localDiscrepancy (compiledLayout c b) (a b).1.1 j - q
  have hs : ∀ z : BlockAtom c b₀, S.indicator (1 : BlockAtoms c → ℝ≥0∞) (Function.update a b₀ z) =
      {z : BlockAtom c b₀ | z.1.1 ∈ {a | ∑ i, w i * rawDiscrepancy a i + x = 0}}.indicator 1 z := by
    intro z
    have e : ∑ j, v j * blockDisc c (Function.update a b₀ z) j = ∑ i, w i * rawDiscrepancy z.1.1 i + x + q := by
      have e1 : ∀ j, blockDisc c (Function.update a b₀ z) j = localDiscrepancy (compiledLayout c b₀) z.1.1 j +
          ∑ b ∈ Finset.univ.erase b₀, localDiscrepancy (compiledLayout c b) (a b).1.1 j := fun j => by
        rw [blockDisc, ← Finset.add_sum_erase _ _ (Finset.mem_univ b₀), Function.update_self]
        congr 1
        exact Finset.sum_congr rfl fun b hb => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]
      have e2 : ∑ j, v j * localDiscrepancy (compiledLayout c b₀) z.1.1 j = ∑ i, w i * rawDiscrepancy z.1.1 i := by
        simp only [localDiscrepancy, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [w]
      simp only [e1, mul_add, Finset.sum_add_distrib, e2, x]
      ring
    simp only [indicator_apply, S, mem_ofPred_eq, e]
    exact if_congr (by constructor <;> intro h <;> linarith) rfl rfl
  simp only [hs]
  rw [lintegral_indicator_one (Set.to_countable _).measurableSet]
  refine (P1298.reference_first (chartReferenceRecipe c b₀) P _).le.trans (h P hP hP1 w ⟨i, hi⟩ ?_ x)
  change v (compiledLayout c b₀).chunks[i] ≠ 0
  rw [hij]; exact hv

end CriticalFK.P2088
