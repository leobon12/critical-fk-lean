import CriticalFK.P1406Free
import CriticalFK.P1431Fibre
import CriticalFK.P1299Defs

/-! Free mass of the nuisance variables with one bad coordinate: a discrepancy beyond K√P, or the
outer size of a nuisance chunk below P/K or above KP. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1406
open I01 P1431 P1299

/-- Every chunk has its outer size among the first-scale integers. -/
theorem outer_mem (c : FiniteChartCode) (i : Fin c.key.schema.chunks) :
    S12.CoordinateKey.outer i.val ∈ c.key.schema.first := by
  obtain ⟨n, r, h1, h2, h3⟩ := P1117.filter_index MosaicRequest.isChunk
    (mosaicRequests c.key.requests) i i.isLt
  have hm : (r,n) ∈ (mosaicRequests c.key.requests).zipIdx := List.mem_zipIdx_iff_getElem?.mpr h1
  have hr : requestCoordinates (mosaicRequests c.key.requests) n r = [.outer i.val] := by
    cases r <;> simp only [MosaicRequest.isChunk, Bool.false_eq_true] at h2 <;>
      simp only [requestCoordinates, chunkRank, h3]
  refine List.mem_append_left _ (List.mem_filter.mpr ⟨?_, rfl⟩)
  exact List.mem_flatMap.mpr ⟨(r,n), hm, by simp [hr]⟩

def outerAt (c : FiniteChartCode) (i : Nuis c) : Fin c.firsts :=
  ⟨c.key.schema.first.idxOf (.outer i.1.val), List.idxOf_lt_length_iff.2 (outer_mem c i.1)⟩

theorem outerAt_key (c : FiniteChartCode) (i : Nuis c) :
    c.key.schema.first[outerAt c i] = .outer i.1.val :=
  List.getElem_idxOf (List.idxOf_lt_length_iff.2 (outer_mem c i.1))

/-- A coordinate which computes `firstValue` has the key of that value. -/
theorem key_of_value (c : FiniteChartCode) (q : S12.CoordinateKey) (k : Fin c.firsts)
    (h : ∀ Y : F07.IntVec c.firsts, firstValue c Y q = Y k) : c.key.schema.first[k] = q := by
  have h1 := h (Pi.single k 1)
  rw [Pi.single_eq_same] at h1
  unfold firstValue at h1
  split_ifs at h1 with hex
  · have h2 : hex.choose = k := by
      by_contra hne
      rw [Pi.single_eq_of_ne hne] at h1
      exact zero_ne_one h1
    rw [← h2]
    exact hex.choose_spec
  · exact absurd h1 zero_ne_one

/-- Nuisance stages with a bad discrepancy or a bad outer size. -/
def badStage (c : FiniteChartCode) (K P : ℝ) : Set (NuisanceStage c) :=
  {n | ∃ i : Nuis c, n.1 i.1 ∈ badValues K (Real.sqrt P) ∩ {y | K < |(y : ℝ) / Real.sqrt P|} ∨
    n.2.1 (outerAt c i) ∈ badValues K P}

/-- A product in which one factor is small. -/
theorem prod_one_bad {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p] (u : ι → ℝ≥0∞) (a κ : ℝ≥0∞) (i : ι)
    (h1 : ∀ j, p j → j ≠ i → u j ≤ a) (h2 : ∀ j, ¬ p j → j ≠ i → u j ≤ 1) (hi : p i)
    (h3 : u i ≤ a * κ) : ∏ j, u j ≤ a ^ Fintype.card {j // p j} * κ := by
  have h : ∀ j ∈ Finset.univ, u j ≤ (if p j then a else 1) * (if j = i then κ else 1) := by
    intro j _
    by_cases hj : j = i
    · subst hj; simpa only [hi, ite_true] using h3
    · by_cases hp : p j
      · simpa only [hp, hj, ite_true, ite_false, mul_one] using h1 j hp hj
      · simpa only [hp, hj, ite_false, mul_one] using h2 j hp hj
  refine (Finset.prod_le_prod h).trans (le_of_eq ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i fun _ => κ,
    ite_eq_left (Finset.mem_univ i), Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const, Fintype.card_subtype]

def chunkWeight (c : FiniteChartCode) (P : ℝ) (j : Fin c.key.schema.chunks) (y : ℤ) : ℝ≥0∞ :=
  if c.chunkRetained j then (if y = 0 then 1 else 0) else gw (Real.sqrt P) y

theorem freeMass_eq (c : FiniteChartCode) {P : ℝ} (hP : 0 < P) (n : NuisanceStage c) :
    freeMass c P n = (∏ j, chunkWeight c P j (n.1 j)) * ((∏ k, gw P (n.2.1 k)) *
      ∏ i, P1297.sweepWordMass c P n.2.1 i (n.2.2 i)) := by
  have e1 : S13.gaussianWeight P 1 0 n.2.1 = ∏ k, gw P (n.2.1 k) := by
    rw [P309.gaussianWeight_prod]
    exact Finset.prod_congr rfl fun k _ => by simp [gw]
  have e2 : ∀ j, (if c.chunkRetained j then (if n.1 j = 0 then (1 : ℝ≥0∞) else 0) else
      ENNReal.ofReal (Real.exp (-(n.1 j : ℝ) ^ 2 / (2 * P)))) = chunkWeight c P j (n.1 j) := by
    intro j
    unfold chunkWeight gw
    split_ifs <;> try rfl
    rw [div_pow, Real.sq_sqrt hP.le]
    congr 2; field_simp
  rw [freeMass, e1, Finset.prod_congr rfl fun j _ => e2 j, mul_assoc]

/-- Size of the free mass of all stages. -/
def freeSize (c : FiniteChartCode) (P : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (4 * Real.exp 1 * Real.sqrt P) ^ Fintype.card (FreeChunk c) *
    (ENNReal.ofReal (4 * Real.exp 1 * P) ^ (c.firsts - 2 * Fintype.card (FreeSweep c)) *
      ENNReal.ofReal (2 * Real.exp 2 * F05.peelingTime P) ^ Fintype.card (FreeSweep c))

theorem gw_sum {s : ℝ} (hs : 1 ≤ s) : ∑' y, gw s y ≤ ENNReal.ofReal (4 * Real.exp 1 * s) :=
  gauss_sum s hs

theorem bad_free_sum (c : FiniteChartCode) {K P : ℝ} (hK : 1 ≤ K) (hP : 1 < P)
    (hKP : K ≤ Real.sqrt P) :
    ∑' n : NuisanceStage c, (if n ∈ badStage c K P then freeMass c P n else 0) ≤
      ENNReal.ofReal (Fintype.card (Nuis c) * (6 / K)) * freeSize c P := by
  have hP0 : 0 < P := by linarith
  have hS1 : 1 ≤ Real.sqrt P := hK.trans hKP
  have hSP : Real.sqrt P ≤ P := by
    have := Real.sq_sqrt hP0.le
    nlinarith
  have hK0 : 0 < K := by linarith
  obtain ⟨φ, hφ, hv⟩ := sweep_coordinates c
  have hcard : Fintype.card {k : Fin c.firsts // k ∉ range φ} =
      c.firsts - 2 * Fintype.card (FreeSweep c) := by
    have h2 : Fintype.card {k : Fin c.firsts // k ∈ range φ} =
        2 * Fintype.card (FreeSweep c) := by
      rw [← Fintype.card_congr (Equiv.ofInjective φ hφ), Fintype.card_sum]; ring
    have h3 := Fintype.card_subtype_compl fun k => k ∈ range φ
    rw [Fintype.card_fin, h2] at h3
    exact h3
  have hout : ∀ i, outerAt c i ∉ range φ := by
    rintro i ⟨k | k, hk⟩
    · have := key_of_value c _ _ fun Y => (hv Y k).1
      rw [hk, outerAt_key] at this; simp at this
    · have := key_of_value c _ _ fun Y => (hv Y k).2
      rw [hk, outerAt_key] at this; simp at this
  set a := ENNReal.ofReal (4 * Real.exp 1 * Real.sqrt P)
  set a' := ENNReal.ofReal (4 * Real.exp 1 * P)
  set τ := ENNReal.ofReal (2 * Real.exp 2 * F05.peelingTime P)
  set κ := ENNReal.ofReal (3 / K)
  let α (i : Nuis c) (j : Fin c.key.schema.chunks) (y : ℤ) : ℝ≥0∞ :=
    if j = i.1 then (if y ∈ badValues K (Real.sqrt P) then gw (Real.sqrt P) y else 0)
      else chunkWeight c P j y
  let β (i : Nuis c) (k : Fin c.firsts) (y : ℤ) : ℝ≥0∞ :=
    if k = outerAt c i then (if y ∈ badValues K P then gw P y else 0) else gw P y
  let W (α : Fin c.key.schema.chunks → ℤ → ℝ≥0∞) (β : Fin c.firsts → ℤ → ℝ≥0∞)
      (n : NuisanceStage c) : ℝ≥0∞ := (∏ j, α j (n.1 j)) * ((∏ k, β k (n.2.1 k)) *
        ∏ i, P1297.sweepWordMass c P n.2.1 i (n.2.2 i))
  have hβ : ∀ i k y, β i k y ≤ 1 := by
    intro i k y
    simp only [β]
    split_ifs
    · exact gw_le_one P y
    · exact zero_le
    · exact gw_le_one P y
  have hret : ∀ j, c.chunkRetained j → ∑' y, chunkWeight c P j y ≤ 1 := fun j hj => by
    simp only [chunkWeight, hj, ite_true, tsum_ite_eq, le_refl]
  have hfree : ∀ j, ¬ c.chunkRetained j → ∑' y, chunkWeight c P j y ≤ a := fun j hj => by
    simp only [chunkWeight, hj, ite_false]; exact gw_sum hS1
  have b1 : ∀ i, ∑' n, W (α i) (fun _ => gw P) n ≤ κ * freeSize c P := by
    intro i
    refine (free_gen c P hP φ hv (α i) (fun _ => gw P) fun _ => gw_le_one P).trans ?_
    have h1 : ∏ j, ∑' y, α i j y ≤ a ^ Fintype.card (FreeChunk c) * κ := by
      refine prod_one_bad (fun j => ¬ c.chunkRetained j) _ a κ i.1 (fun j hj hne => ?_)
        (fun j hj hne => ?_) i.2 ?_
      · simp only [α, hne, ite_false]; exact hfree j hj
      · simp only [α, hne, ite_false]; exact hret j (not_not.1 hj)
      · simp only [α, ite_true]; exact bad_sum hK hKP
    have h2 : ∏ k : {k // k ∉ range φ}, ∑' y, gw P y ≤
        a' ^ (c.firsts - 2 * Fintype.card (FreeSweep c)) := by
      rw [Finset.prod_const, Finset.card_univ, hcard]
      exact pow_le_pow_left' (gw_sum hP.le) _
    refine (mul_le_mul' h1 (mul_le_mul_left h2 _)).trans (le_of_eq ?_)
    simp only [freeSize]; ring
  have b2 : ∀ i, ∑' n, W (chunkWeight c P) (β i) n ≤ κ * freeSize c P := by
    intro i
    refine (free_gen c P hP φ hv (chunkWeight c P) (β i) (hβ i)).trans ?_
    have h1 : ∏ j, ∑' y, chunkWeight c P j y ≤ a ^ Fintype.card (FreeChunk c) * 1 :=
      prod_one_bad (fun j => ¬ c.chunkRetained j) _ a 1 i.1 (fun j hj _ => hfree j hj)
        (fun j hj _ => hret j (not_not.1 hj)) i.2 (by rw [mul_one]; exact hfree i.1 i.2)
    have h2 : ∏ k : {k // k ∉ range φ}, ∑' y, β i k y ≤
        a' ^ (c.firsts - 2 * Fintype.card (FreeSweep c)) * κ := by
      have := prod_one_bad (fun _ : {k // k ∉ range φ} => True) (fun k => ∑' y, β i k y) a' κ
        ⟨outerAt c i, hout i⟩ (fun k _ hne => ?_) (fun _ h => absurd trivial h) trivial ?_
      · rwa [Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial), hcard] at this
      · have hne' : k.1 ≠ outerAt c i := fun h => hne (Subtype.ext h)
        simp only [β, hne', ite_false]; exact gw_sum hP.le
      · simp only [β, ite_true]; exact bad_sum hK (hKP.trans hSP)
    refine (mul_le_mul' h1 (mul_le_mul_left h2 _)).trans (le_of_eq ?_)
    simp only [freeSize]; ring
  have hpt : ∀ n, (if n ∈ badStage c K P then freeMass c P n else 0) ≤
      ∑ i, (W (α i) (fun _ => gw P) n + W (chunkWeight c P) (β i) n) := by
    intro n
    split_ifs with hn
    · obtain ⟨i, hi⟩ := hn
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun i => W (α i) (fun _ => gw P) n + W (chunkWeight c P) (β i) n)
        (fun _ _ => zero_le) (Finset.mem_univ i))
      rw [freeMass_eq c hP0]
      rcases hi with hi | hi
      · refine le_trans (le_of_eq ?_) le_self_add
        refine congrArg (· * _) (Finset.prod_congr rfl fun j _ => ?_)
        by_cases hj : j = i.1
        · simp only [α, hj, ite_true, hi.1, chunkWeight, i.2, ite_false]
        · simp only [α, hj, ite_false]
      · refine le_trans (le_of_eq ?_) le_add_self
        refine congrArg (_ * ·) (congrArg (· * _) (Finset.prod_congr rfl fun k _ => ?_))
        by_cases hk : k = outerAt c i
        · simp only [β, hk, ite_true, hi]
        · simp only [β, hk, ite_false]
    · exact zero_le
  refine (ENNReal.tsum_le_tsum hpt).trans ?_
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine (Finset.sum_le_sum fun i _ => (ENNReal.tsum_add.trans_le (add_le_add (b1 i) (b2 i)))).trans
    (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← two_mul, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2; ring

end CriticalFK.P1406
