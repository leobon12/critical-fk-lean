import CriticalFK.P1892Count
import CriticalFK.P1406Free
import CriticalFK.P1406Bad

/-! P1892: the free sum over all nuisance variables, when the length of one sweep is confined to a window
which may depend on the other lengths. The endpoints are fixed first: the endpoint law gives 1/P² and the
Gaussian weights of the two endpoints give P² back. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1892
open I01 P1298 P1431 P1406

variable (c : FiniteChartCode)

abbrev Words := Fin c.key.schema.sweeps → List S08.RawMove
abbrev Lens := Fin c.key.schema.sweeps → ℕ
def lens (w : Words c) : Lens c := fun i => (w i).length

/-- For each choice of the other lengths few lengths of sweep i₀ are allowed, all of them long. -/
def Narrow (i₀ : FreeSweep c) (B N : ℝ≥0∞) (E : Lens c → Prop) : Prop :=
  (∀ l, E l → ∀ z, S12.endpointLaw (l i₀.1) {z} ≤ B) ∧
    ∀ l, ∑' m : ℕ, (if E (Function.update l i₀.1 m) then (1 : ℝ≥0∞) else 0) ≤ N

variable {c}

/-- Mass of the other sweeps. -/
def rest (P : ℝ) (i₀ : FreeSweep c) (Y : F07.IntVec c.firsts) : ℝ≥0∞ :=
  ∏ i : {i // i ≠ i₀.1}, ∑' w, P1297.sweepWordMass c P Y i.1 w

theorem words_window (P : ℝ) (i₀ : FreeSweep c) {B N : ℝ≥0∞} {E : Lens c → Prop}
    (hE : Narrow c i₀ B N E) (Y : F07.IntVec c.firsts) :
    ∑' w : Words c, (if E (lens c w) then ∏ i, P1297.sweepWordMass c P Y i (w i) else 0) ≤
      B * N * rest P i₀ Y := by
  refine (split_sum i₀.1 (fun w => E (lens c w)) (P1297.sweepWordMass c P Y) (B * N) fun w => ?_).trans
    (le_of_eq (by unfold rest; congr!))
  have e : ∀ v, lens c (Function.update w i₀.1 v) = Function.update (lens c w) i₀.1 v.length := by
    intro v; funext i
    by_cases h : i = i₀.1
    · subst h; simp [lens]
    · simp [lens, h]
  simp only [e]
  refine word_window c P Y i₀ (fun n => E (Function.update (lens c w) i₀.1 n)) B N (fun n hn z => ?_)
    (hE.2 _)
  have := hE.1 _ hn z
  rwa [Function.update_self] at this

/-- Discrepancies of the chunks and Gaussian weight of the first integers. -/
def chunkPart (P : ℝ) (e : F07.IntVec c.key.schema.chunks) : ℝ≥0∞ := ∏ j, chunkWeight c P j (e j)

/-- **The free sum.** -/
theorem rest_sum (P : ℝ) (hP : 1 < P) (i₀ : FreeSweep c) (K : ℝ≥0∞) (η : ℝ)
    (hK : K * ENNReal.ofReal (4 * Real.exp 1 * P) ^ 2 ≤ ENNReal.ofReal (η * F05.peelingTime P)) :
    ∑' u : F07.IntVec c.key.schema.chunks × F07.IntVec c.firsts,
        chunkPart P u.1 * ((∏ k, gw P (u.2 k)) * (K * rest P i₀ u.2)) ≤
      ENNReal.ofReal (4 * Real.exp 1 * Real.sqrt P) ^ Fintype.card (FreeChunk c) *
        (ENNReal.ofReal (4 * Real.exp 1 * P) ^ (c.firsts - 2 * Fintype.card (FreeSweep c)) *
          (ENNReal.ofReal (η * F05.peelingTime P) *
            ENNReal.ofReal (2 * Real.exp 2 * F05.peelingTime P) ^
              (Fintype.card (FreeSweep c) - 1))) := by
  set T := F05.peelingTime P
  have hP0 : 0 < P := by linarith
  have hT : 1 < T := one_lt_peeling hP
  have hS1 : 1 ≤ Real.sqrt P := Real.one_le_sqrt.2 hP.le
  obtain ⟨φ, hφ, hv⟩ := sweep_coordinates c
  have hcard : Fintype.card {k : Fin c.firsts // k ∉ range φ} =
      c.firsts - 2 * Fintype.card (FreeSweep c) := by
    have h2 : Fintype.card {k : Fin c.firsts // k ∈ range φ} = 2 * Fintype.card (FreeSweep c) := by
      rw [← Fintype.card_congr (Equiv.ofInjective φ hφ), Fintype.card_sum]; ring
    have h3 := Fintype.card_subtype_compl fun k => k ∈ range φ
    rw [Fintype.card_fin, h2] at h3
    exact h3
  let g (z : ℤ × ℤ) : ℝ≥0∞ := ∑' w : List S08.RawMove,
    if wordEndpoint w = z then S13.positiveCountMass T w.length * P1297.rawWordWeight w else 0
  let g' (i : FreeSweep c) (z : ℤ × ℤ) : ℝ≥0∞ := if i = i₀ then K * (gw P z.1 * gw P z.2) else g z
  let β (k : Fin c.firsts) (y : ℤ) : ℝ≥0∞ :=
    if k = φ (.inl i₀) ∨ k = φ (.inr i₀) then 1 else gw P y
  have hne : φ (.inl i₀) ≠ φ (.inr i₀) := fun h => by simpa using hφ h
  have hβ : ∀ k y, β k y ≤ 1 := by
    intro k y; simp only [β]; split_ifs
    · exact le_rfl
    · exact gw_le_one P y
  -- the Gaussian weights of the two endpoints of i₀ are taken out
  have e1 : ∀ Y : F07.IntVec c.firsts, ∏ k, gw P (Y k) =
      (∏ k, β k (Y k)) * (gw P (Y (φ (.inl i₀))) * gw P (Y (φ (.inr i₀)))) := by
    intro Y
    have h : ∀ k, gw P (Y k) = β k (Y k) *
        ((if k = φ (.inl i₀) then gw P (Y k) else 1) * (if k = φ (.inr i₀) then gw P (Y k) else 1)) := by
      intro k
      by_cases h1 : k = φ (.inl i₀)
      · have h2 : k ≠ φ (.inr i₀) := h1 ▸ hne
        simp only [β, h1, hne, true_or, ite_true, ite_false, one_mul, mul_one]
      · by_cases h2 : k = φ (.inr i₀)
        · simp only [β, h2, or_true, ite_true, hne.symm, ite_false, one_mul]
        · simp only [β, h1, h2, or_self, ite_false, mul_one]
    rw [Finset.prod_congr rfl fun k _ => h k, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_ite_eq' Finset.univ (φ (.inl i₀)) fun k => gw P (Y k),
      Finset.prod_ite_eq' Finset.univ (φ (.inr i₀)) fun k => gw P (Y k),
      ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]
  -- the retained sweeps have mass one
  have e2 : ∀ Y : F07.IntVec c.firsts, rest P i₀ Y ≤
      ∏ i ∈ Finset.univ.erase i₀, g (Y (φ (.inl i)), Y (φ (.inr i))) := by
    intro Y
    let G (i : Fin c.key.schema.sweeps) : ℝ≥0∞ :=
      if i = i₀.1 then 1 else ∑' w, P1297.sweepWordMass c P Y i w
    have h1 : rest P i₀ Y = ∏ i, G i := by
      rw [Fintype.prod_eq_mul_prod_subtype_ne G i₀.1]
      simp only [G, ite_true, one_mul]
      exact Finset.prod_congr rfl fun i _ => (ite_eq_right i.2).symm
    have h2 : ∏ i ∈ Finset.univ.erase i₀, g (Y (φ (.inl i)), Y (φ (.inr i))) =
        ∏ i : FreeSweep c, if i = i₀ then 1 else g (Y (φ (.inl i)), Y (φ (.inr i))) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i : FreeSweep c => if i = i₀ then 1 else
        g (Y (φ (.inl i)), Y (φ (.inr i)))) (Finset.mem_univ i₀)]
      simp only [ite_true, one_mul]
      exact Finset.prod_congr rfl fun i hi => (ite_eq_right (Finset.ne_of_mem_erase hi)).symm
    rw [h1, h2, ← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin c.key.schema.sweeps =>
        ¬ c.sweepRetained i.val)]
    refine (mul_le_of_le_one_right zero_le (Finset.prod_le_one fun i _ => ?_)).trans
      (Finset.prod_le_prod fun i _ => ?_)
    · have h3 := not_not.1 i.2
      simp only [G]
      split_ifs
      · exact le_rfl
      · simp only [P1297.sweepWordMass, h3, ite_true, tsum_ite_eq, le_refl]
    · by_cases h3 : i = i₀
      · subst h3; simp only [G, ite_true, le_refl]
      · have h4 : i.1 ≠ i₀.1 := fun h => h3 (Subtype.ext h)
        simp only [G, h3, h4, ite_false]
        refine le_of_eq (tsum_congr fun w => ?_)
        rw [P1297.sweepWordMass, ite_eq_right i.2, (hv Y i).1, (hv Y i).2]
  have e3 : ∀ Y : F07.IntVec c.firsts, (∏ k, gw P (Y k)) * (K * rest P i₀ Y) ≤
      (∏ k, β k (Y k)) * ∏ i, g' i (Y (φ (.inl i)), Y (φ (.inr i))) := by
    intro Y
    rw [← Finset.mul_prod_erase Finset.univ (fun i => g' i (Y (φ (.inl i)), Y (φ (.inr i))))
      (Finset.mem_univ i₀), e1]
    have h : ∏ i ∈ Finset.univ.erase i₀, g' i (Y (φ (.inl i)), Y (φ (.inr i))) =
        ∏ i ∈ Finset.univ.erase i₀, g (Y (φ (.inl i)), Y (φ (.inr i))) :=
      Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi)
    rw [h]
    simp only [g', ite_true]
    refine le_trans (mul_le_mul_right (mul_le_mul_right (e2 Y) K) _) (le_of_eq ?_)
    ring
  have hg : ∑' z, g z ≤ ENNReal.ofReal (2 * Real.exp 2 * T) := by
    simp only [g]
    rw [ENNReal.tsum_comm]
    refine le_trans (le_of_eq ?_) (count_upper T hT.le)
    rw [← word_sum]
    refine tsum_congr fun w => ?_
    rw [tsum_ite_eq']
  have hg0 : ∑' z : ℤ × ℤ, K * (gw P z.1 * gw P z.2) ≤ ENNReal.ofReal (η * T) := by
    refine le_trans ?_ hK
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_prod']
    simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    rw [sq]
    exact mul_le_mul_right (mul_le_mul' (gw_sum hP.le) (gw_sum hP.le)) _
  have hprod : ∏ i, ∑' z, g' i z ≤ ENNReal.ofReal (η * T) *
      ENNReal.ofReal (2 * Real.exp 2 * T) ^ (Fintype.card (FreeSweep c) - 1) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    refine mul_le_mul' ?_ ?_
    · simp only [g', ite_true]; exact hg0
    · rw [← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ i₀), ← Finset.prod_const]
      refine Finset.prod_le_prod fun i hi => ?_
      simp only [g', Finset.ne_of_mem_erase hi, ite_false]
      exact hg
  have hch : ∑' e : F07.IntVec c.key.schema.chunks, chunkPart P e ≤
      ENNReal.ofReal (4 * Real.exp 1 * Real.sqrt P) ^ Fintype.card (FreeChunk c) := by
    refine le_trans (le_of_eq (tsum_congr fun e => Finset.prod_congr rfl fun j _ => ?_))
      (chunk_free_sum c P hP)
    unfold chunkWeight gw
    split_ifs <;> try rfl
    rw [div_pow, Real.sq_sqrt hP0.le]
    congr 2; field_simp
  rw [ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  refine mul_le_mul' hch ((ENNReal.tsum_le_tsum e3).trans ((paired_gen φ β hβ g').trans
    (mul_le_mul' ?_ hprod)))
  rw [← hcard, ← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod fun k _ => ?_
  have h1 : ¬ (k.1 = φ (.inl i₀) ∨ k.1 = φ (.inr i₀)) := by
    rintro (h | h) <;> exact k.2 ⟨_, h.symm⟩
  simp only [β, h1, ite_false]
  exact gw_sum hP.le

end CriticalFK.P1892
