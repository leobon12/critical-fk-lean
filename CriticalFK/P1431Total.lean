import CriticalFK.P1431Sums

/-! The free sum over all nuisance variables, with one short sweep. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1431
open I01 P1298

abbrev FreeSweep (c : FiniteChartCode) :=
  {i : Fin c.key.schema.sweeps // ¬ c.sweepRetained i.val}
abbrev FreeChunk (c : FiniteChartCode) :=
  {j : Fin c.key.schema.chunks // ¬ c.chunkRetained j}

/-- A Gaussian sum in which disjoint pairs of coordinates carry other weights. -/
theorem paired_sum {D : ℕ} {N : Type} [Fintype N] (φ : N ⊕ N → Fin D)
    (hφ : Function.Injective φ) (s : ℝ) (hs : 1 ≤ s) (g : N → ℤ × ℤ → ℝ≥0∞) :
    ∑' Y : Fin D → ℤ, (∏ k, ENNReal.ofReal (Real.exp (-((Y k : ℝ) / s) ^ 2 / 2))) *
        ∏ i, g i (Y (φ (.inl i)), Y (φ (.inr i))) ≤
      (ENNReal.ofReal (4 * Real.exp 1 * s)) ^ (D - 2 * Fintype.card N) * ∏ i, ∑' z, g i z := by
  let R := {k : Fin D // k ∉ range φ}
  let γ : ℤ → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (-((y : ℝ) / s) ^ 2 / 2))
  have hγ : ∀ y, γ y ≤ 1 := fun y => by
    simp only [γ]
    rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff]
    nlinarith [sq_nonneg ((y : ℝ) / s)]
  let q : (Fin D → ℤ) → (R → ℤ) × (N → ℤ × ℤ) :=
    fun Y => (fun k => Y k.1, fun i => (Y (φ (.inl i)), Y (φ (.inr i))))
  have hq : Function.Injective q := by
    intro Y Y' h
    funext k
    by_cases hk : k ∈ range φ
    · obtain ⟨i | i, rfl⟩ := hk
      · exact congrArg Prod.fst (congrFun (congrArg Prod.snd h) i)
      · exact congrArg Prod.snd (congrFun (congrArg Prod.snd h) i)
    · exact congrFun (congrArg Prod.fst h) ⟨k, hk⟩
  let G : (R → ℤ) × (N → ℤ × ℤ) → ℝ≥0∞ := fun u => (∏ k, γ (u.1 k)) * ∏ i, g i (u.2 i)
  have h1 : ∀ Y : Fin D → ℤ, (∏ k, γ (Y k)) * ∏ i, g i (Y (φ (.inl i)), Y (φ (.inr i))) ≤
      G (q Y) := by
    intro Y
    refine mul_le_mul_left ?_ _
    change _ ≤ ∏ k : R, γ (Y k.1)
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun k => k ∉ range φ) fun k => γ (Y k)]
    exact mul_le_of_le_one_right zero_le (Finset.prod_le_one fun _ _ => hγ _)
  have hcard : Fintype.card R = D - 2 * Fintype.card N := by
    have h2 : Fintype.card {k : Fin D // k ∈ range φ} = 2 * Fintype.card N := by
      rw [← Fintype.card_congr (Equiv.ofInjective φ hφ), Fintype.card_sum]; ring
    have h3 := Fintype.card_subtype_compl fun k => k ∈ range φ
    rw [Fintype.card_fin, h2] at h3
    exact h3
  refine (ENNReal.tsum_le_tsum h1).trans ((ENNReal.tsum_comp_le_tsum_of_injective hq G).trans ?_)
  rw [ENNReal.tsum_prod']
  simp only [G, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  rw [tsum_pi fun (_ : R) y => γ y, tsum_pi g, Finset.prod_const, Finset.card_univ, hcard]
  exact mul_le_mul_left (pow_le_pow_left₀ zero_le (gauss_sum s hs) _) _

/-- The two endpoints of the nuisance sweeps are different first-scale integers. -/
theorem sweep_coordinates (c : FiniteChartCode) :
    ∃ φ : FreeSweep c ⊕ FreeSweep c → Fin c.firsts, Function.Injective φ ∧
      ∀ (Y : F07.IntVec c.firsts) (i : FreeSweep c),
        firstValue c Y (.sweepLeft i.1) = Y (φ (.inl i)) ∧
        firstValue c Y (.sweepRight i.1) = Y (φ (.inr i)) := by
  have hex : ∀ q ∈ c.key.schema.first, ∃ i : Fin c.firsts, c.key.schema.first[i] = q := by
    intro q hq
    obtain ⟨k, hk, hkq⟩ := List.getElem_of_mem hq
    exact ⟨⟨k,hk⟩, hkq⟩
  let κ : FreeSweep c ⊕ FreeSweep c → S12.CoordinateKey :=
    Sum.elim (fun i => .sweepLeft i.1) (fun i => .sweepRight i.1)
  have hκ : ∀ i, ∃ k : Fin c.firsts, c.key.schema.first[k] = κ i := by
    rintro (i | i)
    · exact hex _ (P1117.sweep_keys i.1).1
    · exact hex _ (P1117.sweep_keys i.1).2
  refine ⟨fun i => (hκ i).choose, ?_, fun Y i => ⟨?_, ?_⟩⟩
  · intro i j hij
    have h : κ i = κ j := by
      rw [← (hκ i).choose_spec, ← (hκ j).choose_spec]
      exact congrArg (fun k : Fin c.firsts => c.key.schema.first[k]) hij
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [κ, Sum.elim_inl, Sum.elim_inr, S12.CoordinateKey.sweepLeft.injEq,
        S12.CoordinateKey.sweepRight.injEq, reduceCtorEq] at h
    · exact congrArg _ (Subtype.ext (Fin.ext h))
    · exact congrArg _ (Subtype.ext (Fin.ext h))
  · unfold firstValue; exact dite_eq_left (hκ (.inl i))
  · unfold firstValue; exact dite_eq_left (hκ (.inr i))

/-- The nuisance mass without its completion equations. -/
def freeMass (c : FiniteChartCode) (P : ℝ) (n : NuisanceStage c) : ℝ≥0∞ :=
  (∏ j, if c.chunkRetained j then (if n.1 j = 0 then 1 else 0) else
    ENNReal.ofReal (Real.exp (-(n.1 j : ℝ) ^ 2 / (2 * P)))) *
  S13.gaussianWeight P 1 0 n.2.1 * ∏ i, P1297.sweepWordMass c P n.2.1 i (n.2.2 i)

theorem nuisance_free (c : FiniteChartCode) (P : ℝ) (a : BlockAtoms c) (n : NuisanceStage c) :
    nuisanceMass c P a n = if n.2.1 ∈ completionFiber c a n.1 then freeMass c P n else 0 := by
  unfold nuisanceMass freeMass S13.fiberMass
  by_cases h : n.2.1 ∈ completionFiber c a n.1
  · simp only [ite_eq_left h]; rfl
  · simp only [ite_eq_right h, mul_zero, zero_mul]

theorem chunk_free_sum (c : FiniteChartCode) (P : ℝ) (hP : 1 < P) :
    ∑' e : F07.IntVec c.key.schema.chunks, ∏ j,
        (if c.chunkRetained j then (if e j = 0 then 1 else 0) else
          ENNReal.ofReal (Real.exp (-(e j : ℝ) ^ 2 / (2 * P)))) ≤
      ENNReal.ofReal (4 * Real.exp 1 * Real.sqrt P) ^ Fintype.card (FreeChunk c) := by
  have hP0 : 0 < P := by linarith
  have h1 : (1:ℝ) ≤ Real.sqrt P := Real.one_le_sqrt.2 hP.le
  rw [P309.tsum_fin_prod _ fun j (y : ℤ) => if c.chunkRetained j then
    (if y = 0 then (1 : ℝ≥0∞) else 0) else ENNReal.ofReal (Real.exp (-(y : ℝ) ^ 2 / (2 * P))),
    ← Fintype.prod_subtype_mul_prod_subtype (fun j => ¬ c.chunkRetained j)]
  refine (mul_le_mul' (Finset.prod_le_prod (g := fun _ =>
    ENNReal.ofReal (4 * Real.exp 1 * Real.sqrt P)) fun j _ => ?_)
    (Finset.prod_le_one fun j _ => ?_)).trans (le_of_eq ?_)
  · refine le_trans (le_of_eq (tsum_congr fun y => ?_)) (gauss_sum _ h1)
    rw [ite_eq_right j.2, div_pow, Real.sq_sqrt hP0.le]
    congr 2; field_simp
  · have h2 := not_not.1 j.2
    simp only [h2, ite_true, tsum_ite_eq, le_refl]
  · rw [Finset.prod_const, Finset.card_univ, mul_one]

/-- **The free sum.** -/
theorem free_sum (c : FiniteChartCode) (P : ℝ) (hP : 1 < P) (i₀ : FreeSweep c)
    (δ : ℝ) (hδ : 0 < δ) :
    ∑' n : NuisanceStage c, (if ((n.2.2 i₀.1).length : ℝ) < δ * F05.peelingTime P then
        freeMass c P n else 0) ≤
      ENNReal.ofReal (4 * Real.exp 1 * Real.sqrt P) ^ Fintype.card (FreeChunk c) *
        (ENNReal.ofReal (4 * Real.exp 1 * P) ^ (c.firsts - 2 * Fintype.card (FreeSweep c)) *
          (ENNReal.ofReal (δ * F05.peelingTime P) *
            ENNReal.ofReal (2 * Real.exp 2 * F05.peelingTime P) ^
              (Fintype.card (FreeSweep c) - 1))) := by
  set T := F05.peelingTime P
  have hT : 1 < T := one_lt_peeling hP
  obtain ⟨φ, hφ, hv⟩ := sweep_coordinates c
  let r (i : Fin c.key.schema.sweeps) (m : ℕ) : ℝ≥0∞ :=
    if i = i₀.1 then (if (m : ℝ) < δ * T then 1 else 0) else 1
  let g (i : FreeSweep c) (z : ℤ × ℤ) : ℝ≥0∞ := ∑' w : List S08.RawMove,
    if wordEndpoint w = z then
      r i.1 w.length * S13.positiveCountMass T w.length * P1297.rawWordWeight w else 0
  let ch (e : F07.IntVec c.key.schema.chunks) : ℝ≥0∞ := ∏ j,
        (if c.chunkRetained j then (if e j = 0 then 1 else 0) else
          ENNReal.ofReal (Real.exp (-(e j : ℝ) ^ 2 / (2 * P))))
  let γ : (Y : F07.IntVec c.firsts) → ℝ≥0∞ :=
    fun Y => ∏ k, ENNReal.ofReal (Real.exp (-((Y k : ℝ) / P) ^ 2 / 2))
  have e1 : ∀ n : NuisanceStage c, (if ((n.2.2 i₀.1).length : ℝ) < δ * T then
      freeMass c P n else 0) = ch n.1 * (γ n.2.1 *
        ∏ i, r i (n.2.2 i).length * P1297.sweepWordMass c P n.2.1 i (n.2.2 i)) := by
    intro n
    have e2 : ∏ i, r i (n.2.2 i).length = if ((n.2.2 i₀.1).length : ℝ) < δ * T then 1 else 0 := by
      simp only [r]
      rw [Finset.prod_ite_eq' Finset.univ i₀.1
        (fun i => if ((n.2.2 i).length : ℝ) < δ * T then (1:ℝ≥0∞) else 0),
        ite_eq_left (Finset.mem_univ _)]
    have e3 : S13.gaussianWeight P 1 0 n.2.1 = γ n.2.1 := by
      rw [P309.gaussianWeight_prod]
      refine Finset.prod_congr rfl fun k _ => ?_
      simp
    rw [Finset.prod_mul_distrib, e2, freeMass, e3]
    split_ifs
    · rw [one_mul]; exact mul_assoc _ _ _
    · simp
  have e4 : ∀ (Y : F07.IntVec c.firsts), (∑' w : Fin c.key.schema.sweeps → List S08.RawMove,
      ∏ i, r i (w i).length * P1297.sweepWordMass c P Y i (w i)) ≤
      ∏ i : FreeSweep c, g i (Y (φ (.inl i)), Y (φ (.inr i))) := by
    intro Y
    rw [P309.tsum_fin_prod _ fun i (w : List S08.RawMove) =>
      r i w.length * P1297.sweepWordMass c P Y i w,
      ← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin c.key.schema.sweeps =>
        ¬ c.sweepRetained i.val)]
    refine (mul_le_of_le_one_right zero_le (Finset.prod_le_one fun i _ => ?_)).trans
      (Finset.prod_le_prod fun i _ => le_of_eq (tsum_congr fun w => ?_))
    · have h2 := not_not.1 i.2
      have h3 : i.1 ≠ i₀.1 := fun h => i₀.2 (h ▸ h2)
      simp only [P1297.sweepWordMass, h2, ite_true, r, h3, ite_false, one_mul, tsum_ite_eq, le_refl]
    · rw [P1297.sweepWordMass, ite_eq_right i.2, (hv Y i).1, (hv Y i).2]
      split_ifs
      · exact (mul_assoc _ _ _).symm
      · exact mul_zero _
  have e5 : ∀ i : FreeSweep c, ∑' z, g i z = ∑' m, r i.1 m * S13.positiveCountMass T m := by
    intro i
    simp only [g]
    rw [ENNReal.tsum_comm, ← word_sum]
    refine tsum_congr fun w => ?_
    rw [tsum_ite_eq']
  have e6 : ∏ i, ∑' z, g i z ≤ ENNReal.ofReal (δ * T) *
      ENNReal.ofReal (2 * Real.exp 2 * T) ^ (Fintype.card (FreeSweep c) - 1) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    refine mul_le_mul' ?_ ?_
    · rw [e5]
      simp only [r, ite_true, ite_mul, one_mul, zero_mul]
      exact count_short T _ (by positivity)
    · rw [← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ i₀),
        ← Finset.prod_const]
      refine Finset.prod_le_prod fun i hi => ?_
      have h3 : i.1 ≠ i₀.1 := fun h => Finset.ne_of_mem_erase hi (Subtype.ext h)
      rw [e5]
      simp only [r, h3, ite_false, one_mul]
      exact count_upper T hT.le
  rw [tsum_congr e1, ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  refine mul_le_mul' (chunk_free_sum c P hP) ?_
  rw [ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left]
  refine (ENNReal.tsum_le_tsum fun Y => mul_le_mul_right (e4 Y) _).trans ?_
  exact (paired_sum φ hφ P hP.le g).trans (mul_le_mul_right e6 _)

end CriticalFK.P1431
