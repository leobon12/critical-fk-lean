import CriticalFK.P2088Point
import CriticalFK.P1955Mean
import CriticalFK.P1955Free

/-! P2088: a linear relation between the discrepancies in which a slice occurs that no block retains. Its integer has the free Gaussian weight at
the scale √P, so each of its values is a small part of the free mass, uniformly in the blocks and in all other integers. The argument of
`P1955Mean`, for a set of stages which depends on the discrepancies of the blocks. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P2088
open I01 P1431 P1406 P1298 P1955

/-- `P1955.prod_slab` with a bound for every coordinate. -/
theorem prod_slab {ι E : Type} [Fintype ι] [Inhabited E] (h : ι → E → ℝ≥0∞) (S : (ι → E) → Prop)
    (i₀ : ι) (m : ι → ℝ≥0∞) (ε : ℝ≥0∞) (hm : ∀ i, ∑' y, h i y ≤ m i)
    (H : ∀ x, ∑' y, (if S (Function.update x i₀ y) then h i₀ y else 0) ≤ ε * m i₀) :
    ∑' x : ι → E, (if S x then ∏ i, h i (x i) else 0) ≤ ε * ∏ i, m i := by
  let e := Equiv.funSplitAt i₀ E
  have h0 : ∀ y r, e.symm (y, r) i₀ = y := fun y r => by simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
  have h1 : ∀ y r (j : {j // j ≠ i₀}), e.symm (y, r) j.1 = r j := fun y r j => by
    simp [e, Equiv.funSplitAt, Equiv.piSplitAt, j.2]
  have h2 : ∀ y r, e.symm (y, r) = Function.update (e.symm (default, r)) i₀ y := fun y r => by
    funext j
    by_cases hj : j = i₀
    · subst hj; rw [h0, Function.update_self]
    · rw [Function.update_of_ne hj, h1 y r ⟨j, hj⟩, h1 default r ⟨j, hj⟩]
  have h3 : ∀ r y, (if S (e.symm (y, r)) then ∏ i, h i (e.symm (y, r) i) else 0) =
      (∏ j : {j // j ≠ i₀}, h j.1 (r j)) *
        (if S (Function.update (e.symm (default, r)) i₀ y) then h i₀ y else 0) := fun r y => by
    rw [← h2, Fintype.prod_eq_mul_prod_subtype_ne _ i₀, h0]
    simp only [h1]
    split_ifs
    · rw [mul_comm]
    · rw [mul_zero]
  rw [← e.symm.tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]
  simp only [h3, ENNReal.tsum_mul_left]
  refine (ENNReal.tsum_le_tsum fun r => mul_le_mul_right (H _) _).trans ?_
  rw [ENNReal.tsum_mul_right, tsum_pi fun (j : {j // j ≠ i₀}) y => h j.1 y]
  refine (mul_le_mul_left (Finset.prod_le_prod fun j _ => hm j.1) _).trans (le_of_eq ?_)
  rw [Fintype.prod_eq_mul_prod_subtype_ne m i₀]; ring

/-- **The values of the free slices** which satisfy one relation. -/
theorem chunk_relation (c : FiniteChartCode) (v : Fin c.key.schema.chunks → ℤ) (j₀ : Fin c.key.schema.chunks) (hv : v j₀ ≠ 0)
    (hj : ¬ c.chunkRetained j₀) {ε : ℝ} (hε : 0 < ε) : ∃ P₀ : ℝ, ∀ P ≥ P₀, 1 < P → ∀ x : ℤ,
      ∑' e : F07.IntVec c.key.schema.chunks, (if ∑ j, v j * e j + x = 0 then ∏ j, chunkWeight c P j (e j) else 0) ≤
        ENNReal.ofReal ε * ENNReal.ofReal (4 * Real.exp 1 * Real.sqrt P) ^ Fintype.card (FreeChunk c) := by
  refine ⟨(1 / ε) ^ 2, fun P hP hP1 x => ?_⟩
  have h1 : (1 : ℝ) ≤ Real.sqrt P := Real.one_le_sqrt.2 hP1.le
  have h2 : 1 / ε ≤ Real.sqrt P := Real.le_sqrt_of_sq_le hP
  obtain ⟨R, hR⟩ : ∃ R : (Fin c.key.schema.chunks → ℤ) → Prop, ∀ e, R e ↔ ∑ j, v j * e j + x = 0 := ⟨_, fun _ => Iff.rfl⟩
  let m (j : Fin c.key.schema.chunks) : ℝ≥0∞ := if c.chunkRetained j then 1 else ENNReal.ofReal (4 * Real.exp 1 * Real.sqrt P)
  have hm : ∏ j, m j = ENNReal.ofReal (4 * Real.exp 1 * Real.sqrt P) ^ Fintype.card (FreeChunk c) := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun j => ¬ c.chunkRetained j) m,
      Finset.prod_congr rfl fun j _ => show m j.1 = ENNReal.ofReal (4 * Real.exp 1 * Real.sqrt P) from ite_eq_right j.2,
      Finset.prod_const, Finset.card_univ,
      Finset.prod_eq_one fun j _ => show m j.1 = 1 from ite_eq_left (not_not.1 j.2), mul_one]
  rw [← hm]
  refine le_trans (le_of_eq (tsum_congr fun e => if_congr (hR e).symm rfl rfl)) (prod_slab (chunkWeight c P) R j₀ m _ (fun j => ?_) fun e => ?_)
  · simp only [m, chunkWeight]
    split_ifs
    · rw [tsum_ite_eq]
    · exact gw_sum h1
  · have h3 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ε * m j₀ := by
      rw [show m j₀ = _ from ite_eq_right hj, ← ENNReal.ofReal_mul hε.le, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀ hε] at h2
      have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
      nlinarith
    refine le_trans ?_ h3
    let y₀ : ℤ := -(∑ j ∈ Finset.univ.erase j₀, v j * e j + x) / v j₀
    have h4 : ∀ (y : ℤ) (e' : Fin c.key.schema.chunks → ℤ), e' j₀ = y → (∀ j ≠ j₀, e' j = e j) → R e' → y = y₀ := by
      intro y e' g1 g2 hy
      rw [hR, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), g1, Finset.sum_congr rfl fun j hj => by
        rw [g2 j (Finset.ne_of_mem_erase hj)]] at hy
      simp only [y₀]
      rw [show -(∑ j ∈ Finset.univ.erase j₀, v j * e j + x) = v j₀ * y by linarith, Int.mul_ediv_cancel_left _ hv]
    refine (tsum_eq_single y₀ fun y hy => ite_eq_right fun h =>
      hy (h4 y _ (dite_eq_left rfl) (fun j hj => dite_eq_right hj) h)).le.trans ?_
    split_ifs
    · rw [chunkWeight, ite_eq_right hj]; exact gw_le_one _ _
    · exact zero_le

/-- Free weight of the first integers and of the words. -/
def rest (c : FiniteChartCode) (P : ℝ) (p : F07.IntVec c.firsts × (Fin c.key.schema.sweeps → List S08.RawMove)) : ℝ≥0∞ :=
  (∏ k, gw P (p.1 k)) * ∏ i, P1297.sweepWordMass c P p.1 i (p.2 i)

theorem rest_sum (c : FiniteChartCode) {P : ℝ} (hP : 1 < P) : ∑' p, rest c P p ≤
    ENNReal.ofReal (4 * Real.exp 1 * P) ^ (c.firsts - 2 * Fintype.card (FreeSweep c)) *
      ENNReal.ofReal (2 * Real.exp 2 * F05.peelingTime P) ^ Fintype.card (FreeSweep c) := by
  obtain ⟨φ, hφ, hv⟩ := sweep_coordinates c
  have hT : 1 < F05.peelingTime P := one_lt_peeling hP
  have e4 : ∀ (Y : F07.IntVec c.firsts), (∑' w : Fin c.key.schema.sweeps → List S08.RawMove,
      ∏ i, P1297.sweepWordMass c P Y i (w i)) ≤
      ∏ i : FreeSweep c, ending (F05.peelingTime P) (Y (φ (.inl i)), Y (φ (.inr i))) := by
    intro Y
    rw [P309.tsum_fin_prod _ fun i (w : List S08.RawMove) => P1297.sweepWordMass c P Y i w,
      ← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin c.key.schema.sweeps =>
        ¬ c.sweepRetained i.val)]
    refine (mul_le_of_le_one_right zero_le (Finset.prod_le_one fun i _ => ?_)).trans
      (Finset.prod_le_prod fun i _ => le_of_eq (tsum_congr fun w => ?_))
    · have h2 := not_not.1 i.2
      simp only [P1297.sweepWordMass, h2, ite_true, tsum_ite_eq, le_refl]
    · rw [P1297.sweepWordMass, ite_eq_right i.2, (hv Y i).1, (hv Y i).2]
  rw [ENNReal.tsum_prod']
  simp only [rest, ENNReal.tsum_mul_left]
  refine (ENNReal.tsum_le_tsum fun Y => mul_le_mul_right (e4 Y) _).trans ?_
  refine (paired_sum φ hφ P hP.le fun _ => ending (F05.peelingTime P)).trans (mul_le_mul_right ?_ _)
  refine (Finset.prod_le_prod fun i _ => ending_sum hT.le).trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ]

abbrev Discs (c : FiniteChartCode) := (b : Fin c.blocks) → Fin (compiledLayout c b).chunks.length → ℤ

/-- Discrepancies of the slices from those of the places in the blocks. -/
def spread (c : FiniteChartCode) (d : Discs c) (j : Fin c.key.schema.chunks) : ℤ :=
  ∑ b, ∑ i : Fin (compiledLayout c b).chunks.length, if (compiledLayout c b).chunks[i] = j then d b i else 0

/-- **Rows and discrepancies.** `P1431.fibre_mass` before the sum over the discrepancies. -/
theorem fibre_split (c : FiniteChartCode) (hc : c.Separable) (δ C P : ℝ) (hP : 1 < P)
    (h : ∀ (b : Fin c.blocks) (o : Fin (c.dim b) → ℤ)
      (n : Fin (compiledLayout c b).chunks.length → ℕ)
      (d : Fin (compiledLayout c b).chunks.length → ℤ),
      referenceBlockLaw c b P {z | (∀ i, δ * F05.peelingTime P ≤ (z.1.1.1.1 i : ℝ)) ∧
          z.1.2 = o ∧ z.1.1.2.1 = n ∧ rawDiscrepancy z.1.1 = d} ≤
        ENNReal.ofReal (C * (P ^ Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) *
          ∏ j, runLaw (n j) (d j)) (Y : F07.IntVec c.firsts) :
    ∃ ρ : Discs c → ℝ≥0∞, ∑' d, ρ d = 1 ∧ ∀ (e : F07.IntVec c.key.schema.chunks) (T : (Fin c.key.schema.chunks → ℤ) → Prop),
      (Measure.pi fun b => referenceBlockLaw c b P)
        {a | a ∈ longBlocks c δ P ∧ Y ∈ completionFiber c a e ∧ T (blockDisc c a)} ≤
      (∏ b, ENNReal.ofReal (C * (P ^ Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹)) *
        ∑' d, if T (spread c d) then ρ d else 0 := by
  have := fun b => blockLaw_probability c b P
  choose k i hk hi using fun b j => outer_coordinate c hc b j
  let n (b : Fin c.blocks) (j : Fin (compiledLayout c b).chunks.length) : ℕ := (Y (k b j)).toNat
  refine ⟨fun d => ∏ b, ∏ j, runLaw (n b j) (d b j), ?_, fun e T => ?_⟩
  · rw [P562.tsum_fin_dependent_prod fun b (d : Fin (compiledLayout c b).chunks.length → ℤ) => ∏ j, runLaw (n b j) (d j)]
    refine Finset.prod_eq_one fun b _ => ?_
    rw [P309.tsum_fin_prod _ fun j d => runLaw (n b j) d]
    simp only [runLaw_sum, Finset.prod_const_one]
  let o (d : Discs c) (b : Fin c.blocks) : Fin (c.dim b) → ℤ := (compiledProgram c).eval Y (fun j => e j + spread c d j) b
  let S (d : Discs c) (b : Fin c.blocks) : Set (BlockAtom c b) :=
    {z | (∀ i, δ * F05.peelingTime P ≤ (z.1.1.1.1 i : ℝ)) ∧
          z.1.2 = o d b ∧ z.1.1.2.1 = n b ∧ rawDiscrepancy z.1.1 = d b}
  have hsup : ∀ᵐ a ∂(Measure.pi fun b => referenceBlockLaw c b P), a ∈ supported c :=
    blocks_supported c hc P hP
  have hsub : {a : BlockAtoms c | a ∈ longBlocks c δ P ∧ Y ∈ completionFiber c a e ∧ T (blockDisc c a)}
      ≤ᵐ[Measure.pi fun b => referenceBlockLaw c b P]
      (⋃ d : Discs c, {a | T (spread c d) ∧ a ∈ univ.pi (S d)} : Set (BlockAtoms c)) := by
    filter_upwards [hsup] with a ha hY
    obtain ⟨h1, h2, h5⟩ := hY
    refine mem_iUnion.2 ⟨fun b => rawDiscrepancy (a b).1.1, h5, fun b _ => ⟨h1 b, (h2 b).symm, ?_, rfl⟩⟩
    funext j
    have h3 := (ha b).2 (i b j) _ (hi b j (a b).1.1)
    have h4 := congrFun (h2 b) (i b j)
    rw [hk b j, h3] at h4
    simp only [n, h4, Int.toNat_natCast]
  refine (measure_mono_ae hsub).trans ((measure_iUnion_le _).trans ?_)
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun d => ?_
  by_cases hT : T (spread c d)
  · simp only [hT, true_and, ite_true]
    refine (Measure.pi_pi _ _).le.trans ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun b _ => h b (o d b) (n b) (d b)
  · simp [hT]

/-- The stages which satisfy the relation v·disc = q over the blocks a. -/
def onPlane (c : FiniteChartCode) (v : Fin c.key.schema.chunks → ℤ) (q : ℤ) (a : BlockAtoms c) : Set (NuisanceStage c) :=
  {n | ∑ j, v j * (n.1 j + blockDisc c a j) = q}

theorem plane_mean (c : FiniteChartCode) (hc : c.Separable) (v : Fin c.key.schema.chunks → ℤ) (q : ℤ) (δ C P : ℝ) (θ : ℝ≥0∞)
    (hC : 0 ≤ C) (hP : 1 < P)
    (hB : ∀ x : ℤ, ∑' e : F07.IntVec c.key.schema.chunks, (if ∑ j, v j * e j + x = 0 then ∏ j, chunkWeight c P j (e j) else 0) ≤
      θ * ENNReal.ofReal (4 * Real.exp 1 * Real.sqrt P) ^ Fintype.card (FreeChunk c))
    (h : ∀ (b : Fin c.blocks) (o : Fin (c.dim b) → ℤ)
      (n : Fin (compiledLayout c b).chunks.length → ℕ)
      (d : Fin (compiledLayout c b).chunks.length → ℤ),
      referenceBlockLaw c b P {z | (∀ i, δ * F05.peelingTime P ≤ (z.1.1.1.1 i : ℝ)) ∧
          z.1.2 = o ∧ z.1.1.2.1 = n ∧ rawDiscrepancy z.1.1 = d} ≤
        ENNReal.ofReal (C * (P ^ Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) *
          ∏ j, runLaw (n j) (d j)) :
    ∫⁻ a in longBlocks c δ P, total c (onPlane c v q a) P a ∂(Measure.pi fun b => referenceBlockLaw c b P) ≤
      θ * ENNReal.ofReal (sizeConst c C) := by
  have := fun b => blockLaw_probability c b P
  set μ := Measure.pi fun b => referenceBlockLaw c b P
  set T := F05.peelingTime P with hTdef
  have hT : 0 < T := peelingTime_pos hP
  have hP0 : 0 < P := by linarith
  have hS : 0 < Real.sqrt P := Real.sqrt_pos.2 hP0
  set κ : ℝ≥0∞ := ∏ b, ENNReal.ofReal
    (C * (P ^ Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) with hκ
  choose ρ hρ hρ' using fibre_split c hc δ C P hP h
  let W (e : F07.IntVec c.key.schema.chunks) : ℝ≥0∞ := ∏ j, chunkWeight c P j (e j)
  let L (e d : Fin c.key.schema.chunks → ℤ) : Prop := ∑ j, v j * (e j + d j) = q
  have h1 : ∀ n : NuisanceStage c, ∫⁻ a in longBlocks c δ P,
      (if n ∈ onPlane c v q a then nuisanceMass c P a n else 0) ∂μ ≤
        κ * ∑' d, rest c P n.2 * (ρ n.2.1 d * if L n.1 (spread c d) then W n.1 else 0) := by
    intro n
    let S : Set (BlockAtoms c) := {a | n.2.1 ∈ completionFiber c a n.1 ∧ L n.1 (blockDisc c a)}
    have hS : MeasurableSet S := (Set.to_countable _).measurableSet
    have e : ∀ a : BlockAtoms c, (if n ∈ onPlane c v q a then nuisanceMass c P a n else 0) =
        S.indicator (fun _ => W n.1 * rest c P n.2) a := by
      intro a
      rw [nuisance_free, freeMass_eq c hP0, indicator_apply]
      by_cases g1 : n ∈ onPlane c v q a
      · by_cases g2 : n.2.1 ∈ completionFiber c a n.1
        · rw [ite_eq_left g1, ite_eq_left g2, ite_eq_left (show a ∈ S from ⟨g2, g1⟩)]; rfl
        · rw [ite_eq_left g1, ite_eq_right g2, ite_eq_right fun g : a ∈ S => g2 g.1]
      · rw [ite_eq_right g1, ite_eq_right fun g : a ∈ S => g1 g.2]
    rw [lintegral_congr e, lintegral_indicator_const hS, Measure.restrict_apply hS]
    have g : S ∩ longBlocks c δ P = {a | a ∈ longBlocks c δ P ∧ n.2.1 ∈ completionFiber c a n.1 ∧ L n.1 (blockDisc c a)} :=
      Set.ext fun a => ⟨fun g => ⟨g.2, g.1⟩, fun g => ⟨g.2, g.1⟩⟩
    rw [g]
    refine (mul_le_mul_right (hρ' n.2.1 n.1 (L n.1)) _).trans (le_of_eq ?_)
    rw [mul_left_comm, ← ENNReal.tsum_mul_left]
    refine congrArg (κ * ·) (tsum_congr fun d => ?_)
    split_ifs <;> ring
  have h2 : ∑' n : NuisanceStage c, ∑' d, rest c P n.2 * (ρ n.2.1 d * if L n.1 (spread c d) then W n.1 else 0) ≤
      θ * freeSize c P := by
    rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
    have g : ∀ p : F07.IntVec c.firsts × (Fin c.key.schema.sweeps → List S08.RawMove),
        ∑' e, ∑' d, rest c P p * (ρ p.1 d * if L e (spread c d) then W e else 0) ≤
          rest c P p * (θ * ENNReal.ofReal (4 * Real.exp 1 * Real.sqrt P) ^ Fintype.card (FreeChunk c)) := by
      intro p
      rw [ENNReal.tsum_comm]
      simp only [ENNReal.tsum_mul_left]
      refine mul_le_mul_right ?_ _
      refine (ENNReal.tsum_le_tsum fun d => mul_le_mul_right (le_trans (le_of_eq (tsum_congr fun e => ?_))
        (hB (∑ j, v j * spread c d j - q))) _).trans ?_
      · refine if_congr ?_ rfl rfl
        simp only [L, mul_add, Finset.sum_add_distrib]
        constructor <;> intro h <;> linarith
      · rw [ENNReal.tsum_mul_right, hρ, one_mul]
    refine (ENNReal.tsum_le_tsum g).trans ?_
    rw [ENNReal.tsum_mul_right]
    refine (mul_le_mul_left (rest_sum c hP) _).trans (le_of_eq ?_)
    simp only [freeSize]; ring
  have h2' : ∫⁻ a in longBlocks c δ P, total c (onPlane c v q a) P a ∂μ ≤ completionScale c P * (κ * (θ * freeSize c P)) := by
    unfold total
    rw [lintegral_const_mul _ (measurable_of_countable _), lintegral_tsum fun n => (measurable_of_countable _).aemeasurable]
    refine mul_le_mul_right ((ENNReal.tsum_le_tsum h1).trans ?_) _
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right h2 _
  have h3 : κ = ENNReal.ofReal (C ^ c.blocks *
      (P ^ ∑ b, Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) := by
    rw [hκ, ← ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  obtain ⟨φ, hφ, -⟩ := sweep_coordinates c
  have hD : 2 * Fintype.card (FreeSweep c) ≤ c.firsts := by
    have := Fintype.card_le_of_injective φ hφ
    rw [Fintype.card_sum, Fintype.card_fin] at this
    omega
  have h4 : completionScale c P * (freeSize c P * κ) ≤ ENNReal.ofReal (sizeConst c C) := by
    rw [h3, completionScale, freeSize, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (powers P T (Real.sqrt P) (4 * Real.exp 1)
      (2 * Real.exp 2) (C ^ c.blocks) hP.le hT hS (by positivity) (by positivity)
      (by positivity) _ _ _ _ _ hD (rank_le c))
  refine h2'.trans (le_trans (le_of_eq ?_) (mul_le_mul_right h4 θ))
  ring

end CriticalFK.P2088
