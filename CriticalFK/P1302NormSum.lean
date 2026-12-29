import CriticalFK.P1302RefJoint

/-! P1302: finite sums for the normalizer of the nuisance stage. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1302
open I01

variable {c : FiniteChartCode}

/-- The ranks of the blocks add up: the image lattice is a product. -/
theorem kernel_order (hc : c.Separable) :
    Module.finrank ℤ (LinearMap.ker (compiledProgram c).compile.M) + ∑ b, blockRank c b ≤ c.firsts := by
  set M := (compiledProgram c).compile.M with hM
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker M)
  rw [M.quotKerEquivRange.finrank_eq] at h1
  have h2 : ∑ b, blockRank c b ≤ Module.finrank ℤ (LinearMap.range M) := by
    let j : ((b : Fin c.blocks) → (compiledProgram c).compile.lattice b) →ₗ[ℤ] LinearMap.range M :=
      { toFun := fun v => ⟨fun b => (v b).1, by
          have : (fun b => (v b).1) ∈ Submodule.pi Set.univ
              (fun b => LinearMap.range (F07.patchMap M b)) := fun b _ => (v b).2
          rw [← hc.2.1] at this
          exact this⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hj : Function.Injective j := fun v w h => by
      funext b
      exact Subtype.ext (congrFun (congrArg Subtype.val h) b)
    have := LinearMap.finrank_le_finrank_of_injective hj
    rwa [Module.finrank_pi_fintype] at this
  have h3 : Module.finrank ℤ (F07.IntVec c.firsts) = c.firsts := by simp [F07.IntVec]
  have h4 : Module.finrank ℤ (F07.IntVec c.key.schema.first.length) = c.firsts := h3
  omega

/-- Gaussian total of the completion fibre, for all blocks a. -/
theorem fibre_total (hc : c.Separable) {P : ℝ} (hP : 1 ≤ P) (a : BlockAtoms c)
    (e : F07.IntVec c.key.schema.chunks) :
    ∑' Y, S13.fiberMass (completionFiber c a e) P 1 0 Y ≤
      ENNReal.ofReal (8 * P) ^ (c.firsts - ∑ b, blockRank c b) := by
  have h := (coset_total_le (LinearMap.ker (compiledProgram c).compile.M) (ι := Fin 0)
    (fun i => i.elim0) (fun z => ⟨0, Submodule.zero_mem _, fun i => i.elim0⟩) hP
    (completionFiber c a e) (by
      intro o ho o' ho'
      refine ⟨?_, fun i => i.elim0⟩
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      funext b
      have h1 := (ho b).trans (ho' b).symm
      rw [P1117.eval_eq, P1117.eval_eq] at h1
      exact add_right_cancel (add_right_cancel h1))).2
  rw [P309.atomicLaw_univ] at h
  refine h.trans (pow_le_pow_right₀ (by rw [ENNReal.one_le_ofReal]; linarith) ?_)
  exact (Nat.sub_le _ _).trans (Nat.le_sub_of_add_le (kernel_order hc))

/-- Weight of the nuisance discrepancies. -/
def chunkWeight (c : FiniteChartCode) (P : ℝ) (e : F07.IntVec c.key.schema.chunks) : ℝ≥0∞ :=
  ∏ j, if c.chunkRetained j then (if e j = 0 then 1 else 0) else
    ENNReal.ofReal (Real.exp (-(e j : ℝ) ^ 2 / (2 * P)))

theorem chunk_total (c : FiniteChartCode) {P : ℝ} (hP : 1 ≤ P) :
    ∑' e, chunkWeight c P e ≤ ENNReal.ofReal (8 * Real.sqrt P) ^ freeChunks c := by
  have hs : 1 ≤ Real.sqrt P := Real.one_le_sqrt.2 hP
  unfold chunkWeight
  rw [P309.tsum_fin_prod c.key.schema.chunks fun j (n : ℤ) => if c.chunkRetained j then
    (if n = 0 then (1:ℝ≥0∞) else 0) else ENNReal.ofReal (Real.exp (-(n : ℝ) ^ 2 / (2 * P)))]
  calc _ ≤ ∏ j : Fin c.key.schema.chunks, if ¬ c.chunkRetained j then
        ENNReal.ofReal (8 * Real.sqrt P) else 1 := by
        refine Finset.prod_le_prod fun j _ => ?_
        by_cases hj : c.chunkRetained j
        · simp [hj]
        · simp only [hj, ite_false, not_false_eq_true, ite_true]
          refine le_trans (le_of_eq (tsum_congr fun n => ?_)) (gauss_sum_le hs)
          rw [div_pow, Real.sq_sqrt (by linarith)]
          congr 2
          ring
    _ = _ := by rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, freeChunks]

/-- Sum over all first coordinates: the endpoints of the sweeps are independent coordinates. -/
theorem ends_total {x : PalmSample} {P₀ : ℝ} {m : MosaicMarks} (hx : c.Realized x P₀ m) {P : ℝ}
    (hP : 1 ≤ P) (h : Fin c.key.schema.sweeps → S12.IntegerEndpoint → ℝ≥0∞) :
    2 * c.key.schema.sweeps ≤ c.firsts ∧
    ∑' Y : F07.IntVec c.firsts, S13.gaussianWeight P 1 0 Y * ∏ i, h i (sweepEnd c Y i) ≤
      ENNReal.ofReal (8 * P) ^ (c.firsts - 2 * c.key.schema.sweeps) * ∏ i, ∑' z, h i z := by
  have hn := P878.keys_nodup hx
  have hL : ∀ i : Fin c.key.schema.sweeps, ∃ k : Fin c.firsts,
      c.key.schema.first[k] = .sweepLeft i := fun i => by
    obtain ⟨k, hk, he⟩ := List.getElem_of_mem (P1117.sweep_keys i).1
    exact ⟨⟨k,hk⟩, he⟩
  have hR : ∀ i : Fin c.key.schema.sweeps, ∃ k : Fin c.firsts,
      c.key.schema.first[k] = .sweepRight i := fun i => by
    obtain ⟨k, hk, he⟩ := List.getElem_of_mem (P1117.sweep_keys i).2
    exact ⟨⟨k,hk⟩, he⟩
  choose kL hkL using hL
  choose kR hkR using hR
  let κ : Fin c.key.schema.sweeps ⊕ Fin c.key.schema.sweeps → Fin c.firsts := Sum.elim kL kR
  have hκ : Function.Injective κ := by
    rintro (i | i) (j | j) hij
    · have h1 := hkL i
      rw [show kL i = kL j from hij, hkL j] at h1
      exact congrArg _ (Fin.ext (S12.CoordinateKey.sweepLeft.inj h1).symm)
    · have h1 := hkL i
      rw [show kL i = kR j from hij, hkR j] at h1
      cases h1
    · have h1 := hkR i
      rw [show kR i = kL j from hij, hkL j] at h1
      cases h1
    · have h1 := hkR i
      rw [show kR i = kR j from hij, hkR j] at h1
      exact congrArg _ (Fin.ext (S12.CoordinateKey.sweepRight.inj h1).symm)
  let K := Finset.univ.image κ
  have hKc : K.card = 2 * c.key.schema.sweeps := by
    rw [Finset.card_image_of_injective _ hκ]
    simp [two_mul]
  have hcc : Kᶜ.card = c.firsts - 2 * c.key.schema.sweeps := by
    rw [Finset.card_compl, hKc, Fintype.card_fin]
  have hle : 2 * c.key.schema.sweeps ≤ c.firsts := by
    rw [← hKc]; simpa using Finset.card_le_univ K
  refine ⟨hle, ?_⟩
  let ε : Fin Kᶜ.card → Fin c.firsts := fun a => (Kᶜ.equivFin.symm a).1
  have hε : Function.Injective ε := fun a a' h => Kᶜ.equivFin.symm.injective (Subtype.ext h)
  let split : F07.IntVec c.firsts → (Fin c.key.schema.sweeps → S12.IntegerEndpoint) ×
      (Fin Kᶜ.card → ℤ) := fun Y => (fun i => (Y (kL i), Y (kR i)), fun a => Y (ε a))
  have hsplit : Function.Injective split := by
    intro Y Y' hY
    funext k
    by_cases hk : k ∈ K
    · obtain ⟨i | i, -, rfl⟩ := Finset.mem_image.1 hk
      · exact congrArg Prod.fst (congrFun (congrArg Prod.fst hY) i)
      · exact congrArg Prod.snd (congrFun (congrArg Prod.fst hY) i)
    · have := congrFun (congrArg Prod.snd hY) (Kᶜ.equivFin ⟨k, Finset.mem_compl.2 hk⟩)
      simpa only [split, ε, Equiv.symm_apply_apply] using this
  let f : (Fin c.key.schema.sweeps → S12.IntegerEndpoint) × (Fin Kᶜ.card → ℤ) → ℝ≥0∞ :=
    fun w => (∏ a, gaussFactor P (w.2 a)) * ∏ i, h i (w.1 i)
  calc _ ≤ ∑' Y, f (split Y) := by
        refine ENNReal.tsum_le_tsum fun Y => ?_
        refine mul_le_mul' (weight_le_factors P ε hε Y) (le_of_eq ?_)
        refine Finset.prod_congr rfl fun i _ => ?_
        change h i (firstValue c Y (.sweepLeft i), firstValue c Y (.sweepRight i)) = _
        rw [← hkL i, ← hkR i, firstValue_at hn, firstValue_at hn]
    _ ≤ ∑' w, f w := ENNReal.tsum_comp_le_tsum_of_injective hsplit f
    _ = (∏ i, ∑' z, h i z) * ∑' w : Fin Kᶜ.card → ℤ, ∏ a, gaussFactor P (w a) := by
        rw [ENNReal.tsum_prod', ← P309.tsum_fin_prod, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun u => ?_
        simp only [f]
        rw [ENNReal.tsum_mul_right, mul_comm]
    _ ≤ _ := by
        rw [mul_comm, ← hcc]
        exact mul_le_mul' (factors_total hP _) le_rfl

/-- A product of split factors: all factors in the first part, or one in the second. -/
theorem prod_split {ι : Type} [DecidableEq ι] (s : Finset ι) (a b d : ι → ℝ≥0∞) (h : ∀ i, a i ≤ b i + d i) :
    ∏ i ∈ s, a i ≤ ∏ i ∈ s, b i + ∑ i ∈ s, d i * ∏ j ∈ s.erase i, a j := by
  have key : ∏ i ∈ s, a i ≤ ∏ i ∈ s, min (a i) (b i) + ∑ i ∈ s, d i * ∏ j ∈ s.erase i, a j := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have ha : a i ≤ min (a i) (b i) + d i := by
        rcases le_total (a i) (b i) with h1 | h1
        · rw [min_eq_left h1]; exact le_self_add
        · rw [min_eq_right h1]; exact h i
      have hm : ∏ i ∈ s, min (a i) (b i) ≤ ∏ i ∈ s, a i :=
        Finset.prod_le_prod fun i _ => min_le_left _ _
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi,
        Finset.erase_insert hi]
      have h3 : a i * ∑ j ∈ s, d j * ∏ k ∈ s.erase j, a k =
          ∑ j ∈ s, d j * ∏ k ∈ (insert i s).erase j, a k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hij : i ≠ j := fun h => hi (h ▸ hj)
        rw [Finset.erase_insert_of_ne hij, Finset.prod_insert fun h => hi (Finset.mem_of_mem_erase h)]
        ring
      calc _ ≤ a i * (∏ i ∈ s, min (a i) (b i) + ∑ j ∈ s, d j * ∏ k ∈ s.erase j, a k) := by gcongr
        _ = a i * ∏ i ∈ s, min (a i) (b i) + ∑ j ∈ s, d j * ∏ k ∈ (insert i s).erase j, a k := by
            rw [mul_add, h3]
        _ ≤ (min (a i) (b i) * ∏ i ∈ s, min (a i) (b i) + d i * ∏ i ∈ s, a i) +
              ∑ j ∈ s, d j * ∏ k ∈ (insert i s).erase j, a k := by
            gcongr
            calc _ ≤ (min (a i) (b i) + d i) * ∏ i ∈ s, min (a i) (b i) := by gcongr
              _ ≤ _ := by rw [add_mul]; gcongr
        _ = _ := by rw [add_assoc]
  exact key.trans (by gcongr; exact min_le_right _ _)

end CriticalFK.P1302
