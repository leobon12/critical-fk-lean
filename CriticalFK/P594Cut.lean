import CriticalFK.P594Defs
import CriticalFK.P188Density

/-! P594: cutoffs, the first hole in a fixed order, and the area of the nodes. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P594
open I01

/-- A continuous cutoff: one on [1/m,m], zero outside of [1/(2m),2m]. -/
def cutoff (m : ℕ) (t : ℝ) : ℝ := max 0 (min 1 (min (2 * m * t - 1) (2 - t / m)))

theorem cutoff_continuous (m : ℕ) : Continuous (cutoff m) := by unfold cutoff; fun_prop

theorem cutoff_nonneg (m : ℕ) (t : ℝ) : 0 ≤ cutoff m t := le_max_left _ _

theorem cutoff_le (m : ℕ) (t : ℝ) : cutoff m t ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem cutoff_zero (m : ℕ) : cutoff m 0 = 0 := by
  unfold cutoff
  refine max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans ?_))
  norm_num

theorem cutoff_ne {m : ℕ} (hm : 0 < m) {t : ℝ} (h : cutoff m t ≠ 0) :
    1 / (2 * m) ≤ t ∧ t ≤ 2 * m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : 0 < min 1 (min (2 * m * t - 1) (2 - t / m)) := by
    by_contra h2
    exact h (max_eq_left (not_lt.1 h2))
  have h2 := (lt_min_iff.1 (lt_min_iff.1 h1).2)
  constructor
  · rw [div_le_iff₀ (by positivity)]; linarith [h2.1]
  · have : t / m < 2 := by linarith [h2.2]
    rw [div_lt_iff₀ hm'] at this; exact this.le

theorem cutoff_one {m : ℕ} {t : ℝ} (ht : 0 < t) (h1 : 1 / t ≤ m) (h2 : t ≤ m) :
    cutoff m t = 1 := by
  have hm' : (0 : ℝ) < m := ht.trans_le h2
  have a1 : 1 ≤ m * t := by rwa [div_le_iff₀ ht] at h1
  have a2 : t / m ≤ 1 := (div_le_one hm').2 h2
  unfold cutoff
  rw [min_eq_left (le_min (by nlinarith) (by linarith)), max_eq_right zero_le_one]

theorem cutoff_eventually {t : ℝ} (ht : 0 < t) : ∀ᶠ m : ℕ in atTop, cutoff m t = 1 := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 / t),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop t] with m h1 h2
  exact cutoff_one ht h1 h2

/-! First choice. -/

def firstWeight (u : ℕ → ℝ) (k : ℕ) : ℝ := u k * ∏ i ∈ Finset.range k, (1 - u i)

theorem sum_firstWeight (u : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, firstWeight u k = 1 - ∏ i ∈ Finset.range K, (1 - u i) := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, ih, Finset.prod_range_succ, firstWeight]; ring

section
variable {u : ℕ → ℝ} (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 1)
include h0 h1

theorem rest_mem (K : ℕ) : 0 ≤ ∏ i ∈ Finset.range K, (1 - u i) ∧
    ∏ i ∈ Finset.range K, (1 - u i) ≤ 1 :=
  ⟨Finset.prod_nonneg fun i _ => by linarith [h1 i],
    Finset.prod_le_one₀ (fun i _ => by linarith [h1 i]) fun i _ => by linarith [h0 i]⟩

theorem firstWeight_nonneg (k : ℕ) : 0 ≤ firstWeight u k :=
  mul_nonneg (h0 k) (rest_mem h0 h1 k).1

theorem firstWeight_le (k : ℕ) : firstWeight u k ≤ 1 :=
  (mul_le_of_le_one_right (h0 k) (rest_mem h0 h1 k).2).trans (h1 k)

omit h0 h1 in
theorem sum_firstWeight_one {i : ℕ} (hi : u i = 1) {K : ℕ} (hK : i < K) :
    ∑ k ∈ Finset.range K, firstWeight u k = 1 := by
  rw [sum_firstWeight, Finset.prod_eq_zero (Finset.mem_range.2 hK) (by simp [hi]), sub_zero]

theorem sum_firstWeight_le (K : ℕ) : ∑ k ∈ Finset.range K, firstWeight u k ≤ 1 := by
  rw [sum_firstWeight]; linarith [(rest_mem h0 h1 K).1]
end

theorem tendsto_firstWeight {u : ℕ → ℕ → ℝ} {v : ℕ → ℝ}
    (h : ∀ i, Tendsto (fun j => u j i) atTop (𝓝 (v i))) (k : ℕ) :
    Tendsto (fun j => firstWeight (u j) k) atTop (𝓝 (firstWeight v k)) :=
  (h k).mul (tendsto_finsetProd _ fun i _ => tendsto_const_nhds.sub (h i))

/-! A prefix has a smaller code. -/

theorem encode_prefix : ∀ {a l : List ℕ}, a <+: l → Encodable.encode a ≤ Encodable.encode l
  | [], l, _ => by simp
  | x :: a, [], h => by simp at h
  | x :: a, y :: l, h => by
    obtain ⟨rfl, h'⟩ := List.cons_prefix_cons.1 h
    rw [Encodable.encode_list_cons, Encodable.encode_list_cons]
    exact Nat.succ_le_succ (by
      rcases (encode_prefix h').eq_or_lt with h | h
      · exact (congrArg _ h).le
      · exact (Nat.pair_lt_pair_right _ h).le)

/-! Nodes. -/

theorem setArea_nodeArea (v : Unit ⊕ S12.PrimaryNode) : setArea (nodeArea v) v = v := by
  cases v <;> rfl

theorem nodeArea_setArea (s : ℝ≥0∞) (v : S12.PrimaryNode) :
    nodeArea (setArea s (.inr v)) = s := rfl

theorem setArea_setArea (s t : ℝ≥0∞) (v : Unit ⊕ S12.PrimaryNode) :
    setArea s (setArea t v) = setArea s v := by cases v <;> rfl

theorem continuous_nodeArea : Continuous nodeArea := by
  refine continuous_sum_dom.2 ⟨continuous_const, ?_⟩
  change Continuous fun v : S12.PrimaryNode => v.2.2.2.2.2.1
  fun_prop

theorem continuous_setArea : Continuous fun q : ℝ≥0∞ × (Unit ⊕ S12.PrimaryNode) =>
    setArea q.1 q.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s, v⟩
  cases v with
  | inl w =>
    have h : ∀ᶠ q : ℝ≥0∞ × (Unit ⊕ S12.PrimaryNode) in 𝓝 (s, .inl w),
        setArea q.1 q.2 = .inl () := by
      have : IsOpen (range (Sum.inl : Unit → Unit ⊕ S12.PrimaryNode)) := isOpen_range_inl
      filter_upwards [(this.preimage continuous_snd).mem_nhds ⟨w, rfl⟩] with q hq
      obtain ⟨_, hq⟩ := hq
      rw [← hq]; rfl
    exact continuousAt_const.congr (h.mono fun _ h => h.symm)
  | inr w =>
    have ho : Topology.IsOpenEmbedding
        (Prod.map id Sum.inr : ℝ≥0∞ × S12.PrimaryNode → ℝ≥0∞ × (Unit ⊕ S12.PrimaryNode)) :=
      Topology.IsOpenEmbedding.id.prodMap Topology.IsOpenEmbedding.inr
    refine (ho.continuousAt_iff (x := (s, w))).1 ?_
    change ContinuousAt (fun q : ℝ≥0∞ × S12.PrimaryNode =>
      (Sum.inr (q.2.1,q.2.2.1,q.2.2.2.1,q.2.2.2.2.1,q.2.2.2.2.2.1,q.1,q.2.2.2.2.2.2.2) :
        Unit ⊕ S12.PrimaryNode)) (s, w)
    exact (continuous_inr.comp (by fun_prop)).continuousAt

theorem limit_area (z : PrimaryLimit) (a : S12.Address) : z.area a = nodeArea (z.tree a) := by
  unfold PrimaryLimit.area PrimaryLimit.node nodeArea
  cases z.tree a <;> rfl

/-- The finite node carries the area of its disk. -/
theorem finite_nodeArea (x : PalmSample) (P unit : ℝ) (a : S12.Address) :
    nodeArea (finitePrimary x P unit a) = ENNReal.ofReal (unit * (diskSize a x : ℝ)) := by
  unfold finitePrimary diskSize nodeArea
  cases finiteCaller x a <;> simp [callerNode]

theorem pairAreaUnit_nonneg (P : ℝ) : 0 ≤ pairAreaUnit P := by unfold pairAreaUnit; positivity

/-- The tree with the hole filled by v triangles. -/
def refill (P : ℝ) (l : S12.Address) (T : S12.PrimaryInput) (v : ℕ) : S12.PrimaryInput := fun a =>
  if Above a l then setArea (nodeArea (T a) + ENNReal.ofReal (pairAreaUnit P * v)) (T a) else T a

theorem refill_out {P : ℝ} {l : S12.Address} {x : PalmSample} {a : S12.Address} (ha : ¬ l <+: a)
    (h : Above a l → diskSize l x ≤ diskSize a x) (v : ℕ) :
    refill P l (outTree P l x) v a = if Above a l then
      setArea (ENNReal.ofReal (pairAreaUnit P * ((diskSize a x : ℝ) - diskSize l x + v)))
        (finitePrimary x P (pairAreaUnit P) a)
      else finitePrimary x P (pairAreaUnit P) a := by
  by_cases hab : Above a l
  · have h' : (0 : ℝ) ≤ (diskSize a x : ℝ) - diskSize l x := by
      have := h hab
      rw [sub_nonneg]; exact_mod_cast this
    simp only [refill, outTree, ha, hab, ite_true, ite_false]
    cases hv : finitePrimary x P (pairAreaUnit P) a with
    | inl w => rfl
    | inr w =>
      rw [nodeArea_setArea, setArea_setArea, ← ENNReal.ofReal_add
        (mul_nonneg (pairAreaUnit_nonneg P) h') (mul_nonneg (pairAreaUnit_nonneg P) v.cast_nonneg),
        ← mul_add]
  · simp [refill, outTree, ha, hab]

/-- With the true filling this is the finite tree. -/
theorem refill_self {P : ℝ} {l : S12.Address} {x : PalmSample} {a : S12.Address} (ha : ¬ l <+: a)
    (h : Above a l → diskSize l x ≤ diskSize a x) :
    refill P l (outTree P l x) (diskSize l x) a = finitePrimary x P (pairAreaUnit P) a := by
  rw [refill_out ha h]
  split_ifs with hab
  · rw [sub_add_cancel, ← finite_nodeArea, setArea_nodeArea]
  · rfl

end CriticalFK.P594
