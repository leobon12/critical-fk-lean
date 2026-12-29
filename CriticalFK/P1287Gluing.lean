import CriticalFK.P506Plan

/-! P1287: gluing finitely many valid flag lines, first inside one code and
then along a finite list of codes. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P1287
open I01 P506

section Chain
variable {X : Type*}

/-- The chain before the clamp. -/
def rawChain (k : ℕ) (f : ℕ → ℝ → X) (u : ℝ) : X :=
  f (min ⌊u⌋₊ (k-1)) (u - (min ⌊u⌋₊ (k-1) : ℕ))

theorem rawChain_on {k : ℕ} {f : ℕ → ℝ → X}
    (hs : ∀ i, i+1 < k → f i 1 = f (i+1) 0) {i : ℕ} (hi : i < k) {u : ℝ}
    (hu : u ∈ Icc (i:ℝ) (i+1)) : rawChain k f u = f i (u-i) := by
  rcases hu.2.lt_or_eq with h | h
  · have hf : ⌊u⌋₊ = i := (Nat.floor_eq_iff ((Nat.cast_nonneg i).trans hu.1)).mpr ⟨hu.1, h⟩
    have hm : min i (k-1) = i := by omega
    simp only [rawChain, hf, hm]
  · have hf : ⌊u⌋₊ = i+1 := by
      rw [h]; exact_mod_cast Nat.floor_natCast (R := ℝ) (i+1)
    by_cases hk : i+1 < k
    · have hm : min (i+1) (k-1) = i+1 := by omega
      simp only [rawChain, hf, hm]
      rw [h]
      push_cast
      rw [sub_self, add_sub_cancel_left]
      exact (hs i hk).symm
    · have hm : min (i+1) (k-1) = i := by omega
      simp only [rawChain, hf, hm]

theorem exists_piece {k : ℕ} (hk : 0 < k) {u : ℝ} (hu : u ∈ Icc (0:ℝ) k) :
    ∃ i < k, u ∈ Icc (i:ℝ) (i+1) := by
  rcases hu.2.lt_or_eq with h | h
  · exact ⟨⌊u⌋₊, (Nat.floor_lt hu.1).mpr h, Nat.floor_le hu.1, (Nat.lt_floor_add_one u).le⟩
  · refine ⟨k-1, by omega, ?_⟩
    rw [Nat.cast_pred hk, h]
    constructor <;> linarith

theorem rawChain_continuousOn [TopologicalSpace X] {k : ℕ} (hk : 0 < k) {f : ℕ → ℝ → X}
    (hf : ∀ i < k, Continuous (f i)) (hs : ∀ i, i+1 < k → f i 1 = f (i+1) 0) :
    ContinuousOn (rawChain k f) (Icc (0:ℝ) k) := by
  have h : ContinuousOn (rawChain k f) (⋃ i : Fin k, Icc ((i:ℕ):ℝ) ((i:ℕ)+1)) := by
    refine (locallyFinite_of_finite _).continuousOn_iUnion (fun _ => isClosed_Icc) fun i => ?_
    exact (((hf i i.2).comp (continuous_id.sub continuous_const)).continuousOn).congr
      fun u hu => rawChain_on hs i.2 hu
  refine h.mono fun u hu => ?_
  obtain ⟨i, hi, hu⟩ := exists_piece hk hu
  exact mem_iUnion.mpr ⟨⟨i, hi⟩, hu⟩

theorem clamp_mem (k : ℕ) (t : ℝ) : max 0 (min (k:ℝ) t) ∈ Icc (0:ℝ) k :=
  ⟨le_max_left _ _, max_le (Nat.cast_nonneg k) (min_le_left _ _)⟩

theorem clampedChain_continuous [TopologicalSpace X] {k : ℕ} (hk : 0 < k) {f : ℕ → ℝ → X}
    (hf : ∀ i < k, Continuous (f i)) (hs : ∀ i, i+1 < k → f i 1 = f (i+1) 0) :
    Continuous (clampedChain k f) :=
  (rawChain_continuousOn hk hf hs).comp_continuous (by fun_prop) (clamp_mem k)

theorem clampedChain_range {k : ℕ} (hk : 0 < k) {f : ℕ → ℝ → X}
    (hs : ∀ i, i+1 < k → f i 1 = f (i+1) 0) {S : Set X}
    (hS : ∀ i < k, ∀ t ∈ Icc (0:ℝ) 1, f i t ∈ S) : range (clampedChain k f) ⊆ S := by
  rintro _ ⟨t, rfl⟩
  obtain ⟨i, hi, hu⟩ := exists_piece hk (clamp_mem k t)
  change rawChain k f _ ∈ S
  rw [rawChain_on hs hi hu]
  exact hS i hi _ ⟨by linarith [hu.1], by linarith [hu.2]⟩

end Chain

/-- A line between two points of the triangle stays in it, so `triangleFrom` never uses its default. -/
theorem lineTriangle_continuous {a b : RationalTriangle}
    (ha : 0 ≤ a.1 ∧ 0 ≤ a.2 ∧ a.1+a.2 ≤ 1) (hb : 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.1+b.2 ≤ 1) :
    Continuous (lineTriangle a b) := by
  have a1 : (0:ℝ) ≤ a.1 := by exact_mod_cast ha.1
  have a2 : (0:ℝ) ≤ a.2 := by exact_mod_cast ha.2.1
  have a3 : (a.1:ℝ)+a.2 ≤ 1 := by exact_mod_cast ha.2.2
  have b1 : (0:ℝ) ≤ b.1 := by exact_mod_cast hb.1
  have b2 : (0:ℝ) ≤ b.2 := by exact_mod_cast hb.2.1
  have b3 : (b.1:ℝ)+b.2 ≤ 1 := by exact_mod_cast hb.2.2
  have hm : ∀ t : ℝ, ((1-max 0 (min 1 t))*(a.1:ℝ)+max 0 (min 1 t)*(b.1:ℝ),
      (1-max 0 (min 1 t))*(a.2:ℝ)+max 0 (min 1 t)*(b.2:ℝ)) ∈ ST1.triangleSet := by
    intro t
    have h0 : 0 ≤ max 0 (min 1 t) := le_max_left _ _
    have h1 : 0 ≤ 1 - max 0 (min 1 t) := sub_nonneg.mpr (max_le zero_le_one (min_le_left _ _))
    generalize max 0 (min 1 t) = u at h0 h1
    refine ⟨by positivity, by positivity, ?_⟩
    change (1-u)*(a.1:ℝ)+u*(b.1:ℝ) + ((1-u)*(a.2:ℝ)+u*(b.2:ℝ)) ≤ 1
    nlinarith [mul_le_mul_of_nonneg_left a3 h1, mul_le_mul_of_nonneg_left b3 h0]
  have he : lineTriangle a b = fun t => ⟨_, hm t⟩ := by
    funext t
    simp only [lineTriangle, triangleFrom]
    exact dite_eq_left (hm t)
  rw [he]
  exact Continuous.subtype_mk (by fun_prop) _

theorem flagInclusion_continuous {n : ℕ+} (σ : ST1.Rotation n) (t : ST1.Flag n) :
    Continuous (ST1.flagInclusion σ t) :=
  continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)

/-- `ST4.uniformization` is a bundled continuous map, so no uniformization theorem is needed. -/
theorem flagLinePoint_continuous {n : ℕ} (s : ST1.Sample (ST4.size n)) {a : FlagLine}
    (ha : 0 ≤ a.2.1.1 ∧ 0 ≤ a.2.1.2 ∧ a.2.1.1+a.2.1.2 ≤ 1)
    (hb : 0 ≤ a.2.2.1 ∧ 0 ≤ a.2.2.2 ∧ a.2.2.1+a.2.2.2 ≤ 1) :
    Continuous (flagLinePoint s a) :=
  (ContinuousMap.continuous _).comp
    ((flagInclusion_continuous _ _).comp (lineTriangle_continuous ha hb))

theorem polygonalPoint_eq {n : ℕ} (s : ST1.Sample (ST4.size n)) (b : ST1.Sphere)
    {w : PolygonalCode} (hw : w ≠ []) (t : ℝ) : polygonalPoint s b w t =
      rawChain w.length (fun i => flagLinePoint s (w[i]?.getD (0,(0,0),(0,0))))
        (max 0 (min 1 t) * w.length) := by
  simp only [polygonalPoint, ite_eq_right hw, rawChain]

/-- One valid code draws a continuous curve on the whole line. -/
theorem polygonalPoint_continuous {n : ℕ} (s : ST1.Sample (ST4.size n)) (b : ST1.Sphere)
    {w : PolygonalCode} (h : w.Valid s) : Continuous (polygonalPoint s b w) := by
  by_cases hw : w = []
  · subst hw
    simp only [funext (polygonalPoint_empty s b)]
    exact continuous_const
  · rw [funext (polygonalPoint_eq s b hw)]
    refine (rawChain_continuousOn (List.length_pos_iff.mpr hw) (fun i hi => ?_) h.2).comp_continuous
      (by fun_prop) fun t => ?_
    · rw [List.getElem?_eq_getElem hi, Option.getD_some]
      obtain ⟨-, h1, h2⟩ := h.1 _ (List.getElem_mem hi)
      exact flagLinePoint_continuous s h1 h2
    · have h0 : 0 ≤ max 0 (min 1 t) := le_max_left _ _
      have h1 : max 0 (min 1 t) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have h2 : (0:ℝ) ≤ w.length := Nat.cast_nonneg _
      exact ⟨mul_nonneg h0 h2, mul_le_of_le_one_left h2 h1⟩

theorem Gap7_of : CriticalFK.P506.Gap7 := by
  intro n s k base codes S hk h
  have hs : ∀ i, i+1 < k → polygonalPoint s (base i) (codes i) 1 =
      polygonalPoint s (base (i+1)) (codes (i+1)) 0 := fun i hi =>
    (h i (by omega)).2.2.1.trans (h (i+1) hi).2.1.symm
  exact ⟨clampedChain_continuous hk (fun i hi => polygonalPoint_continuous s _ (h i hi).1) hs,
    clampedChain_range hk hs fun i hi t ht => (h i hi).2.2.2 ⟨⟨t, ht⟩, rfl⟩⟩

#print axioms Gap7_of
end CriticalFK.P1287
