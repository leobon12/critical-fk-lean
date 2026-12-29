import CriticalFK.P220Push
import CriticalFK.P220Corr

/-! The same-wall separator (repair G1 of L6.10, p. 100). A closed path made of finitely
many wall arcs keeps its winding number along every route which has no contact with a
shield arc on the very same wall. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P220
open S11 S10 P209

/-- What the separator uses of the two wall systems of one sample. -/
structure Planar (S : WallSystem) : Prop where
  valid : ∀ i W, S i = some W → W.Valid
  uniq : ∀ i j z, i % 2 = j % 2 → z ∈ wallTrace S i → z ∈ wallTrace S j → i = j
  cross : ∀ i j W V, S i = some W → S j = some V → i % 2 ≠ j % 2 → NoCrossing W V

theorem planar_comparison {J : AuxiliaryField} (hJ : ∀ p, ValidSystem p (walls p J))
    (h1 : CompatibleSystem J (walls true J) (walls false J))
    (h2 : CompatibleSystem J (walls false J) (walls true J)) : Planar (comparisonWalls J) := by
  refine ⟨fun i W h => ?_, fun i j z => comparison_unique hJ, fun i j W V hi hj hij => ?_⟩
  · rw [comparison_slot] at h
    exact ((hJ _).1 W ⟨_, h⟩).1
  · rw [comparison_slot] at hi hj
    rcases Nat.mod_two_eq_zero_or_one i with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one j with h' | h'
    · exact absurd (h.trans h'.symm) hij
    · simp only [h, h', decide_true, one_ne_zero, decide_false] at hi hj
      exact (h1 W V ⟨_, hi⟩ ⟨_, hj⟩).1
    · simp only [h, h', decide_true, one_ne_zero, decide_false] at hi hj
      exact (h2 W V ⟨_, hi⟩ ⟨_, hj⟩).1
    · exact absurd (h.trans h'.symm) hij

/-- A closed plane path which runs on the wall `v i` during its `i`-th of `N` equal times. -/
structure ArcLoop (S : WallSystem) where
  path : ℝ → ℂ
  cont : Continuous path
  closed : path 0 = path 1
  N : ℕ
  pos : 0 < N
  v : ℕ → ℕ
  on : ∀ i < N, ∀ t ∈ Icc ((i : ℝ) / N) ((i + 1 : ℝ) / N), pt (path t) ∈ wallTrace S (v i)

variable {S : WallSystem} (γ : ArcLoop S)

theorem ArcLoop.junction (i : ℕ) (hi : i ≤ γ.N) : (i : ℝ) / γ.N ∈ Icc (0 : ℝ) 1 := by
  have hN : (0 : ℝ) < γ.N := by exact_mod_cast γ.pos
  have : (i : ℝ) ≤ γ.N := by exact_mod_cast hi
  exact ⟨by positivity, (div_le_one hN).2 this⟩

theorem ArcLoop.piece {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ i < γ.N, t ∈ Icc ((i : ℝ) / γ.N) ((i + 1 : ℝ) / γ.N) := by
  have hN : (0 : ℝ) < γ.N := by exact_mod_cast γ.pos
  rcases ht.2.eq_or_lt with h | h
  · refine ⟨γ.N - 1, Nat.sub_lt γ.pos one_pos, ?_⟩
    rw [Nat.cast_pred γ.pos, h]
    constructor
    · rw [div_le_one hN]; simp
    · rw [le_div_iff₀ hN]; simp
  · refine ⟨⌊t * γ.N⌋₊, ?_, ?_, ?_⟩
    · rw [Nat.floor_lt (mul_nonneg ht.1 hN.le)]
      nlinarith
    · rw [div_le_iff₀ hN]; exact Nat.floor_le (mul_nonneg ht.1 hN.le)
    · rw [le_div_iff₀ hN]; exact (Nat.lt_floor_add_one _).le

/-- The switch: zero exactly at the junctions which are off `C`. -/
def switchOff (C : Set Sph) (t : ℝ) : ℝ :=
  ∏ i ∈ Finset.range (γ.N + 1),
    if pt (γ.path ((i : ℝ) / γ.N)) ∈ C then 1 else |Real.sin (Real.pi * (t - (i : ℝ) / γ.N))|

theorem switchOff_continuous (C : Set Sph) : Continuous (switchOff γ C) := by
  unfold switchOff
  refine continuous_finsetProd _ fun i _ => ?_
  split_ifs
  · exact continuous_const
  · fun_prop

theorem switchOff_nonneg (C : Set Sph) (t : ℝ) : 0 ≤ switchOff γ C t :=
  Finset.prod_nonneg fun i _ => by split_ifs <;> positivity

theorem switchOff_ends (C : Set Sph) : switchOff γ C 0 = switchOff γ C 1 := by
  unfold switchOff
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs
  · rfl
  · rw [show Real.pi * (1 - (i : ℝ) / γ.N) = Real.pi * (0 - (i : ℝ) / γ.N) + Real.pi by ring,
      Real.sin_add_pi, abs_neg]

theorem switchOff_junction {C : Set Sph} {i : ℕ} (hi : i ≤ γ.N)
    (h : pt (γ.path ((i : ℝ) / γ.N)) ∉ C) : switchOff γ C ((i : ℝ) / γ.N) = 0 := by
  unfold switchOff
  refine Finset.prod_eq_zero (Finset.mem_range.2 (Nat.lt_succ_of_le hi)) ?_
  rw [ite_eq_right h]; simp

theorem switchOff_zero {C : Set Sph} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : switchOff γ C t = 0) : pt (γ.path t) ∉ C := by
  obtain ⟨i, hi, h0⟩ := Finset.prod_eq_zero_iff.1 h
  have hiN : i ≤ γ.N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  split_ifs at h0 with hC
  · exact absurd h0 one_ne_zero
  · have hj := γ.junction i hiN
    rw [abs_eq_zero, Real.sin_eq_zero_iff] at h0
    obtain ⟨k, hk⟩ := h0
    have hk' : (k : ℝ) = t - (i : ℝ) / γ.N := by
      have := Real.pi_pos
      have h2 : Real.pi * (k - (t - (i : ℝ) / γ.N)) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · linarith
      · linarith
    have hk1 : -1 ≤ k := by
      have : (-1 : ℝ) ≤ k := by rw [hk']; linarith [ht.1, hj.2]
      exact_mod_cast this
    have hk2 : k ≤ 1 := by
      have : (k : ℝ) ≤ 1 := by rw [hk']; linarith [ht.2, hj.1]
      exact_mod_cast this
    interval_cases k
    · have h1 : t = 0 := by push_cast at hk'; linarith [ht.1, hj.2]
      have h2 : (i : ℝ) / γ.N = 1 := by push_cast at hk'; linarith [ht.1, hj.2]
      rw [h1, γ.closed, ← h2]; exact hC
    · have h1 : t = (i : ℝ) / γ.N := by push_cast at hk'; linarith
      rw [h1]; exact hC
    · have h1 : t = 1 := by push_cast at hk'; linarith [ht.2, hj.1]
      have h2 : (i : ℝ) / γ.N = 0 := by push_cast at hk'; linarith [ht.2, hj.1]
      rw [h1, ← γ.closed, ← h2]; exact hC

/-- Side of the wall `M` on which the wall `j` runs: `-1` left, `1` right, `0` for `M`. -/
def sideSign (S : WallSystem) (M : ℕ) (W : Wall) (j : ℕ) : ℝ :=
  if j = M then 0 else if wallTrace S j ⊆ closure W.left then -1 else 1

theorem sideSign_right (hS : Planar S) {M : ℕ} {W : Wall} (hM : S M = some W) {j : ℕ}
    (h : 0 < sideSign S M W j) : wallTrace S j ⊆ closure W.right := by
  unfold sideSign at h
  split_ifs at h with h1 h2
  · exact absurd h (lt_irrefl _)
  · norm_num at h
  · cases hj : S j with
    | none => simp [wallTrace, hj]
    | some V =>
      have ht : wallTrace S j = V.loop.trace := by simp [wallTrace, hj]
      have hs := wall_sides (hS.valid M W hM)
      by_cases hp : j % 2 = M % 2
      · have hd : Disjoint (wallTrace S j) W.loop.trace := disjoint_left.2 fun z hz hz' =>
          h1 (hS.uniq j M z hp hz (by simpa [wallTrace, hM] using hz'))
        have hc : IsPreconnected (wallTrace S j) := by
          rw [ht]; exact isPreconnected_range (Quot.out V.loop).continuous
        rcases hs.side_of hc hd with h3 | h3
        · exact absurd (h3.trans subset_closure) h2
        · exact h3.trans subset_closure
      · rcases hS.cross j M V W hj hM hp with h3 | h3
        · exact absurd (ht ▸ h3) h2
        · exact ht ▸ h3

theorem sideSign_left {M : ℕ} {W : Wall} {j : ℕ}
    (h : sideSign S M W j < 0) : wallTrace S j ⊆ closure W.left := by
  unfold sideSign at h
  split_ifs at h with h1 h2
  · exact absurd h (lt_irrefl _)
  · exact h2
  · norm_num at h

/-- One wall arc `C` without same-wall contact keeps the winding number. -/
theorem ArcLoop.transfer (hS : Planar S) {M : ℕ} {C : Set Sph} (hCM : C ⊆ wallTrace S M)
    (hC : IsPreconnected C)
    (hno : ∀ i < γ.N, γ.v i = M → ∀ t ∈ Icc ((i : ℝ) / γ.N) ((i + 1 : ℝ) / γ.N),
      pt (γ.path t) ∉ C)
    {z : ℂ} (hz : pt z ∈ C) {n : ℤ} (hn : n ≠ 0) (hT : Turns γ.path z n)
    {y : Sph} (hy : y ∈ C) (hyg : ∀ t ∈ Icc (0 : ℝ) 1, pt (γ.path t) ≠ y) :
    ∃ w, y = pt w ∧ Turns γ.path w n := by
  obtain ⟨W, hM, htW⟩ := wallTrace_some (hCM hz)
  have hN : (0 : ℝ) < γ.N := by exact_mod_cast γ.pos
  have hsides := wall_sides (hS.valid M W hM)
  let D := switchOff γ C
  -- at a junction on `C` the two adjacent walls agree
  have hagree : ∀ i j, i < γ.N → j < γ.N → ∀ s ∈ Icc ((i : ℝ) / γ.N) ((i + 1 : ℝ) / γ.N),
      ∀ t ∈ Icc ((j : ℝ) / γ.N) ((j + 1 : ℝ) / γ.N), γ.path s = γ.path t →
      pt (γ.path s) ∈ C → γ.v i = γ.v j := by
    intro i j hi hj s hs t ht hst hsC
    have h1 := γ.on i hi s hs
    have h2 := γ.on j hj t ht
    rw [← hst] at h2
    have h3 : γ.v i % 2 ≠ M % 2 := fun h => hno i hi (hS.uniq _ _ _ h h1 (hCM hsC)) s hs hsC
    have h4 : γ.v j % 2 ≠ M % 2 := fun h =>
      hno j hj (hS.uniq _ _ _ h h2 (hCM hsC)) t ht (hst ▸ hsC)
    exact hS.uniq _ _ _ (by omega) h1 h2
  let ix : ℝ → ℕ := fun t => min ⌊t * γ.N⌋₊ (γ.N - 1)
  let σ₀ : ℝ → ℝ := fun t => sideSign S M W (γ.v (ix t)) * D t
  have hpc : ∀ i < γ.N, ∀ t ∈ Icc ((i : ℝ) / γ.N) ((i + 1 : ℝ) / γ.N),
      σ₀ t = sideSign S M W (γ.v i) * D t := by
    intro i hi t ht
    have h1 : (i : ℝ) ≤ t * γ.N := (div_le_iff₀ hN).1 ht.1
    have h2 : t * γ.N ≤ i + 1 := (le_div_iff₀ hN).1 ht.2
    rcases h2.lt_or_eq with h3 | h3
    · have : ix t = i := by
        have hf : ⌊t * γ.N⌋₊ = i := (Nat.floor_eq_iff (by linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)])).2 ⟨h1, h3⟩
        simp only [ix, hf]
        exact min_eq_left (by omega)
      simp only [σ₀, this]
    · have hf : ⌊t * γ.N⌋₊ = i + 1 := by rw [h3]; exact_mod_cast Nat.floor_natCast (i + 1)
      rcases Nat.lt_or_ge (i + 1) γ.N with h4 | h4
      · have hix : ix t = i + 1 := by simp only [ix, hf]; exact min_eq_left (by omega)
        have ht' : t = ((i + 1 : ℕ) : ℝ) / γ.N := by
          rw [eq_div_iff hN.ne']; push_cast; exact h3
        simp only [σ₀, hix]
        by_cases hc : pt (γ.path t) ∈ C
        · rw [hagree (i + 1) i h4 hi t ⟨ht'.symm.le, by
            rw [ht']; push_cast; gcongr; linarith⟩ t ht rfl hc]
        · have : D t = 0 := by
            rw [ht']; exact switchOff_junction γ h4.le (ht' ▸ hc)
          rw [this, mul_zero, mul_zero]
      · have hix : ix t = i := by simp only [ix, hf]; omega
        simp only [σ₀, hix]
  have hσ₀ : ContinuousOn σ₀ (Icc 0 1) := by
    have hind : ∀ k ≤ γ.N, ContinuousOn σ₀ (Icc 0 ((k : ℝ) / γ.N)) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have h1 : Icc (0 : ℝ) (((k + 1 : ℕ) : ℝ) / γ.N) =
            Icc 0 ((k : ℝ) / γ.N) ∪ Icc ((k : ℝ) / γ.N) ((k + 1 : ℝ) / γ.N) := by
          rw [Icc_union_Icc_eq_Icc (by positivity) (by gcongr; linarith)]
          push_cast; rfl
        rw [h1]
        refine (ih (by omega)).union_of_isClosed ?_ isClosed_Icc isClosed_Icc
        exact (((switchOff_continuous γ C).const_mul (sideSign S M W (γ.v k))).continuousOn).congr
          fun t ht => hpc k (by omega) t ht
    have := hind γ.N le_rfl
    rwa [div_self hN.ne'] at this
  let σ : ℝ → ℝ := fun t => σ₀ (projIcc 0 1 zero_le_one t)
  have hσ : Continuous σ := (continuousOn_iff_continuous_domRestrict.1 hσ₀).comp continuous_projIcc
  have hσe : ∀ t ∈ Icc (0 : ℝ) 1, σ t = σ₀ t := fun t ht => by
    simp only [σ, projIcc_of_mem zero_le_one ht]
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h0p : (0 : ℝ) ∈ Icc (((0 : ℕ) : ℝ) / γ.N) (((0 : ℕ) + 1 : ℝ) / γ.N) :=
    ⟨by simp, by positivity⟩
  have h1p : (1 : ℝ) ∈ Icc (((γ.N - 1 : ℕ) : ℝ) / γ.N) (((γ.N - 1 : ℕ) + 1 : ℝ) / γ.N) := by
    rw [Nat.cast_pred γ.pos]
    constructor
    · rw [div_le_one hN]; simp
    · rw [le_div_iff₀ hN]; simp
  have hNl : γ.N - 1 < γ.N := Nat.sub_lt γ.pos one_pos
  have hσ01 : σ 0 = σ 1 := by
    rw [hσe 0 h0m, hσe 1 h1m, hpc 0 γ.pos 0 h0p, hpc _ hNl 1 h1p]
    have hD : D 0 = D 1 := switchOff_ends γ C
    by_cases hc : pt (γ.path 0) ∈ C
    · rw [hagree 0 (γ.N - 1) γ.pos hNl 0 h0p 1 h1p γ.closed hc, hD]
    · have : D 0 = 0 := by
        have := switchOff_junction γ (C := C) (i := 0) (Nat.zero_le _) (by simpa using hc)
        simpa using this
      rw [← hD, this, mul_zero, mul_zero]
  refine push_transfer (hS.valid M W hM).1 hsides γ.cont γ.closed hσ hσ01 (htW ▸ hCM) hC
    ?_ ?_ ?_ hz hn hT hy hyg
  · intro t ht hlt
    obtain ⟨i, hi, hti⟩ := γ.piece ht
    rw [hσe t ht, hpc i hi t hti] at hlt
    exact sideSign_left (neg_of_mul_neg_left hlt (switchOff_nonneg γ C t)) (γ.on i hi t hti)
  · intro t ht hlt
    obtain ⟨i, hi, hti⟩ := γ.piece ht
    rw [hσe t ht, hpc i hi t hti] at hlt
    exact sideSign_right hS hM (pos_of_mul_pos_left hlt (switchOff_nonneg γ C t)) (γ.on i hi t hti)
  · intro t ht h0
    obtain ⟨i, hi, hti⟩ := γ.piece ht
    rw [hσe t ht, hpc i hi t hti] at h0
    rcases mul_eq_zero.1 h0 with h1 | h1
    · refine hno i hi ?_ t hti
      unfold sideSign at h1
      split_ifs at h1 with h2 h3
      · exact h2
      · norm_num at h1
      · norm_num at h1
    · exact switchOff_zero γ ht h1

end CriticalFK.P220
