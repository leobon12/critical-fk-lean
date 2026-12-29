import CriticalFK.P400
import CriticalFK.P419Raw
import CriticalFK.P419Words

/-! The auxiliary bound for the raw path itself: inner part of the proof of
`AuxiliaryFiberBound`, for every horizon which contains the windows of the origin tests. -/
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal Classical
namespace CriticalFK.P587
open S21 P400

/-- A longer word projects to a shorter one. -/
lemma raw_extend {n n' : ℕ} (h : n ≤ n') (F : (Fin n → Fin 2 × ℤ) → ℝ≥0∞) :
    rawIntegral n' (fun z => F fun i => z ⟨i,i.2.trans_le h⟩) = rawIntegral n F := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  induction m with
  | zero => rfl
  | succ m ih =>
    have := raw_init (n+m) fun z : Fin (n+m) → Fin 2 × ℤ =>
      F fun i => z ⟨i,i.2.trans_le (Nat.le_add_right _ _)⟩
    exact this.trans (ih (Nat.le_add_right _ _))

lemma partialSum_extend {n n' : ℕ} (h : n ≤ n') (z : Fin n' → ℤ) {u : ℕ} (hu : u ≤ n) :
    F10.partialSum (fun i : Fin n => z ⟨i,i.2.trans_le h⟩) u = F10.partialSum z u := by
  let f : ℕ → ℤ := fun i => if hi : i < n' then (if i < u then z ⟨i,hi⟩ else 0) else 0
  have e1 : F10.partialSum (fun i : Fin n => z ⟨i,i.2.trans_le h⟩) u = ∑ i ∈ Finset.range n, f i := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by simp [f, i.2.trans_le h]
  have e2 : F10.partialSum z u = ∑ i ∈ Finset.range n', f i := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by simp [f, i.2]
  rw [e1, e2]
  refine Finset.sum_subset (Finset.range_mono h) fun i _ hin => ?_
  have h2 : ¬ i < u := fun hc => hin (Finset.mem_range.2 (hc.trans_le hu))
  simp [f, h2]

/-- The windows of the origin tests lie inside the word. -/
def Inside (q : PathRequests) (s : Scales) (n : ℕ) : Prop :=
  ∀ j ∈ q.origins, s.r (j+1) ≤ n ∧ 2 * s.r j ≤ n

lemma path_extend {n n' : ℕ} (h : n ≤ n') (z : Fin n' → Fin 2 × ℤ) {u : ℤ} (hu : u ≤ n)
    (c : Fin 2) : wordPath (fun i : Fin n => z ⟨i,i.2.trans_le h⟩) u c = wordPath z u c := by
  unfold wordPath
  exact partialSum_extend h (fun i => if (z i).1 = c then (z i).2 else 0) (by omega)

lemma origin_extend {n n' : ℕ} (h : n ≤ n') (s : Scales) (q : PathRequests) (C c : ℝ)
    (hin : Inside q s n) (hf : ∀ j ∈ q.origins, (q.originBit j).forward = true) :
    rawIntegral n (fun z => if q.Tests s C c z then 1 else 0) ≤
      rawIntegral n' (fun z => if ∀ j ∈ q.origins, if q.originSingular j then
        Singularity (wordPath z) 0 (s.r (j+1)) (c * s.P j) true
        else PositiveBit (wordPath z) 0 (q.originBit j) (s.r (j+1)) (2*s.r j) (C*s.P (j+1))
          then 1 else 0) := by
  rw [← raw_extend h]
  refine P419.rawIntegral_mono fun z => ?_
  by_cases ht : q.Tests s C c (fun i : Fin n => z ⟨i,i.2.trans_le h⟩)
  swap
  · rw [ite_eq_right ht]; exact zero_le
  rw [ite_eq_left ht, ite_eq_left]
  intro j hj
  have h1 := ht.2 j hj
  obtain ⟨h2,h3⟩ := hin j hj
  split_ifs at h1 ⊢ with hs
  · obtain ⟨u,a,hu,hf,ha⟩ := h1
    have hu' : u ≤ n := by
      have := (le_abs_self (u:ℝ)).trans (hu.trans h2)
      exact_mod_cast this
    refine ⟨u,a,hu,hf,?_⟩
    rwa [path_extend h z (by simpa using hu'), path_extend h z (Int.natCast_nonneg _)] at ha
  · intro u hu1 hu2
    have hu' : u ≤ n := by exact_mod_cast hu2.trans h3
    have hu0 : (0:ℤ) ≤ n := Int.natCast_nonneg _
    have := h1 u hu1 hu2
    rwa [path_extend h z (by unfold Bit.sign; rw [hf j hj]; simpa using hu'),
      path_extend h z hu0] at this

/-- The probability of the tests of one placed specification under the raw law. -/
theorem raw_path {lambda theta C c Mlog : ℝ} (hl : 0 < lambda) (hl' : lambda < 1/2)
    (ht : lambda < theta) (ht' : theta < 1) (hC : 0 < C) (hc : 0 < c) (hlog : 1 ≤ Mlog) :
    ∃ Cshell : ℝ, 0 ≤ Cshell ∧ ∃ R₀ : ℕ, 2 ≤ R₀ ∧ ∀ d R : ℕ, R₀ ≤ R →
    ∃ b t₀ M A : ℝ, 0 ≤ b ∧ 0 < M ∧ 0 < A ∧ ∀ (s : Scales) (q : PathRequests) (n p₀ Ko Ki : ℕ)
      (L : ℝ), s.R = R → t₀ ≤ s.r (s.J+1) →
      Real.log (s.r 0) ≤ Mlog * Real.log (s.r (s.J+1)) →
      q.Placed s d p₀ Ko Ki C c L M A → Inside q s n →
      rawIntegral n (fun z => if q.Tests s C c z then 1 else 0) ≤
        ENNReal.ofReal (Real.exp (b - (lambda * s.g / 2 - Cshell) * (Ko+Ki : ℕ))) := by
  obtain ⟨Co,Cs,hCo,hCs,R₀,hR₀,HO⟩ :=
    P410.U11_3_OriginShell_of lambda theta C c Mlog hl hl' ht ht' hC hc hlog
  refine ⟨Cs/2, by positivity, R₀, hR₀, fun d R hR => ?_⟩
  have hR2 : 2 ≤ R := hR₀.trans hR
  obtain ⟨B,W,M,A,hB,hW,hM,hA,HB⟩ := packed_records hl hl' d R hR2
  obtain ⟨tOrigin,hto,Horigin⟩ := HO R hR
  obtain ⟨tw,htw,Hwidth⟩ := probe_threshold C W hC
  have hCopos : 0 < Co := by linarith
  have hlco : 0 ≤ Real.log Co := Real.log_nonneg hCo
  refine ⟨B + Real.log Co/2, max tOrigin (max tw (R:ℝ)), M, A, by positivity, by linarith, hA, ?_⟩
  intro s q n p₀ Ko Ki L hsR ht hslog hp hin
  have hsr : 2 ≤ s.R := by omega
  have hro : tOrigin ≤ s.r (s.J + 1) := (le_max_left _ _).trans ht
  have hrw : tw ≤ s.r (s.J + 1) := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have hrR : (R : ℝ) ≤ s.r (s.J + 1) := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  have hrecords := raw_obstructions B W M A hB hW HB s q n p₀ Ko Ki hsR hrR hp
    (fun a i => Hwidth s hsr hrw _ ((hp.2.2.2.2.2.1 a).2.2 i).1)
  set n' := max n ⌈2*s.T⌉₊ with hn'
  have hT : 2 * s.T ≤ n' := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have horigin : rawIntegral n (fun z => if q.Tests s C c z then 1 else 0) ≤
      ENNReal.ofReal (Real.exp (Real.log Co + (-lambda * s.g + Cs) * Ki)) := by
    refine (origin_extend (le_max_left n ⌈2*s.T⌉₊) s q C c hin
      (fun j hj => (hp.2.2.2.2.2.2.2 j hj).2.1)).trans ?_
    have he := Horigin s n' hsR hro (by simpa [Scales.r] using hslog) hT
      q.origins q.originBit q.originSingular (fun j hj => (hp.2.2.2.2.2.2.2 j hj).1)
    rw [hp.2.2.2.2.1] at he
    refine le_trans (P419.rawIntegral_mono fun z => ?_)
      (he.trans (le_of_eq (by rw [Real.exp_add, Real.exp_log hCopos])))
    by_cases h1 : ∀ j ∈ q.origins, if q.originSingular j then
        Singularity (wordPath z) 0 (s.r (j+1)) (c * s.P j) true
        else PositiveBit (wordPath z) 0 (q.originBit j) (s.r (j+1)) (2*s.r j) (C*s.P (j+1))
    · rw [ite_eq_left h1, ite_eq_left]
      intro j hj
      have h := h1 j hj
      split_ifs at h ⊢ with hs
      · exact h
      · exact ⟨(hp.2.2.2.2.2.2.2 j hj).2.1, h⟩
    · rw [ite_eq_right h1]; exact zero_le
  refine (combine_exp hrecords horigin).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  have hk : 0 ≤ Cs * (Ko : ℝ) := mul_nonneg hCs (Nat.cast_nonneg _)
  push_cast
  nlinarith

end CriticalFK.P587
