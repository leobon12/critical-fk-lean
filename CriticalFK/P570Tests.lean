import CriticalFK.P546Reads
import CriticalFK.P571Codes
import CriticalFK.P502Reader
import CriticalFK.P368Codes

/-! P570: tests with ports and tubes coded by rational balls, and open port instructions in a chart. -/
noncomputable section
open Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P570
open I01

/-- Buffer at level k. -/
def slack (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

theorem slack_pos (k : ℕ) : 0 < slack k := by unfold slack; positivity

theorem slack_eventually {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k : ℕ in atTop, slack k < ε :=
  tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)

/-- A code around a compact set, with room for one more error, inside an open set. -/
theorem code_margin {K U : Set ST1.Sphere} (hK : IsCompact K) (hU : IsOpen U) (h : K ⊆ U) :
    ∃ c : RegionCode, K ⊆ region c 0 ∧
      ∀ᶠ k : ℕ in atTop, ∀ z ∈ region c (slack k), ∀ y, dist y z < slack k → y ∈ U := by
  obtain ⟨δ, hδ, hs⟩ := hK.exists_thickening_subset_open hU h
  obtain ⟨c, k₀, h1, h2⟩ := P571.exists_code hK Metric.isOpen_thickening
    (Metric.self_subset_thickening (half_pos hδ) K)
  refine ⟨c, h1, ?_⟩
  filter_upwards [eventually_ge_atTop k₀, slack_eventually (half_pos hδ)] with k hk hk' z hz y hy
  obtain ⟨a, ha, hza⟩ := Metric.mem_thickening_iff.1 (h2 k hk hz)
  refine hs (Metric.mem_thickening_iff.2 ⟨a, ha, ?_⟩)
  have h3 := dist_triangle y z a
  change dist y z < slack k at hy
  linarith

/-- A path visits m+1 ports in order, stays in C, and in the i-th tube between two visits. -/
def Visits (m : ℕ) (A B : ℕ → Set ST1.Sphere) (C : Set ST1.Sphere) (f : ℝ → ST1.Sphere) : Prop :=
  ∃ v : ℕ → ℝ, (∀ i < m, v i < v (i + 1)) ∧ (∀ i ≤ m, v i ∈ Icc (0 : ℝ) 1 ∧ f (v i) ∈ A i) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, f s ∈ C) ∧ ∀ i < m, ∀ s ∈ Icc (v i) (v (i + 1)), f s ∈ B i

def visitCode (m : ℕ) (A B : ℕ → RegionCode) (C : RegionCode) : TestCode :=
  ((List.range (m + 1)).map A, C, (List.range m).map fun i => (i, i + 1, B i))

/-- The number of the test. -/
def visitTest (m : ℕ) (A B : ℕ → RegionCode) (C : RegionCode) : ℕ :=
  Encodable.encode (α := TestCode) (visitCode m A B C)

theorem step_lt {m : ℕ} {v : ℕ → ℝ} (h : ∀ i < m, v i < v (i + 1)) {i j : ℕ} (hij : i < j) (hj : j ≤ m) :
    v i < v j := by
  induction j, hij using Nat.le_induction with
  | base => exact h i hj
  | succ j hj' ih => exact (ih (by omega)).trans (h j hj)

theorem accepts_iff (m : ℕ) (A B : ℕ → RegionCode) (C : RegionCode) (k : ℕ) (f : ℝ → ST1.Sphere) :
    (tests (visitTest m A B C) k).Accepts f ↔
      Visits m (fun i => region (A i) (slack k)) (fun i => region (B i) (slack k)) (region C (slack k)) f := by
  have h0 : testCode (visitTest m A B C) = visitCode m A B C := by simp [testCode, visitTest]
  have hl : (visitCode m A B C).1.length = m + 1 := by simp [visitCode]
  have hp (i : Fin (visitCode m A B C).1.length) :
      (bufferedTest (visitCode m A B C) k).port i = region (A i) (slack k) := by
    simp only [bufferedTest, visitCode, slack, Fin.getElem_fin, List.getElem_map, List.getElem_range]
  rw [tests, h0]
  constructor
  · rintro ⟨v, hv, h1, h2, h3⟩
    have hm (i : ℕ) : min i m < (visitCode m A B C).1.length := by rw [hl]; omega
    refine ⟨fun i => v ⟨min i m, hm i⟩, fun i hi => hv ?_, fun i hi => ⟨(h1 _).1, ?_⟩,
      fun s hs => h2 ⟨s, hs, rfl⟩, fun i hi s hs => ?_⟩
    · change min i m < min (i + 1) m
      omega
    · have := (Set.ext_iff.1 (hp ⟨min i m, hm i⟩) _).1 (h1 ⟨min i m, hm i⟩).2
      simpa only [min_eq_left hi] using this
    · have a1 : i < (visitCode m A B C).1.length := by rw [hl]; omega
      have a2 : i + 1 < (visitCode m A B C).1.length := by rw [hl]; omega
      refine (h3 (⟨i, a1⟩, ⟨i + 1, a2⟩, region (B i) (slack k)) ?_).2 ⟨s, ?_, rfl⟩
      · refine List.mem_filterMap.2 ⟨(i, i + 1, B i), List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩, ?_⟩
        rw [dite_eq_left ⟨a1, a2⟩]
        rfl
      · have e1 : min i m = i := by omega
        have e2 : min (i + 1) m = i + 1 := by omega
        simpa only [e1, e2] using hs
  · rintro ⟨v, hv, h1, h2, h3⟩
    have hi (i : Fin (visitCode m A B C).1.length) : i.val ≤ m := Nat.lt_succ_iff.1 (i.2.trans_eq hl)
    refine ⟨fun i => v i.val, fun i j hij => step_lt hv hij (hi j), fun i => ?_, ?_, fun q hq => ?_⟩
    · exact ⟨(h1 i.val (hi i)).1, (Set.ext_iff.1 (hp i) _).2 (h1 i.val (hi i)).2⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact h2 s hs
    · obtain ⟨a, ha, hq⟩ := List.mem_filterMap.1 hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
      split_ifs at hq with hh
      obtain rfl := Option.some.inj hq
      refine ⟨Nat.le_succ i, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      exact h3 i (List.mem_range.1 hi) s hs

/-- Finitely many times from 0 to 1 cut the unit interval into blocks. -/
theorem in_block {m : ℕ} (hm : 0 < m) {t : Fin (m + 1) → unitInterval} (h0 : t 0 = 0)
    (h1 : t (Fin.last m) = 1) (s : unitInterval) : ∃ i : Fin m, s ∈ Icc (t i.castSucc) (t i.succ) := by
  by_contra hc
  simp only [mem_Icc, not_exists, not_and, not_le] at hc
  have h : ∀ i : Fin (m + 1), t i ≤ s := by
    intro i
    induction i using Fin.induction with
    | zero => rw [h0]; exact s.2.1
    | succ i ih => exact (hc i ih).le
  have h2 := hc ⟨m - 1, by omega⟩ (h _)
  have h3 : (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m := by ext; simp; omega
  rw [h3, h1] at h2
  exact absurd h2 (not_lt.2 s.2.2)

theorem strict_core {X : Type*} [MetricSpace X] {m : ℕ} {P : Fin (m + 1) → Set X} {Q : Fin m → Set X}
    {γ : C(unitInterval, X)} {r : ℝ} (hr : 0 < r) {t : Fin (m + 1) → unitInterval} (hm : Monotone t)
    (hport : ∀ i, Metric.closedBall (γ (t i)) r ⊆ P i)
    (htube : ∀ i : Fin m, ∀ s ∈ Icc (t i.castSucc) (t i.succ), Metric.closedBall (γ s) r ⊆ Q i) :
    ∃ v : ℕ → ℝ, (∀ i < m, v i < v (i + 1)) ∧
      (∀ i (hi : i < m + 1), v i ∈ Icc (0 : ℝ) 1 ∧ IccExtend zero_le_one γ (v i) ∈ P ⟨i, hi⟩) ∧
      ∀ i (hi : i < m), ∀ s ∈ Icc (v i) (v (i + 1)), IccExtend zero_le_one γ s ∈ Q ⟨i, hi⟩ := by
  obtain ⟨η, hη, hγ⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous γ.continuous) r hr
  set δ := min (η / 2) (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (half_pos hη) one_half_pos
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have hδ2 : δ < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  let e : ℕ → ℝ := fun i => ((i : ℝ) + 1) / (m + 2)
  let T : ℕ → ℝ := fun i => t ⟨min i m, by omega⟩
  have he0 (i : ℕ) : 0 ≤ e i := by positivity
  have he1 (i : ℕ) (hi : i ≤ m) : e i ≤ 1 := by
    refine (div_le_one (by positivity)).2 ?_
    have : (i : ℝ) ≤ m := by exact_mod_cast hi
    linarith
  have hT (i : ℕ) : T i ∈ Icc (0 : ℝ) 1 := (t _).2
  have hTm (i : ℕ) : T i ≤ T (i + 1) :=
    hm (a := ⟨min i m, by omega⟩) (b := ⟨min (i + 1) m, by omega⟩) (Fin.mk_le_mk.2 (by omega))
  let v : ℕ → ℝ := fun i => (1 - δ) * T i + δ * e i
  have hvd (i : ℕ) (hi : i ≤ m) : |v i - T i| ≤ δ := by
    have : v i - T i = δ * (e i - T i) := by simp only [v]; ring
    rw [this, abs_mul, abs_of_pos hδ0]
    refine mul_le_of_le_one_right hδ0.le (abs_le.2 ⟨?_, ?_⟩) <;>
      linarith [he0 i, he1 i hi, (hT i).1, (hT i).2]
  have hv01 (i : ℕ) (hi : i ≤ m) : v i ∈ Icc (0 : ℝ) 1 := by
    have a1 := hT i
    have a2 := he0 i
    have a3 := he1 i hi
    constructor
    · exact add_nonneg (mul_nonneg (by linarith) a1.1) (mul_nonneg hδ0.le a2)
    · simp only [v]
      nlinarith [a1.2]
  have hclose {s s' : ℝ} (hs' : s' ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) (hd : |s - s'| ≤ δ) :
      IccExtend zero_le_one γ s ∈ Metric.closedBall (γ ⟨s', hs'⟩) r := by
    rw [IccExtend_of_mem _ _ hs]
    exact (hγ (a := ⟨s, hs⟩) (b := ⟨s', hs'⟩) (lt_of_le_of_lt hd hδ2)).le
  refine ⟨v, fun i hi => ?_, fun i hi => ⟨hv01 i (by omega), ?_⟩, fun i hi s hs => ?_⟩
  · have h1 : e i < e (i + 1) := by
      refine div_lt_div_of_pos_right ?_ (by positivity)
      push_cast
      linarith
    have h2 := mul_le_mul_of_nonneg_left (hTm i) (show (0 : ℝ) ≤ 1 - δ by linarith)
    have h3 := mul_lt_mul_of_pos_left h1 hδ0
    simp only [v]
    linarith
  · have h1 := hclose (hT i) (hv01 i (by omega)) (hvd i (by omega))
    have h2 := hport ⟨i, hi⟩
    have h3 : (⟨T i, hT i⟩ : unitInterval) = t ⟨i, hi⟩ :=
      Subtype.ext (congrArg (fun a => ((t a : unitInterval) : ℝ)) (Fin.ext (show min i m = i by omega)))
    rw [h3] at h1
    exact h2 h1
  · have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨(hv01 i (by omega)).1.trans hs.1, hs.2.trans (hv01 (i + 1) (by omega)).2⟩
    have b1 := abs_le.1 (hvd i (by omega))
    have b2 := abs_le.1 (hvd (i + 1) (by omega))
    have hm1 := hTm i
    set s' := max (T i) (min (T (i + 1)) s) with hs'
    have c1 : T i ≤ s' := le_max_left _ _
    have c2 : s' ≤ T (i + 1) := max_le hm1 (min_le_left _ _)
    have c3 : |s - s'| ≤ δ := by
      rw [abs_le]
      rcases le_total (T (i + 1)) s with h1 | h1
      · have : s' = T (i + 1) := by rw [hs', min_eq_left h1, max_eq_right hm1]
        rw [this]
        constructor <;> linarith [hs.2]
      · rw [hs', min_eq_right h1]
        rcases le_total (T i) s with h2 | h2
        · rw [max_eq_right h2]
          constructor <;> linarith
        · rw [max_eq_left h2]
          constructor <;> linarith [hs.1]
    have hs'01 : s' ∈ Icc (0 : ℝ) 1 := ⟨(hT i).1.trans c1, c2.trans (hT (i + 1)).2⟩
    refine htube ⟨i, hi⟩ ⟨s', hs'01⟩ ⟨?_, ?_⟩ (hclose hs'01 hs01 c3)
    · refine le_trans (le_of_eq ?_) (show (⟨T i, hT i⟩ : unitInterval) ≤ ⟨s', hs'01⟩ from c1)
      exact Subtype.ext (congrArg (fun a => ((t a : unitInterval) : ℝ))
        (Fin.ext (show i = min i m by omega)))
    · refine le_trans (show (⟨s', hs'01⟩ : unitInterval) ≤ ⟨T (i + 1), hT (i + 1)⟩ from c2) (le_of_eq ?_)
      exact Subtype.ext (congrArg (fun a => ((t a : unitInterval) : ℝ))
        (Fin.ext (show min (i + 1) m = i + 1 by omega)))

/-- The visits of an open instruction can be made at strictly increasing times. -/
theorem strict_visits {X : Type*} [MetricSpace X] {p : S17.PortInstruction X} (hp : p.IsOpen)
    {γ : C(unitInterval, X)} (h : S17.Follows p γ) : ∃ v : ℕ → ℝ, (∀ i < p.segments, v i < v (i + 1)) ∧
      (∀ i (hi : i < p.segments + 1), v i ∈ Icc (0 : ℝ) 1 ∧ IccExtend zero_le_one γ (v i) ∈ p.port ⟨i, hi⟩) ∧
      ∀ i (hi : i < p.segments), ∀ s ∈ Icc (v i) (v (i + 1)), IccExtend zero_le_one γ s ∈ p.tube ⟨i, hi⟩ := by
  obtain ⟨-, r, hr, t, hm, -, -, hport, htube⟩ := P368.strictly_of_follows hp h
  exact strict_core hr hm hport htube

/-- These tests ask for no winding passage. -/
theorem reads_iff (m : ℕ) (A B : ℕ → RegionCode) (C : RegionCode) (k : ℕ) (f : ℝ → ST1.Sphere) :
    (tests (visitTest m A B C) k).Reads f ↔ (tests (visitTest m A B C) k).Accepts f := by
  have h0 : testCode (visitTest m A B C) = visitCode m A B C := by simp [testCode, visitTest]
  refine P546.reads_code (fun t ht => ?_) k f
  rw [h0] at ht ⊢
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht
  have := List.mem_range.1 hi
  simp only [visitCode, List.length_map, List.length_range]
  omega

end CriticalFK.P570

#print axioms CriticalFK.P570.accepts_iff
#print axioms CriticalFK.P570.strict_visits
