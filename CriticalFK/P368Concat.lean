import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Logic.Relation
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith

/-! P368. Concatenation of finitely many curves with exact integer times. No hypotheses. -/
noncomputable section
open Set Filter Topology
namespace CriticalFK.P368

variable {X δ : Type*} [TopologicalSpace X] (a b : δ → X) (R : δ → Set X)

/-- `F` runs through the pieces `d 0, ..., d (L-1)`, one in each unit of time, then rests. -/
def Draws (F : C(ℝ, X)) (L : ℕ) (d : ℕ → δ) : Prop :=
  ∀ k < L, F k = a (d k) ∧ F (k + 1) = b (d k) ∧ F '' Icc (k : ℝ) (k + 1) = R (d k)

/-- One step along a piece whose range lies in `N`. -/
def Along (N : Set X) (u v : X) : Prop := ∃ e : δ, R e ⊆ N ∧ u = a e ∧ v = b e

variable {a b R}

theorem extend_one (hc : ∀ e, ∃ c : C(unitInterval, X), c 0 = a e ∧ c 1 = b e ∧ range c = R e)
    {F : C(ℝ, X)} {L : ℕ} {d : ℕ → δ} (h : Draws a b R F L d) (e : δ) (he : F L = a e) :
    ∃ (F' : C(ℝ, X)) (d' : ℕ → δ), Draws a b R F' (L + 1) d' ∧ (∀ s ≤ (L : ℝ), F' s = F s) ∧
      F' ((L + 1 : ℕ) : ℝ) = b e ∧ F' '' Icc (L : ℝ) ((L + 1 : ℕ) : ℝ) = R e := by
  obtain ⟨c, h0, h1, hr⟩ := hc e
  let f : ℝ → X := fun s => if s ≤ (L : ℝ) then F s else c (projIcc 0 1 zero_le_one (s - L))
  have hf : Continuous f := by
    refine Continuous.if_le F.continuous (c.continuous.comp (continuous_projIcc.comp
      (continuous_id.sub continuous_const))) continuous_id continuous_const ?_
    intro s hs
    rw [hs, sub_self, projIcc_left, he]
    exact h0.symm
  have hle : ∀ s ≤ (L : ℝ), f s = F s := fun s hs => ite_eq_left hs
  have hge : ∀ s, (L : ℝ) ≤ s → f s = c (projIcc 0 1 zero_le_one (s - L)) := by
    intro s hs
    rcases hs.eq_or_lt with rfl | hs
    · rw [hle _ le_rfl, sub_self, projIcc_left, he]
      exact h0.symm
    · exact ite_eq_right (not_le.2 hs)
  have hend : f ((L : ℝ) + 1) = b e := by
    rw [hge _ (by linarith), add_sub_cancel_left, projIcc_right]
    exact h1
  have himg : f '' Icc (L : ℝ) (L + 1) = R e := by
    rw [← hr]
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨_, (hge s hs.1).symm⟩
    · rintro ⟨s, rfl⟩
      refine ⟨L + s, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩, ?_⟩
      rw [hge _ (by linarith [s.2.1]), add_sub_cancel_left, projIcc_val]
  refine ⟨⟨f, hf⟩, fun k => if k < L then d k else e, ?_, hle, ?_, ?_⟩
  · intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · obtain ⟨p1, p2, p3⟩ := h k hk
      have hk' : (k : ℝ) + 1 ≤ L := by exact_mod_cast hk
      simp only [ite_eq_left hk, ContinuousMap.coe_mk]
      refine ⟨by rw [hle _ (by linarith), p1], by rw [hle _ hk', p2], ?_⟩
      rw [← p3]
      exact image_congr fun s hs => hle s (hs.2.trans hk')
    · simp only [lt_irrefl, ite_false, ContinuousMap.coe_mk]
      exact ⟨by rw [hle _ le_rfl, he], hend, himg⟩
  · simpa using hend
  · simpa using himg

theorem extend_many (hc : ∀ e, ∃ c : C(unitInterval, X), c 0 = a e ∧ c 1 = b e ∧ range c = R e)
    {N : Set X} {F : C(ℝ, X)} {L : ℕ} {d : ℕ → δ} (h : Draws a b R F L d) {v : X}
    (hv : Relation.TransGen (Along a b R N) (F L) v) :
    ∃ (F' : C(ℝ, X)) (L' : ℕ) (d' : ℕ → δ), L < L' ∧ Draws a b R F' L' d' ∧
      (∀ s ≤ (L : ℝ), F' s = F s) ∧ F' L' = v ∧ ∀ s ∈ Icc (L : ℝ) L', F' s ∈ N := by
  induction hv with
  | single hv =>
    obtain ⟨e, heN, he, rfl⟩ := hv
    obtain ⟨F', d', h1, h2, h3, h4⟩ := extend_one hc h e he
    exact ⟨F', L + 1, d', Nat.lt_succ_self L, h1, h2, h3,
      fun s hs => heN (h4 ▸ mem_image_of_mem _ hs)⟩
  | tail _ hv ih =>
    obtain ⟨F₁, L₁, d₁, hL, g1, g2, g3, g4⟩ := ih
    obtain ⟨e, heN, he, rfl⟩ := hv
    obtain ⟨F', d', h1, h2, h3, h4⟩ := extend_one hc g1 e (g3.trans he)
    have hLr : (L : ℝ) ≤ L₁ := by exact_mod_cast hL.le
    refine ⟨F', L₁ + 1, d', hL.trans (Nat.lt_succ_self _), h1,
      fun s hs => (h2 s (hs.trans hLr)).trans (g2 s hs), h3, fun s hs => ?_⟩
    rcases le_total s (L₁ : ℝ) with hs' | hs'
    · rw [h2 s hs']
      exact g4 s ⟨hs.1, hs'⟩
    · exact heN (h4 ▸ mem_image_of_mem _ ⟨hs', hs.2⟩)

/-- Chronological concatenation: the stations `u i` are reached at the integer times `T i`, and
between two stations the curve stays in `N i`. -/
theorem stations [Inhabited δ]
    (hc : ∀ e, ∃ c : C(unitInterval, X), c 0 = a e ∧ c 1 = b e ∧ range c = R e)
    (u : ℕ → X) (N : ℕ → Set X) (n : ℕ)
    (h : ∀ i < n, Relation.TransGen (Along a b R (N i)) (u i) (u (i + 1))) :
    ∃ (F : C(ℝ, X)) (d : ℕ → δ) (T : ℕ → ℕ), T 0 = 0 ∧ Draws a b R F (T n) d ∧
      (∀ i ≤ n, F (T i) = u i) ∧ (∀ i ≤ n, T i ≤ T n) ∧
      ∀ i < n, T i < T (i + 1) ∧ ∀ s ∈ Icc (T i : ℝ) (T (i + 1)), F s ∈ N i := by
  induction n with
  | zero =>
    refine ⟨ContinuousMap.const _ (u 0), fun _ => default, fun _ => 0, rfl, ?_, ?_, ?_, ?_⟩
    · intro k hk
      exact absurd hk (Nat.not_lt_zero k)
    · intro i hi
      rw [Nat.le_zero.1 hi]
      rfl
    · intro i _
      exact le_rfl
    · intro i hi
      exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    obtain ⟨F, d, T, h0, h1, h2, h3, h4⟩ := ih fun i hi => h i (hi.trans (Nat.lt_succ_self n))
    have hn := h n (Nat.lt_succ_self n)
    rw [← h2 n le_rfl] at hn
    obtain ⟨F', L', d', g1, g2, g3, g4, g5⟩ := extend_many hc h1 hn
    let T' : ℕ → ℕ := fun i => if i ≤ n then T i else L'
    have hT : ∀ i ≤ n, T' i = T i := fun i hi => ite_eq_left hi
    have hT' : T' (n + 1) = L' := ite_eq_right (by omega)
    refine ⟨F', d', T', (hT 0 (Nat.zero_le _)).trans h0, by rwa [hT'], ?_, ?_, ?_⟩
    · intro i hi
      rcases Nat.le_succ_iff.1 hi with hi | rfl
      · rw [hT i hi, g3 _ (by exact_mod_cast h3 i hi), h2 i hi]
      · rw [hT', g4]
    · intro i hi
      rw [hT']
      rcases Nat.le_succ_iff.1 hi with hi | rfl
      · rw [hT i hi]
        exact (h3 i hi).trans g1.le
      · rw [hT']
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [hT i hi.le, hT (i + 1) hi]
        refine ⟨(h4 i hi).1, fun s hs => ?_⟩
        rw [g3 s (hs.2.trans (by exact_mod_cast h3 (i + 1) hi))]
        exact (h4 i hi).2 s hs
      · rw [hT i le_rfl, hT']
        exact ⟨g1, g5⟩

end CriticalFK.P368
