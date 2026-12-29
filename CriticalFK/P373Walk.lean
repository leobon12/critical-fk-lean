import CriticalFK.P373Geometry
import CriticalFK.P366Walk

/-! P373: the rectangle cut at whole edges of one finite walk. -/
noncomputable section
open Set Metric IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P373
open CriticalFK.S17 CriticalFK.P366

variable {Ω : Type} {O : Window} {W : ℕ → Type} {E : PassageData Ω O W}
  {ω : Ω} {j : ℕ} {w : W j}

/-- Radius of the circle on which the centers of the half-squares are taken. -/
def mid (g : S15.ShellGeometry) (s : S15.Shell) : ℝ := (2 * g.inner + g.outer) / 3 * s.radius

/-- The marked portion from `A` to `B`, with center the vertex `i`, for one mesh bound. -/
def CutAt (E : PassageData Ω O W) (ω : Ω) (j : ℕ) (w : W j) (c : ℂ) (m d : ℝ)
    (i A B : ℕ) (e : Fin 4) (ε : ℝ) : Prop :=
  |dist (E.vertex ω j w i).1 c - m| ≤ ε ∧
    |al e ((E.vertex ω j w A).1 - (E.vertex ω j w i).1)| ≤ ε ∧
    |al e ((E.vertex ω j w B).1 - (E.vertex ω j w i).1) - d| ≤ ε ∧
    ∀ x ∈ range (E.draw ω j (E.part j w A B)),
      -ε ≤ al e (x.1 - (E.vertex ω j w i).1) ∧ al e (x.1 - (E.vertex ω j w i).1) ≤ d + ε ∧
        |ac e (x.1 - (E.vertex ω j w i).1)| ≤ d + ε

theorem advance_eq (z w : ℂ) (e : Fin 4) :
    squareAdvance z w = max |al e (w - z)| |ac e (w - z)| := (max_al_ac e _).symm

theorem discrete_cut (hE : OrderedWalkLaws E) (hw : E.available ω j w) {c : ℂ} {m d ε₀ : ℝ}
    (hd : 0 < d) (hm₀ : EdgeMeshAt E ω j ε₀) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ E.edges ω j w)
    (hε₀ : 0 ≤ ε₀) (ha : dist (E.vertex ω j w a).1 c < m)
    (hb' : m + ε₀ + 2 * d < dist (E.vertex ω j w b).1 c) :
    ∃ i A B e, i ≤ E.edges ω j w ∧ a ≤ A ∧ A ≤ B ∧ B ≤ b ∧
      ∀ ε, EdgeMeshAt E ω j ε → CutAt E ω j w c m d i A B e ε := by
  classical
  let v : ℕ → ℂ := fun n => (E.vertex ω j w n).1
  have step : ∀ ε, EdgeMeshAt E ω j ε → ∀ n < E.edges ω j w, dist (v (n + 1)) (v n) ≤ ε :=
    fun ε hε n hn => vertex_near hE hw hε hn
  -- the center
  have hex : ∃ n, a ≤ n ∧ m ≤ dist (v n) c := ⟨b, hab, by change _ < dist (v b) c at hb'; linarith⟩
  obtain ⟨i, hi⟩ : ∃ i, i = Nat.find hex := ⟨_, rfl⟩
  have hi1 : a ≤ i ∧ m ≤ dist (v i) c := hi ▸ Nat.find_spec hex
  have hib : i ≤ b := hi ▸ Nat.find_min' hex ⟨hab, by change _ < dist (v b) c at hb'; linarith⟩
  have hai : a < i := by
    refine lt_of_le_of_ne hi1.1 fun h => ?_
    have := hi1.2; rw [← h] at this; exact absurd this (not_le.2 ha)
  have hi2 : dist (v (i - 1)) c < m := by
    by_contra h
    exact Nat.find_min hex (m := i - 1) (by omega) ⟨by omega, not_lt.1 h⟩
  have hcen : ∀ ε, EdgeMeshAt E ω j ε → |dist (v i) c - m| ≤ ε := by
    intro ε hε
    have h1 := step ε hε (i - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at h1
    have h2 := dist_triangle (v i) (v (i - 1)) c
    rw [abs_of_nonneg (by linarith [hi1.2])]; linarith
  -- the exit
  have hbexit : d ≤ squareAdvance (v i) (v b) := by
    by_contra h
    have h1 : ‖v b - v i‖ ≤ 2 * squareAdvance (v i) (v b) :=
      norm_le_two 0 _ (advance_eq (v i) (v b) 0 ▸ le_max_left _ _)
        (advance_eq (v i) (v b) 0 ▸ le_max_right _ _)
    rw [← dist_eq_norm] at h1
    have h2 := dist_triangle (v b) (v i) c
    have h3 := (abs_le.1 (hcen ε₀ hm₀)).2
    change _ < dist (v b) c at hb'
    linarith
  have hexB : ∃ n, i ≤ n ∧ d ≤ squareAdvance (v i) (v n) := ⟨b, hib, hbexit⟩
  obtain ⟨B, hB⟩ : ∃ B, B = Nat.find hexB := ⟨_, rfl⟩
  have hB1 : i ≤ B ∧ d ≤ squareAdvance (v i) (v B) := hB ▸ Nat.find_spec hexB
  have hB2 : ∀ n, i ≤ n → n < B → squareAdvance (v i) (v n) < d := by
    intro n hn hnB
    by_contra h
    exact Nat.find_min hexB (hB ▸ hnB) ⟨hn, not_lt.1 h⟩
  have hBb : B ≤ b := hB ▸ Nat.find_min' hexB ⟨hib, hbexit⟩
  have hiB : i < B := by
    refine lt_of_le_of_ne hB1.1 fun h => ?_
    have := hB1.2; rw [← h] at this; simp [squareAdvance] at this; linarith
  let e := exitDirection (v i) (v B) d
  have hBal : d ≤ al e (v B - v i) := al_exit hB1.2
  have hsal : ∀ n, |al e (v n - v i)| ≤ squareAdvance (v i) (v n) := fun n =>
    advance_eq (v i) (v n) e ▸ le_max_left _ _
  have hsac : ∀ n, |ac e (v n - v i)| ≤ squareAdvance (v i) (v n) := fun n =>
    advance_eq (v i) (v n) e ▸ le_max_right _ _
  -- the last midline vertex
  let P : ℕ → Prop := fun n => i ≤ n ∧ al e (v n - v i) ≤ 0
  have hPi : P i := ⟨le_rfl, by simp [al_zero]⟩
  obtain ⟨A, hA⟩ : ∃ A, A = Nat.findGreatest P B := ⟨_, rfl⟩
  have hA2 : P A := hA ▸ Nat.findGreatest_spec (P := P) hB1.1 hPi
  have hA3 : A ≤ B := hA ▸ Nat.findGreatest_le B
  have hA4 : ∀ n, A < n → n ≤ B → 0 < al e (v n - v i) := by
    intro n hn hnB
    by_contra h
    exact Nat.findGreatest_is_greatest (P := P) (hA ▸ hn) hnB ⟨hA2.1.trans hn.le, not_lt.1 h⟩
  have hAB : A < B := by
    refine lt_of_le_of_ne hA3 fun h => ?_
    have := hA2.2; rw [h] at this; linarith
  refine ⟨i, A, B, e, hib.trans hb, hai.le.trans hA2.1, hA3, hBb, fun ε hε =>
    ⟨hcen ε hε, ?_, ?_, ?_⟩⟩
  · have h1 := al_dist e (v i) (v (A + 1)) (v A)
    have h2 := step ε hε A (by omega)
    have h3 := hA4 (A + 1) (by omega) (by omega)
    have h4 := (abs_le.1 (h1.trans h2)).2
    change |al e (v A - v i)| ≤ ε
    rw [abs_le]
    exact ⟨by linarith, hA2.2.trans (dist_nonneg.trans h2)⟩
  · have h1 := al_dist e (v i) (v (B - 1 + 1)) (v (B - 1))
    have h2 := step ε hε (B - 1) (by omega)
    have h3 := (le_abs_self _).trans ((hsal (B - 1)).trans (hB2 (B - 1) (by omega) (by omega)).le)
    have h4 := (abs_le.1 (h1.trans h2)).2
    rw [Nat.sub_add_cancel (by omega)] at h4
    change |al e (v B - v i) - d| ≤ ε
    rw [abs_of_nonneg (by linarith)]
    linarith
  · intro x hx
    obtain ⟨k, k1, k2, hk⟩ := part_point hE hw hAB (hBb.trans hb) hx
    obtain ⟨n1, n2⟩ := edge_near hE hw hε (by omega) hk
    have n1' : dist x.1 (v k) ≤ ε := n1
    have n2' : dist x.1 (v (k + 1)) ≤ ε := n2
    have hk' := (hB2 k (hA2.1.trans k1) k2).le
    have h1 := (abs_le.1 ((al_dist e (v i) x.1 (v (k + 1))).trans n2')).1
    have h2 := (abs_le.1 ((al_dist e (v i) x.1 (v k)).trans n1')).2
    have h3 := (abs_sub_abs_le_abs_sub _ _).trans ((ac_dist e (v i) x.1 (v k)).trans n1')
    have h4 := hA4 (k + 1) (by omega) (by omega)
    have h5 := (le_abs_self _).trans (hsal k)
    have h6 := hsac k
    change -ε ≤ al e (x.1 - v i) ∧ al e (x.1 - v i) ≤ d + ε ∧ |ac e (x.1 - v i)| ≤ d + ε
    refine ⟨by linarith, by linarith, by linarith⟩

end CriticalFK.P373
