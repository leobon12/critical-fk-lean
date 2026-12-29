import CriticalFK.P365Hull
import CriticalFK.P365Shadow
import CriticalFK.P365March

/-! P365: the surgery at one fixed finite map. The current circuit may be an
earlier one which still contains the path; every circuit is charged once. -/
noncomputable section
open Set Metric IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P365
open CriticalFK.S17

variable {Ω : Type} {O : Window} {W : ℕ → Type} {E : PassageData Ω O W}
  {ω : Ω} {j : ℕ}

/-- The planar image of a walk. -/
def pic (E : PassageData Ω O W) (ω : Ω) (j : ℕ) (w : W j) : Set ℂ :=
  range fun t => (E.draw ω j w t).1

theorem pic_compact (w : W j) : IsCompact (pic E ω j w) :=
  isCompact_range (by fun_prop)

theorem pic_preconnected (w : W j) : IsPreconnected (pic E ω j w) :=
  isPreconnected_range (by fun_prop)

theorem pic_winds {g : S15.ShellGeometry} {s : S15.Shell} {w : W j}
    (h : Winds g s (E.draw ω j w)) :
    pic E ω j w ⊆ closedBall s.center (g.outer * s.radius) := by
  rintro _ ⟨t, rfl⟩; exact (h.2.2.2.1 t).2.le

/-- A point beyond finitely many closed discs. -/
theorem exists_far (S : Finset S15.Shell) (R : S15.Shell → ℝ) :
    ∃ P : ℂ, ∀ s ∈ S, P ∉ closedBall s.center (R s) := by
  have hb : Bornology.IsBounded (⋃ s ∈ S, closedBall s.center (R s)) :=
    (Bornology.isBounded_biUnion_finset S).2 fun s _ => isBounded_closedBall
  obtain ⟨P, hP⟩ : ∃ P, P ∉ ⋃ s ∈ S, closedBall s.center (R s) := by
    by_contra hcon
    push Not at hcon
    exact NormedSpace.unbounded_univ ℝ ℂ (eq_univ_of_forall hcon ▸ hb)
  exact ⟨P, fun s hs h => hP (mem_biUnion hs h)⟩

theorem chain_walk (hS : Splicing E) {g : S15.ShellGeometry} (hg : g.Valid)
    {S : Finset S15.Shell} {δ : ℝ} (hSr : ∀ s ∈ S, 0 < s.radius)
    (hSδ : ∀ s ∈ S, 2 * (g.outer * s.radius) ≤ δ)
    {c : S15.Shell → W j} (hc : ∀ s ∈ S, E.available ω j (c s) ∧ Winds g s (E.draw ω j (c s)))
    (γ : C(unitInterval, O)) {m : ℕ} {T : ℕ → unitInterval} {σ : ℕ → S15.Shell}
    (hT : Monotone T) (hT0 : T 0 = 0) (hT1 : T (m + 1) = 1) (hσ : ∀ i, σ i ∈ S)
    (hin : ∀ i, ∀ u ∈ Icc (T i) (T (i + 1)),
      dist (γ u).1 (σ i).center ≤ g.inner * (σ i).radius) :
    ∃ w : W j, E.available ω j w ∧ Shadow E ω j γ δ 1 w ∧
      E.edges ω j w ≤ ∑ i ∈ Finset.range (m + 1), E.edges ω j (c (σ i)) := by
  have hE := hS.1
  obtain ⟨hc0, hci, hio, -⟩ := hg
  obtain ⟨P, hP⟩ := exists_far S fun s => g.outer * s.radius
  let X : S15.Shell → Set ℂ := fun s => pic E ω j (c s)
  let D : S15.Shell → Set ℂ := fun s => hull P (X s)
  have hXP : ∀ s ∈ S, P ∉ X s := fun s hs h => hP s hs (pic_winds (hc s hs).2 h)
  have hX : ∀ s, IsClosed (X s) := fun s => (pic_compact _).isClosed
  have hDball : ∀ s ∈ S, D s ⊆ closedBall s.center (g.outer * s.radius) := fun s hs =>
    hull_sub_ball (mul_pos (by linarith) (hSr s hs)).le (pic_winds (hc s hs).2) (hP s hs)
  have hDin : ∀ s ∈ S, closedBall s.center (g.inner * s.radius) ⊆ D s := by
    intro s hs
    obtain ⟨-, hr, -, hann, hsep⟩ := (hc s hs).2
    refine ball_sub_hull hr (hX s) ?_ (not_le.1 fun h => hP s hs h) (hXP s hs) ?_
    · rintro _ ⟨t, rfl⟩; exact (hann t).1
    · intro p h0 h1
      obtain ⟨a, b, hab⟩ := hsep p h0 h1
      exact ⟨a, b, hab.symm⟩
  -- every point of a circuit is near every point of its hull
  have hnear : ∀ s ∈ S, ∀ x ∈ range (E.draw ω j (c s)), ∀ u, (γ u).1 ∈ D s →
      dist x (γ u) ≤ δ := by
    rintro s hs _ ⟨t, rfl⟩ u hu
    have h1 : dist (E.draw ω j (c s) t).1 s.center ≤ g.outer * s.radius :=
      pic_winds (hc s hs).2 ⟨t, rfl⟩
    have h2 : dist (γ u).1 s.center ≤ g.outer * s.radius := hDball s hs hu
    have h3 := dist_triangle_right (E.draw ω j (c s) t).1 (γ u).1 s.center
    have h4 := hSδ s hs
    change dist (E.draw ω j (c s) t).1 (γ u).1 ≤ δ
    linarith
  let Reach : unitInterval → S15.Shell → ℕ → Prop := fun t s A =>
    ∃ w : W j, E.available ω j w ∧ E.edges ω j w ≤ A ∧ Shadow E ω j γ δ t w ∧
      ∃ a ≤ E.edges ω j (c s), E.draw ω j w 1 = E.vertex ω j (c s) a
  let Inv : unitInterval → S15.Shell → ℕ → Prop := fun t s A =>
    ∀ s' ∈ S, D s ⊆ D s' → Reach t s' A
  have hinD : ∀ i, ∀ u ∈ Icc (T i) (T (i + 1)), (γ u).1 ∈ D (σ i) := fun i u hu =>
    hDin _ (hσ i) (hin i u hu)
  -- the time runs while the path stays in the hull
  have extend : ∀ i s A, D (σ i) ⊆ D s → Inv (T i) s A → Inv (T (i + 1)) s A := by
    intro i s A hsub h s' hs' hss'
    obtain ⟨w, w1, w2, w3, a, ha, hwa⟩ := h s' hs' hss'
    refine ⟨w, w1, w2, w3.extend hE w1 (hT (Nat.le_succ i)) fun t ht => ?_, a, ha, hwa⟩
    rw [hwa]
    exact hnear s' hs' _ (vertex_mem hE (hc s' hs').1 ha) t (hss' (hsub (hinD i t ht)))
  have main : ∀ n, ∃ s ∈ S, ∃ A, D (σ n) ⊆ D s ∧
      A + E.edges ω j (c s) ≤ ∑ i ∈ Finset.range (n + 1), E.edges ω j (c (σ i)) ∧
      Inv (T n) s A := by
    intro n
    induction n with
    | zero =>
      refine ⟨σ 0, hσ 0, 0, Subset.rfl, by simp, fun s' hs' hss' => ?_⟩
      have hav := (hc s' hs').1
      obtain ⟨p1, p2, p3, p4, p5⟩ := (hE.1 ω j _ hav).2.2.1 0 0 le_rfl (Nat.zero_le _)
      refine ⟨_, p1, by omega, Shadow.start (by omega) fun t ht => ?_, 0, Nat.zero_le _, p4⟩
      rw [(hE.1 ω j _ p1).1, p3]
      have ht0 : t = T 0 := le_antisymm ht (by rw [hT0]; exact unitInterval.nonneg')
      exact hnear s' hs' _ (vertex_mem hE hav (Nat.zero_le _)) t
        (hss' (hinD 0 t ⟨ht0.ge, ht.trans (hT (Nat.le_succ 0))⟩))
    | succ n ih =>
      obtain ⟨s, hs, A, hsub, hcost, hinv⟩ := ih
      have hinv' := extend n s A hsub hinv
      rw [Finset.sum_range_succ]
      by_cases hin1 : D (σ (n + 1)) ⊆ D s
      · exact ⟨s, hs, A, hin1, hcost.trans (Nat.le_add_right _ _), hinv'⟩
      refine ⟨σ (n + 1), hσ _, A + E.edges ω j (c s), Subset.rfl, by omega, fun s' hs' hss' => ?_⟩
      have hx1 : (γ (T (n + 1))).1 ∈ D s := hsub (hinD n _ ⟨hT (Nat.le_succ n), le_rfl⟩)
      have hx2 : (γ (T (n + 1))).1 ∈ D s' := hss' (hinD (n + 1) _ ⟨le_rfl, hT (Nat.le_succ _)⟩)
      rcases hull_trichotomy (hX s) (hX s') (pic_preconnected _) (pic_preconnected _)
        (hXP s hs) (hXP s' hs') ⟨_, hx1, hx2⟩ with ⟨z, ⟨t, ht⟩, ⟨t', ht'⟩⟩ | h | h
      · obtain ⟨a, b, ha, hb, hab⟩ := hS.2.2.1 ω j (c s) (c s') (hc s hs).1 (hc s' hs').1
          ⟨E.draw ω j (c s) t, ⟨t, rfl⟩, ⟨t', Subtype.ext (ht'.trans ht.symm)⟩⟩
        obtain ⟨w, w1, w2, w3, a', ha', hwa⟩ := hinv' s hs Subset.rfl
        obtain ⟨u, u1, u2, u3, u4⟩ := w3.round hS w1 (hc s hs).1 (hc s hs).2.1 ha' ha hwa
          fun x hx => hnear s hs x hx _ hx1
        exact ⟨u, u1, by omega, u4, b, hb, u3.trans hab⟩
      · obtain ⟨w, w1, w2, w3⟩ := hinv' s' hs' h
        exact ⟨w, w1, by omega, w3⟩
      · exact absurd (hss'.trans h) hin1
  obtain ⟨s, hs, A, hsub, hcost, hinv⟩ := main m
  obtain ⟨w, w1, w2, w3, -⟩ := extend m s A hsub hinv s hs Subset.rfl
  exact ⟨w, w1, hT1 ▸ w3, by omega⟩

end CriticalFK.P365
