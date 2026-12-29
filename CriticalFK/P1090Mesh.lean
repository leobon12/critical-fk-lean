import CriticalFK.P801Defs
import IGBlueprint.Lib.N25_6LandExt

/-! P1090: in a Jordan hierarchy on the sphere the cells of the n-th generation are uniformly small.
Only finitely many boundaries are large, so a large cell of a late generation contains the
complement of a small disk; there is one at most in each generation, and these form a branch. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1090
open S10 P801

abbrev Sp := ST3.Sphere

theorem bdd (A : Set Sp) : Bornology.IsBounded A := (isCompact_univ (X := Sp)).isBounded.subset (subset_univ A)

/-- Small neighbourhoods with connected complement. -/
theorem exists_nbhd (x : Sp) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Set Sp, IsOpen B ∧ x ∈ B ∧ IsPreconnected Bᶜ ∧ B ⊆ Metric.closedBall x ε := by
  have hb : Metric.ball x ε ∈ 𝓝 x := Metric.ball_mem_nhds x hε
  induction x using OnePoint.rec with
  | infty =>
    rw [OnePoint.nhds_infty_eq, mem_sup, mem_map] at hb
    obtain ⟨K, hK, hKs⟩ := mem_cocompact.1 (coclosedCompact_eq_cocompact (X := ℂ) ▸ hb.1)
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
    have hc : IsCompact (((↑) : ℂ → Sp) '' Metric.closedBall 0 r) :=
      (isCompact_closedBall _ _).image OnePoint.continuous_coe
    refine ⟨(((↑) : ℂ → Sp) '' Metric.closedBall 0 r)ᶜ, hc.isClosed.isOpen_compl, ?_, ?_, ?_⟩
    · rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz
    · rw [compl_compl]
      exact (convex_closedBall (0 : ℂ) r).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
    · intro y hy
      induction y using OnePoint.rec with
      | infty => exact Metric.mem_closedBall_self hε.le
      | coe z =>
        refine Metric.ball_subset_closedBall (hKs fun hz => hy ⟨z, hr hz, rfl⟩)
  | coe z =>
    have h1 : ((↑) : ℂ → Sp) ⁻¹' Metric.ball (z : Sp) ε ∈ 𝓝 z :=
      OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hb
    obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 h1
    refine ⟨((↑) : ℂ → Sp) '' Metric.ball z r, OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball,
      ⟨z, Metric.mem_ball_self hr, rfl⟩, ?_, ?_⟩
    · exact (Lib.N25_6Land.compl_ball hr).2.1.isPreconnected
    · rintro _ ⟨w, hw, rfl⟩; exact Metric.ball_subset_closedBall (hrs hw)

/-- An open set with a small boundary is small, or contains the complement of a small set. -/
theorem small_or_big {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ D : Set Sp, IsOpen D →
    Metric.diam (frontier D) < δ → Metric.diam D ≤ ε ∨ ∃ B : Set Sp, Metric.diam B ≤ ε ∧ Bᶜ ⊆ D := by
  choose B hBo hBx hBc hBs using fun x : Sp => exists_nbhd x (half_pos hε)
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := Sp)) hBo
    (fun x _ => mem_iUnion.2 ⟨x, hBx x⟩)
  have hd : ∀ x, Metric.diam (B x) ≤ ε := fun x => by
    refine (Metric.diam_mono (hBs x) Metric.isBounded_closedBall).trans ?_
    exact (Metric.diam_closedBall (half_pos hε).le).trans (by linarith)
  refine ⟨δ, hδ, fun D hD hf => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, frontier D ⊆ B x := by
    rcases (frontier D).eq_empty_or_nonempty with h0 | ⟨y, hy⟩
    · exact ⟨OnePoint.infty, by rw [h0]; exact empty_subset _⟩
    · obtain ⟨x, hx⟩ := h y (mem_univ _)
      exact ⟨x, fun z hz => hx ((Metric.dist_le_diam_of_mem (bdd _) hz hy).trans_lt hf)⟩
  have hpre : (B x)ᶜ ⊆ D ∨ (B x)ᶜ ⊆ (closure D)ᶜ := by
    refine isPreconnected_iff_subset_of_disjoint.1 (hBc x) D (closure D)ᶜ hD isClosed_closure.isOpen_compl ?_ ?_
    · intro z hz
      by_cases h1 : z ∈ closure D
      · by_contra h2
        exact hz (hx ⟨h1, fun h3 => h2 (Or.inl (interior_subset h3))⟩)
      · exact Or.inr h1
    · rw [eq_empty_iff_forall_notMem]
      rintro z ⟨-, h1, h2⟩
      exact h2 (subset_closure h1)
  rcases hpre with h1 | h1
  · exact Or.inr ⟨B x, hd x, h1⟩
  · left
    refine (Metric.diam_mono (fun z hz => ?_) (bdd _)).trans (hd x)
    by_contra h2
    exact h1 h2 (subset_closure hz)

/-- Two sets of small diameter do not cover the sphere. -/
theorem not_cover : ∃ ε > 0, ∀ A B : Set Sp, Metric.diam A ≤ ε → Metric.diam B ≤ ε → A ∪ B ≠ univ := by
  let p : Sp := OnePoint.infty
  let q : Sp := ((0 : ℂ) : Sp)
  let r : Sp := ((1 : ℂ) : Sp)
  have h1 : 0 < dist p q := dist_pos.2 (OnePoint.infty_ne_coe 0)
  have h2 : 0 < dist p r := dist_pos.2 (OnePoint.infty_ne_coe 1)
  have h3 : 0 < dist q r := dist_pos.2 (fun h => zero_ne_one (OnePoint.coe_injective h))
  refine ⟨min (dist p q) (min (dist p r) (dist q r)) / 2, by positivity, fun A B hA hB hAB => ?_⟩
  set ε := min (dist p q) (min (dist p r) (dist q r)) / 2
  have he : 0 < ε := by positivity
  have e1 : 2 * ε ≤ dist p q := by simp only [ε]; linarith [min_le_left (dist p q) (min (dist p r) (dist q r))]
  have e2 : 2 * ε ≤ dist p r := by
    simp only [ε]; linarith [(min_le_right (dist p q) (min (dist p r) (dist q r))).trans (min_le_left _ _)]
  have e3 : 2 * ε ≤ dist q r := by
    simp only [ε]; linarith [(min_le_right (dist p q) (min (dist p r) (dist q r))).trans (min_le_right _ _)]
  have key : ∀ C : Set Sp, Metric.diam C ≤ ε → ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ ε := fun C hC x hx y hy =>
    (Metric.dist_le_diam_of_mem (bdd _) hx hy).trans hC
  have hp : p ∈ A ∪ B := hAB ▸ mem_univ _
  have hq : q ∈ A ∪ B := hAB ▸ mem_univ _
  have hr : r ∈ A ∪ B := hAB ▸ mem_univ _
  rcases hp with hp | hp <;> rcases hq with hq | hq <;> rcases hr with hr | hr
  all_goals first
    | linarith [key A hA _ hp _ hq] | linarith [key A hA _ hp _ hr] | linarith [key A hA _ hq _ hr]
    | linarith [key B hB _ hp _ hq] | linarith [key B hB _ hp _ hr] | linarith [key B hB _ hq _ hr]

theorem disjoint_level (T : P38.SeparatedDomainTree Sp) : ∀ (s t : List ℕ), s.length = t.length →
    T.active s → T.active t → s ≠ t → Disjoint (T.domain s) (T.domain t) := by
  intro s
  induction s with
  | nil => intro t h _ _ hne; exact absurd (List.length_eq_zero_iff.1 h.symm).symm hne
  | cons i s ih =>
    intro t h hs ht hne
    cases t with
    | nil => simp at h
    | cons j t =>
      by_cases e : s = t
      · subst e
        exact (T.siblings s i j hs ht fun h => hne (by rw [h])).mono subset_closure subset_closure
      · exact (ih t (by simpa using h) (T.parent_active _ _ hs) (T.parent_active _ _ ht) e).mono
          (subset_closure.trans (T.child_closure _ _ hs)) (subset_closure.trans (T.child_closure _ _ ht))

/-- **The generations of a Jordan hierarchy shrink uniformly.** -/
theorem mesh (D : JordanHierarchy) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s : List ℕ, s.length = n → D.tree.active s → Metric.diam (D.tree.domain s) ≤ ε := by
  obtain ⟨ε₁, hε₁, hcov⟩ := not_cover
  obtain ⟨δ, hδ, hsb⟩ := small_or_big (lt_min hε hε₁)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ s, D.tree.active s → N ≤ s.length → Metric.diam (frontier (D.tree.domain s)) < δ := by
    obtain ⟨M, hM⟩ := ((D.finite_large δ hδ).image List.length).bddAbove
    refine ⟨M + 1, fun s hs hl => lt_of_not_ge fun h => ?_⟩
    have h1 : s ≠ [] := by rintro rfl; simp at hl
    have : s.length ≤ M := hM ⟨s, ⟨h1, hs, h⟩, rfl⟩
    omega
  by_contra hcon
  rw [not_eventually] at hcon
  have hbig : ∀ n, ∃ s : List ℕ, s.length = n ∧ D.tree.active s ∧ ε < Metric.diam (D.tree.domain s) := by
    intro n
    obtain ⟨k, hk, hk2⟩ := frequently_atTop.1 hcon n
    push Not at hk2
    obtain ⟨s, h1, h2, h3⟩ := hk2
    have e : s.take (k - n) ++ s.drop (k - n) = s := List.take_append_drop _ _
    refine ⟨s.drop (k - n), by rw [List.length_drop, h1]; omega, ?_, h3.trans_le ?_⟩
    · exact D.tree.active_suffix (s.take (k - n)) _ (e.symm ▸ h2)
    · refine Metric.diam_mono ?_ (bdd _)
      have := D.tree.domain_suffix (s.take (k - n)) (s.drop (k - n)) (e.symm ▸ h2)
      rwa [e] at this
  have huniq : ∀ s t : List ℕ, s.length = t.length → N ≤ s.length → D.tree.active s → D.tree.active t →
      ε < Metric.diam (D.tree.domain s) → ε < Metric.diam (D.tree.domain t) → s = t := by
    intro s t hl hNs hs ht h1 h2
    by_contra hne
    have hd := disjoint_level D.tree s t hl hs ht hne
    rcases hsb _ (D.tree.isOpen s) (hN s hs hNs) with h3 | ⟨A, hA, hA'⟩
    · exact absurd (h3.trans (min_le_left _ _)) (not_le.2 h1)
    rcases hsb _ (D.tree.isOpen t) (hN t ht (hl ▸ hNs)) with h3 | ⟨B, hB, hB'⟩
    · exact absurd (h3.trans (min_le_left _ _)) (not_le.2 h2)
    refine hcov A B (hA.trans (min_le_right _ _)) (hB.trans (min_le_right _ _)) (eq_univ_of_forall fun x => ?_)
    by_contra hx
    exact disjoint_left.1 hd (hA' fun h => hx (Or.inl h)) (hB' fun h => hx (Or.inr h))
  choose b hb1 hb2 hb3 using hbig
  have hshift : ∀ n, N ≤ n → ∃ i, b (n + 1) = i :: b n := by
    intro n hn
    obtain ⟨i, t, e⟩ : ∃ i t, b (n + 1) = i :: t := by
      cases h : b (n + 1) with
      | nil => have := hb1 (n + 1); rw [h] at this; simp at this
      | cons i t => exact ⟨i, t, rfl⟩
    have hact := hb2 (n + 1)
    have hlen := hb1 (n + 1)
    have hdi := hb3 (n + 1)
    rw [e] at hact hlen hdi
    have hl : t.length = n := by simpa using hlen
    refine ⟨i, e.trans (congrArg _ (huniq t (b n) (by rw [hl, hb1]) (by omega) (D.tree.parent_active _ _ hact)
      (hb2 n) (hdi.trans_le (Metric.diam_mono ?_ (bdd _))) (hb3 n)))⟩
    exact subset_closure.trans (D.tree.child_closure _ _ hact)
  let a : ℕ → List ℕ := fun n => (b (n + N)).drop N
  have hsplit : ∀ n, (b (n + N)).take N ++ a n = b (n + N) := fun n => List.take_append_drop _ _
  have haa : ∀ n, D.tree.active (a n) := fun n =>
    D.tree.active_suffix ((b (n + N)).take N) _ ((hsplit n).symm ▸ hb2 _)
  have has : ∀ n, ∃ i, a (n + 1) = i :: a n := by
    intro n
    obtain ⟨i, hi⟩ := hshift (n + N) (by omega)
    have e : a (n + 1) = (i :: b (n + N)).drop N := by
      simp only [a]; rw [show n + 1 + N = n + N + 1 by omega, hi]
    have hlen : N < (i :: b (n + N)).length := by simp [hb1]
    refine ⟨(i :: b (n + N))[N], ?_⟩
    rw [e, List.drop_eq_getElem_cons hlen]
    rfl
  have hlim := D.shrink a haa has
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hε).exists
  refine absurd hn (not_lt.2 ((hb3 (n + N)).le.trans (Metric.diam_mono ?_ (bdd _))))
  have := D.tree.domain_suffix ((b (n + N)).take N) (a n) ((hsplit n).symm ▸ hb2 _)
  rwa [hsplit] at this

#print axioms mesh
end CriticalFK.P1090
