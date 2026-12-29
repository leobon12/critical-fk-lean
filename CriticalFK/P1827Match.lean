import CriticalFK.P1827Planar
import CriticalFK.P705Bit

/-! P1827 (`P704.Gap2`): every loop of the limit has its own loop in the finite maps, every large finite loop is one of these, and
a finite loop which separates two of them for infinitely many sizes gives a loop which separates in the limit. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P1827
open S09 ST3

/-- q is not cut off from p by the loop K. -/
abbrev Joins (K : Loop) (p q : ST3.Sphere) : Prop := q ∈ connectedComponentIn K.traceᶜ p

/-- The loop K has I and J on different sides. -/
def Cuts (K I J : Loop) : Prop := ∀ p ∈ I.trace, ∀ q ∈ J.trace, ¬ Joins K p q

theorem trace_conn (L : Loop) : IsConnected L.trace := isConnected_range (Quot.out L : ParametrizedLoop).continuous

theorem joins_symm {K : Loop} {p q : ST3.Sphere} (h : Joins K p q) : Joins K q p := by
  unfold Joins
  rw [← connectedComponentIn_eq h]
  refine mem_connectedComponentIn fun hn => ?_
  unfold Joins at h
  rw [connectedComponentIn_eq_empty (not_not.2 hn)] at h
  exact h

theorem cuts_symm {K I J : Loop} (h : Cuts K I J) : Cuts K J I := fun p hp q hq hj => h q hq p hp (joins_symm hj)

theorem joins_of {K : Loop} {S : Set ST3.Sphere} (hS : IsPreconnected S) (hd : Disjoint S K.trace) {p q : ST3.Sphere}
    (hp : p ∈ S) (hq : q ∈ S) : Joins K p q :=
  hS.subset_connectedComponentIn hp (fun _ h1 h2 => hd.le_bot ⟨h1, h2⟩) hq

theorem not_small {S : Set ST3.Sphere} {z : ST3.Sphere} {r d : ℝ} (hr : 0 ≤ r) (h : S ⊆ Metric.closedBall z r) (hd : 2 * r < d) :
    ¬ d < Metric.diam S := fun h1 => by
  have := (Metric.diam_mono h Metric.isBounded_closedBall).trans (Metric.diam_closedBall hr)
  linarith

/-- A loop between two large loops is large. -/
theorem cuts_large {d : ℝ} (hd : 0 < d) : ∃ ε > 0, ∀ K I J : Loop, d < I.diameter → d < J.diameter →
    Disjoint I.trace K.trace → Disjoint J.trace K.trace → Cuts K I J → ε < K.diameter := by
  obtain ⟨ε, hε, h⟩ := P705.small_component (show 0 < d / 4 by linarith)
  refine ⟨ε, hε, fun K I J hI hJ dI dJ hc => ?_⟩
  by_contra hn
  obtain ⟨p, hp⟩ := (trace_conn I).nonempty
  have sI : I.trace ⊆ connectedComponentIn K.traceᶜ p := fun q hq => joins_of (trace_conn I).isPreconnected dI hp hq
  obtain ⟨z, hz | hz⟩ := h K (not_lt.1 hn) p
  · exact not_small (by linarith) (sI.trans hz) (by linarith) hI
  · exact not_small (by linarith) (Subset.trans (fun q hq hq' => hc p hp q hq hq') hz) (by linarith) hJ

theorem near_point {a b : Loop} {ε : ℝ} (h : dist a b < ε) {p : ST3.Sphere} (hp : p ∈ b.trace) : ∃ q ∈ a.trace, dist q p < ε := by
  change dLoop a b < ε at h
  rw [show dLoop a b = dLoop b a from dist_comm a b, ← Quot.out_eq b, ← Quot.out_eq a] at h
  change dLoop (loopOf _) (loopOf _) < _ at h
  rw [dLoop_loopOf] at h
  obtain ⟨k, hk⟩ := P12.frechet_exists_lt h
  obtain ⟨t, rfl⟩ := hp
  exact ⟨_, ⟨k t, rfl⟩, by rw [dist_comm]; exact (ContinuousMap.dist_apply_le_dist t).trans_lt hk⟩

/-- Points of the limit loop are limits of points of the loops. -/
theorem points_to {a : ℕ → Loop} {b : Loop} (h : Tendsto a atTop (𝓝 b)) {p : ST3.Sphere} (hp : p ∈ b.trace) :
    ∃ q : ℕ → ST3.Sphere, (∀ n, q n ∈ (a n).trace) ∧ Tendsto q atTop (𝓝 p) := by
  have h1 (n : ℕ) : ∃ q ∈ (a n).trace, dist q p < dist (a n) b + 1 / ((n:ℝ) + 1) :=
    near_point (lt_add_of_pos_right _ (by positivity)) hp
  choose q hq hd using h1
  refine ⟨q, hq, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (hd n).le) ?_)⟩
  simpa using (tendsto_iff_dist_tendsto_zero.1 h).add tendsto_one_div_add_atTop_nhds_zero_nat

/-- One matching at every tolerance, the third clause of `S09.FullLoopComparison`, without the lengths. -/
def Matches (Γ : LoopCollection) {ι : ℕ → Type} (L : ∀ n, ι n → Loop) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∃ (A : Set (ι n)) (B : Set (Occurrence Γ)) (e : A ≃ B),
    (∀ i : A, dist (L n i.val) (occurrenceLoop (e i).val) < ε) ∧ (∀ i, i ∉ A → (L n i).diameter ≤ ε) ∧
      ∀ j, j ∉ B → (occurrenceLoop j).diameter ≤ ε

theorem occ_ne {Γ : LoopCollection} (hy : Γ.IsSimpleDisjoint) {i j : Occurrence Γ} (h : i ≠ j) :
    occurrenceLoop i ≠ occurrenceLoop j := fun e => by
  obtain ⟨p, hp⟩ := (trace_conn (occurrenceLoop i)).nonempty
  exact (hy.2 i j h).le_bot ⟨hp, e ▸ hp⟩

theorem occ_pos {Γ : LoopCollection} (i : Occurrence Γ) : 0 < (occurrenceLoop i).diameter := i.val.1.property

theorem diam_near {a b : Loop} {ε : ℝ} (h : dist a b < ε) : b.diameter < a.diameter + 2 * ε := by
  have h1 := (abs_le.1 (diameter_lipschitz a b)).1
  change dLoop a b < ε at h
  linarith

/-- **The finite loops which belong to the loops of the limit.** -/
theorem exists_sel {Γ : LoopCollection} (hy : Γ.IsSimpleDisjoint) {ι : ℕ → Type} [∀ n, Finite (ι n)] [∀ n, Nonempty (ι n)]
    {L : ∀ n, ι n → Loop} (hm : Matches Γ L) :
    ∃ sel : Occurrence Γ → ∀ n, ι n, (∀ i, Tendsto (fun n => L n (sel i n)) atTop (𝓝 (occurrenceLoop i))) ∧
      ∀ δ > 0, ∃ F : Set (Occurrence Γ), F.Finite ∧ ∀ᶠ n in atTop, ∀ I, δ < (L n I).diameter → ∃ i ∈ F, sel i n = I := by
  have hmin (i : Occurrence Γ) (n : ℕ) : ∃ I : ι n, ∀ J, dist (L n I) (occurrenceLoop i) ≤ dist (L n J) (occurrenceLoop i) :=
    Finite.exists_min fun I => dist (L n I) (occurrenceLoop i)
  choose sel hsel using hmin
  have near (i : Occurrence Γ) {ε : ℝ} (hε : 0 < ε) (n : ℕ) (hi : ε < (occurrenceLoop i).diameter)
      (h : ∃ (A : Set (ι n)) (B : Set (Occurrence Γ)) (e : A ≃ B),
        (∀ i : A, dist (L n i.val) (occurrenceLoop (e i).val) < ε) ∧ (∀ i, i ∉ A → (L n i).diameter ≤ ε) ∧
          ∀ j, j ∉ B → (occurrenceLoop j).diameter ≤ ε) : dist (L n (sel i n)) (occurrenceLoop i) < ε := by
    obtain ⟨A, B, e, h1, -, h3⟩ := h
    have hB : i ∈ B := by by_contra hn; linarith [h3 i hn]
    have h4 := h1 (e.symm ⟨i, hB⟩)
    rw [e.apply_symm_apply] at h4
    exact (hsel i n _).trans_lt h4
  refine ⟨sel, fun i => Metric.tendsto_atTop'.2 fun ε hε => ?_, fun δ hδ => ?_⟩
  · have h0 : 0 < min ε ((occurrenceLoop i).diameter / 2) := lt_min hε (half_pos (occ_pos i))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hm _ h0)
    refine ⟨N, fun n hn => (near i h0 n ?_ (hN n hn.le)).trans_le (min_le_left _ _)⟩
    exact (min_le_right _ _).trans_lt (half_lt_self (occ_pos i))
  · have hF := finite_large_occurrences Γ (δ / 4) (by linarith)
    set F := {i : Occurrence Γ | δ / 4 < (occurrenceLoop i).diameter} with hFd
    refine ⟨F, hF, ?_⟩
    -- a common gap between the large loops
    obtain ⟨g, hg, hgap⟩ : ∃ g > 0, ∀ i ∈ F, ∀ j ∈ F, i ≠ j → g ≤ dist (occurrenceLoop i) (occurrenceLoop j) := by
      have h1 : ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ i ∈ F, ∀ j ∈ F, i ≠ j → g ≤ dist (occurrenceLoop i) (occurrenceLoop j) := by
        refine (eventually_all_finite hF).2 fun i _ => (eventually_all_finite hF).2 fun j _ => ?_
        by_cases hij : i = j
        · exact Eventually.of_forall fun _ h => (h hij).elim
        · filter_upwards [Ioo_mem_nhdsGT (dist_pos.2 (occ_ne hy hij))] with g hg _ using hg.2.le
      obtain ⟨g, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
      exact ⟨g, h3, h2⟩
    have h0 : 0 < min (δ / 16) (g / 4) := lt_min (by linarith) (by linarith)
    filter_upwards [hm _ h0] with n hn I hI
    have e1 := min_le_left (δ / 16) (g / 4)
    have e2 := min_le_right (δ / 16) (g / 4)
    obtain ⟨A, B, e, h1, h2, h3⟩ := id hn
    have mem {J : ι n} (hJ : δ / 2 < (L n J).diameter) : ∃ hA : J ∈ A, (e ⟨J, hA⟩).val ∈ F := by
      have hA : J ∈ A := by by_contra hc; linarith [h2 J hc]
      have h4 := h1 ⟨J, hA⟩
      rw [dist_comm] at h4
      exact ⟨hA, by change δ / 4 < _; linarith [diam_near h4]⟩
    obtain ⟨hA, hi⟩ := mem (J := I) (by linarith)
    set i := (e ⟨I, hA⟩).val with hid
    have h5 : dist (L n I) (occurrenceLoop i) < _ := h1 ⟨I, hA⟩
    have h5' := diam_near (dist_comm (L n I) _ ▸ h5)
    have h5'' := diam_near h5
    have h6 := near i h0 n (by linarith) hn
    have h6' := diam_near h6
    obtain ⟨hA', hi'⟩ := mem (J := sel i n) (by linarith)
    refine ⟨i, hi, ?_⟩
    have h7 : dist (L n (sel i n)) (occurrenceLoop (e ⟨sel i n, hA'⟩).val) < _ := h1 ⟨sel i n, hA'⟩
    have h8 : (e ⟨sel i n, hA'⟩).val = i := by
      by_contra hc
      have h9 := hgap _ hi' _ hi hc
      have h10 := dist_triangle_left (occurrenceLoop (e ⟨sel i n, hA'⟩).val) (occurrenceLoop i) (L n (sel i n))
      linarith
    exact congrArg Subtype.val (e.injective (Subtype.ext h8) : (⟨sel i n, hA'⟩ : A) = ⟨I, hA⟩)

/-- **No separator in the limit, none in the finite maps.** -/
theorem eventually_joined {Γ : LoopCollection} {ι : ℕ → Type} {L : ∀ n, ι n → Loop}
    (hdis : ∀ n I J, I ≠ J → Disjoint (L n I).trace (L n J).trace) {sel : Occurrence Γ → ∀ n, ι n}
    (h1 : ∀ i, Tendsto (fun n => L n (sel i n)) atTop (𝓝 (occurrenceLoop i)))
    (h2 : ∀ δ > 0, ∃ F : Set (Occurrence Γ), F.Finite ∧ ∀ᶠ n in atTop, ∀ I, δ < (L n I).diameter → ∃ i ∈ F, sel i n = I)
    {i j : Occurrence Γ} (hij : ∀ k, k ≠ i → k ≠ j → ¬ Cuts (occurrenceLoop k) (occurrenceLoop i) (occurrenceLoop j)) :
    ∀ᶠ n in atTop, ∀ K, K ≠ sel i n → K ≠ sel j n → ¬ Cuts (L n K) (L n (sel i n)) (L n (sel j n)) := by
  let d := min (occurrenceLoop i).diameter (occurrenceLoop j).diameter / 2
  have hd : 0 < d := half_pos (lt_min (occ_pos i) (occ_pos j))
  obtain ⟨ε, hε, h3⟩ := cuts_large hd
  obtain ⟨F, hF, h4⟩ := h2 ε hε
  have diam (k : Occurrence Γ) (hk : d < (occurrenceLoop k).diameter) : ∀ᶠ n in atTop, d < (L n (sel k n)).diameter := by
    have h0 : 0 < ((occurrenceLoop k).diameter - d) / 2 := by linarith
    filter_upwards [Metric.tendsto_nhds.1 (h1 k) _ h0] with n hn
    linarith [diam_near hn]
  have hi : d < (occurrenceLoop i).diameter := by
    have := min_le_left (occurrenceLoop i).diameter (occurrenceLoop j).diameter
    have := occ_pos i
    simp only [d]; linarith
  have hj : d < (occurrenceLoop j).diameter := by
    have := min_le_right (occurrenceLoop i).diameter (occurrenceLoop j).diameter
    have := occ_pos j
    simp only [d]; linarith
  have h5 : ∀ k ∈ F, ∀ᶠ n in atTop, k ≠ i → k ≠ j → ¬ Cuts (L n (sel k n)) (L n (sel i n)) (L n (sel j n)) := by
    intro k _
    by_cases hki : k = i
    · exact Eventually.of_forall fun _ h => (h hki).elim
    by_cases hkj : k = j
    · exact Eventually.of_forall fun _ _ h => (h hkj).elim
    have h6 := hij k hki hkj
    unfold Cuts at h6
    push Not at h6
    obtain ⟨p, hp, q, hq, h7⟩ := h6
    obtain ⟨p', hp', tp⟩ := points_to (h1 i) hp
    obtain ⟨q', hq', tq⟩ := points_to (h1 j) hq
    have h8 := ((h1 k).prodMk_nhds (tp.prodMk_nhds tq)).eventually (P205.isOpen_component.mem_nhds h7)
    exact h8.mono fun n hn _ _ hc => hc _ (hp' n) _ (hq' n) hn
  filter_upwards [diam i hi, diam j hj, h4, (eventually_all_finite hF).2 h5] with n a b c e K hKi hKj hK
  obtain ⟨k, hk, rfl⟩ := c K (h3 _ _ _ a b (hdis n _ _ hKi.symm) (hdis n _ _ hKj.symm) hK)
  exact e k hk (fun h => hKi (by rw [h])) (fun h => hKj (by rw [h])) hK

end CriticalFK.P1827
#print axioms CriticalFK.P1827.exists_sel
#print axioms CriticalFK.P1827.eventually_joined
