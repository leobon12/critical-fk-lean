import CriticalFK.P2124Words
import CriticalFK.P1693Lists

/-! P2124: ranks. Some lists of entries, whose sizes are close to the jumps of some paths; the entry with rank r stands at one jump. -/
noncomputable section
open Set
open scoped NNReal Classical
namespace CriticalFK.P2124
open P1153

/-- The large jumps of some paths, sorted by size. -/
def jumpList (w : ℕ → S12.SidePath) (ss : List ℕ) (J : ℕ → Finset ℝ≥0) : List (ℕ × ℝ≥0) :=
  (ss.flatMap fun k => (J k).toList.map fun θ => (k, θ)).mergeSort fun a b => decide (|G (w a.1) a.2| ≥ |G (w b.1) b.2|)

theorem mem_jumpList {w : ℕ → S12.SidePath} {ss : List ℕ} {J : ℕ → Finset ℝ≥0} {k θ} : (k, θ) ∈ jumpList w ss J ↔ k ∈ ss ∧ θ ∈ J k := by
  unfold jumpList
  rw [(List.mergeSort_perm _ _).mem_iff]
  simp only [List.mem_flatMap, List.mem_map, Finset.mem_toList, Prod.mk.injEq]
  constructor
  · rintro ⟨a, h1, b, h2, rfl, rfl⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨k, h1, θ, h2, rfl, rfl⟩

/-- **The entry with rank r.** -/
theorem rank_one {A : Type*} (f : A → ℕ) {P : ℝ} (hP : 0 < P) {ss : List ℕ} (E : ℕ → List A) {w : ℕ → S12.SidePath} {K : ℝ≥0} {κ δ : ℝ}
    {J : ℕ → Finset ℝ≥0} (hJ : ∀ k θ, θ ∈ J k ↔ θ ≤ K ∧ κ < |G (w k) θ|)
    (g1 : ∀ k ∈ ss, ∀ θ ≤ K, δ ≤ abs (|G (w k) θ| - κ))
    (g2 : ∀ k ∈ ss, ∀ θ ∈ J k, ∀ k' ∈ ss, ∀ θ' ∈ J k', (k, θ) ≠ (k', θ') → δ ≤ abs (|G (w k) θ| - |G (w k') θ'|))
    (τ : ℕ → ℕ → ℝ≥0) (t1 : ∀ k ∈ ss, Function.Injective (τ k)) (t2 : ∀ k ∈ ss, ∀ n < (E k).length, τ k n ≤ K)
    (t3 : ∀ k ∈ ss, ∀ n a, (E k)[n]? = some a → abs ((f a : ℝ) / P - |G (w k) (τ k n)|) < δ / 2)
    (t4 : ∀ k ∈ ss, ∀ θ ∈ J k, ∃ n < (E k).length, τ k n = θ) {r : ℕ} {k θ} (hr : (jumpList w ss J)[r]? = some (k, θ)) :
    ∃ n a, (E k)[n]? = some a ∧ τ k n = θ ∧ ((ss.flatMap E).mergeSort fun a b => decide (f a ≥ f b))[r]? = some a := by
  have at_ : ∀ k ∈ ss, ∀ θ ∈ J k, ∃ n a, (E k)[n]? = some a ∧ τ k n = θ := fun k hk θ hθ => by
    obtain ⟨n, h1, h2⟩ := t4 k hk θ hθ
    exact ⟨n, _, List.getElem?_eq_getElem h1, h2⟩
  obtain ⟨hk, hθ⟩ := mem_jumpList.1 (List.mem_of_getElem? hr)
  obtain ⟨n0, a0, e1, e2⟩ := at_ k hk θ hθ
  let φ : ℕ × ℝ≥0 → A := fun q => if h : ∃ a n, (E q.1)[n]? = some a ∧ τ q.1 n = q.2 then h.choose else a0
  have hφ : ∀ k ∈ ss, ∀ n a, (E k)[n]? = some a → φ (k, τ k n) = a := fun k hk n a ha => by
    have h : ∃ a' n', (E k)[n']? = some a' ∧ τ k n' = τ k n := ⟨a, n, ha, rfl⟩
    have h1 : φ (k, τ k n) = h.choose := dite_eq_left h
    obtain ⟨n', h2, h3⟩ := h.choose_spec
    rw [t1 k hk h3, ha] at h2
    rw [h1]; exact (Option.some.inj h2).symm
  have big : ∀ k ∈ ss, ∀ n a, (E k)[n]? = some a → (κ * P < f a ↔ τ k n ∈ J k) := fun k hk n a ha => by
    have hn := (List.getElem?_eq_some_iff.1 ha).1
    have h1 := abs_lt.1 (t3 k hk n a ha)
    have h2 := g1 k hk (τ k n) (t2 k hk n hn)
    rw [hJ, ← lt_div_iff₀ hP]
    constructor
    · intro h; refine ⟨t2 k hk n hn, ?_⟩
      by_contra h3
      rw [abs_of_nonpos (by linarith)] at h2; linarith
    · rintro ⟨-, h⟩
      rw [abs_of_pos (by linarith)] at h2; linarith
  have perm : ∀ k ∈ ss, ((E k).filter fun a => decide (κ * P < f a)).Perm (((J k).toList.map fun θ => (k, θ)).map φ) := fun k hk => by
    have h1 : (E k).filter (fun a => decide (κ * P < f a)) =
        ((List.finRange (E k).length).filter fun i => decide (κ * P < f ((E k).get i))).map (E k).get := by
      conv_lhs => rw [← List.map_get_finRange (E k)]
      rw [List.filter_map]; rfl
    have h2 : (((List.finRange (E k).length).filter fun i => decide (κ * P < f ((E k).get i))).map fun i : Fin (E k).length => τ k i.1).Perm (J k).toList := by
      rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _ |>.map fun a b h => Fin.ext (t1 k hk h)) (Finset.nodup_toList _)]
      intro θ
      simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, Finset.mem_toList]
      constructor
      · rintro ⟨i, h3, rfl⟩; exact (big k hk i _ (List.getElem?_eq_getElem i.2)).1 h3
      · intro h3
        obtain ⟨n, h4, rfl⟩ := t4 k hk θ h3
        exact ⟨⟨n, h4⟩, (big k hk n _ (List.getElem?_eq_getElem h4)).2 h3, rfl⟩
    rw [h1, List.map_map]
    refine List.Perm.trans (List.Perm.of_eq ?_) (h2.map fun θ => φ (k, θ))
    rw [List.map_map]
    exact List.map_congr_left fun i _ => (hφ k hk i _ (List.getElem?_eq_getElem i.2)).symm
  have hp : ((ss.flatMap E).filter fun a => decide (κ * P < f a)).Perm ((jumpList w ss J).map φ) := by
    rw [List.filter_flatMap]
    refine (List.Perm.flatMap_left ss perm).trans ?_
    rw [← List.map_flatMap]
    exact ((List.mergeSort_perm _ _).symm).map _
  have hsort : (jumpList w ss J).Pairwise fun a b => |G (w a.1) a.2| ≥ |G (w b.1) b.2| := by
    have h1 := List.pairwise_mergeSort (le := fun a b : ℕ × ℝ≥0 => decide (|G (w a.1) a.2| ≥ |G (w b.1) b.2|))
      (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; linarith)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) (ss.flatMap fun k => (J k).toList.map fun θ => (k, θ))
    exact h1.imp fun h => by simpa using h
  have hw : ((jumpList w ss J).map φ).Pairwise fun a b => a = b ∨ f a > f b := by
    rw [List.pairwise_map]
    refine hsort.imp_of_mem fun {a b} ha hb h3 => ?_
    obtain ⟨k1, θ1⟩ := a
    obtain ⟨k2, θ2⟩ := b
    obtain ⟨p1, q1⟩ := mem_jumpList.1 ha
    obtain ⟨p2, q2⟩ := mem_jumpList.1 hb
    by_cases hab : (k1, θ1) = (k2, θ2)
    · exact .inl (by rw [hab])
    · right
      have h4 := g2 k1 p1 θ1 q1 k2 p2 θ2 q2 hab
      obtain ⟨n1, a1, r1, rfl⟩ := at_ k1 p1 θ1 q1
      obtain ⟨n2, a2, r2, rfl⟩ := at_ k2 p2 θ2 q2
      rw [hφ k1 p1 n1 a1 r1, hφ k2 p2 n2 a2 r2]
      have s1 := abs_lt.1 (t3 k1 p1 n1 a1 r1)
      have s2 := abs_lt.1 (t3 k2 p2 n2 a2 r2)
      simp only at h3
      rw [abs_of_nonneg (by linarith)] at h4
      have : (f a2 : ℝ) / P < f a1 / P := by linarith
      exact_mod_cast (div_lt_div_iff_of_pos_right hP).1 this
  have h3 := P1693.rank_eq f (κ * P) hp hw (r := r) (by rw [List.length_map]; exact (List.getElem?_eq_some_iff.1 hr).1)
  rw [List.getElem?_map, hr, Option.map_some] at h3
  refine ⟨n0, a0, e1, e2, h3.trans (congrArg some ?_)⟩
  rw [← e2]; exact hφ k hk n0 a0 e1

end CriticalFK.P2124
