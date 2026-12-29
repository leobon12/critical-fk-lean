import CriticalFK.P2178Twin
import CriticalFK.P1996Move

/-! P2199: the names of `P2178` (chains of callers which swallow a slot) for the input `P1996.seenBy t z a v`: they are those of v, with all lengths divided by t, seen through w ↦ z + a w. Deterministic. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2199
open I01 P701 P2178
open P598 (nodeAt sideOf perimOf lifeOf signOf sourceOf kid core BornAt)
open P1996 (seenBy side_unit perim_unit life_unit born_seen core_seen node_unit time_back)

variable {t : ℝ} {z a : ℂ} {v : SurfaceInput}

theorem node_seen (b : S12.Address) : nodeAt (seenBy t z a v) b = (nodeAt v b).map (convertNode t) := node_unit t _ b

theorem node_back {b : S12.Address} {p : S12.PrimaryNode} (h : nodeAt (seenBy t z a v) b = some p) : ∃ q, nodeAt v b = some q ∧ p = convertNode t q := by
  rw [node_seen] at h
  obtain ⟨q, h1, h2⟩ := Option.map_eq_some_iff.1 h
  exact ⟨q, h1, h2.symm⟩

section
variable (ht : 0 < t)
include ht

theorem on_seen {p : S12.PrimaryNode} {x c : ℝ} {k : Fin 2} : OnSide (convertNode t p) (x / t) k (c / t) ↔ OnSide p x k c := by
  have hi : 0 < t⁻¹ := inv_pos.2 ht
  have e0 : x / t / perimOf (convertNode t p) = x / perimOf p := by rw [perim_unit ht]; field_simp
  have e1 : sourceOf (convertNode t p) = sourceOf p := rfl
  have e2 : sideOf (convertNode t p) 0 0 = t⁻¹ * sideOf p 0 0 := by rw [side_unit ht, mul_zero]
  unfold OnSide
  rw [e0, e1, e2, perim_unit ht]
  set f := Int.fract (x / perimOf p - sourceOf p)
  have e3 : f * (t⁻¹ * perimOf p) = t⁻¹ * (f * perimOf p) := by ring
  have e4 : c / t = t⁻¹ * c := by rw [div_eq_inv_mul]
  rw [e3, e4, mul_pos_iff_of_pos_left hi, mul_lt_mul_iff_right₀ hi, mul_lt_mul_iff_right₀ hi, mul_right_inj' hi.ne', ← mul_sub, mul_right_inj' hi.ne']

theorem rule_seen (g : Rule) (k : Fin 2) (q : S12.PrimaryNode) (e : ℝ) : g.at k (convertNode t q) (e / t) = g.at k q e / t := by
  unfold Rule.at
  rw [show signOf (convertNode t q) = signOf q from rfl, perim_unit ht]
  split_ifs
  · rfl
  · rw [sub_div, div_eq_inv_mul (perimOf q)]

theorem eaten_seen {b : S12.Address} {s : ℝ≥0} {k : Fin 2} {c : ℝ} {i : ℕ} {T : ℝ≥0} {e : ℝ} :
    Eaten (seenBy t z a v) b s k (c / t) i T (e / t) ↔ Eaten v b (t.toNNReal * s) k c i (t.toNNReal * T) e := by
  have hi : 0 < t⁻¹ := inv_pos.2 ht
  have hT : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.2 ht
  have key : ∀ p q : S12.PrimaryNode, ((∀ u, s ≤ u → u < T → sideOf (convertNode t p) k s - c / t < sideOf (convertNode t p) k u) ∧
      sideOf (convertNode t p) k T < sideOf (convertNode t p) k s - c / t ∧ sideOf (convertNode t p) k s - c / t < sideOf (convertNode t p) k T + perimOf (convertNode t q) ∧
      e / t = sideOf (convertNode t p) k T + perimOf (convertNode t q) - (sideOf (convertNode t p) k s - c / t)) ↔
      ((∀ u, t.toNNReal * s ≤ u → u < t.toNNReal * T → sideOf p k (t.toNNReal * s) - c < sideOf p k u) ∧
      sideOf p k (t.toNNReal * T) < sideOf p k (t.toNNReal * s) - c ∧ sideOf p k (t.toNNReal * s) - c < sideOf p k (t.toNNReal * T) + perimOf q ∧
      e = sideOf p k (t.toNNReal * T) + perimOf q - (sideOf p k (t.toNNReal * s) - c)) := fun p q => by
    simp only [side_unit ht, perim_unit ht, div_eq_inv_mul, ← mul_sub, ← mul_add, mul_lt_mul_iff_right₀ hi, mul_right_inj' hi.ne']
    refine and_congr_left fun _ => ⟨fun h u h1 h2 => ?_, fun h u h1 h2 => h _ (by gcongr) (by gcongr)⟩
    rw [← time_back ht u] at h1 h2 ⊢
    exact h _ (le_of_mul_le_mul_left h1 hT) (lt_of_mul_lt_mul_left h2 hT.le)
  constructor
  · rintro ⟨p, q, h1, h2, h3, h4, h5, h6⟩
    obtain ⟨p, m1, rfl⟩ := node_back h1
    obtain ⟨q, m2, rfl⟩ := node_back h2
    exact ⟨p, q, m1, m2, (born_seen ht _ _ _ _).1 h3, by gcongr, h5, (key p q).1 h6⟩
  · rintro ⟨p, q, h1, h2, h3, h4, h5, h6⟩
    exact ⟨convertNode t p, convertNode t q, by rw [node_seen, h1]; rfl, by rw [node_seen, h2]; rfl, (born_seen ht _ _ _ _).2 h3, lt_of_mul_lt_mul_left h4 hT.le, h5, (key p q).2 h6⟩

theorem falls_seen (g : Rule) (l : List ℕ) : ∀ {b : S12.Address} {s : ℝ≥0} {k : Fin 2} {c : ℝ},
    Falls g (seenBy t z a v) l b s k (c / t) ↔ Falls g v l b (t.toNNReal * s) k c := by
  have ht0 := ht.ne'
  induction l with
  | nil => exact Iff.rfl
  | cons i l ih =>
    intro b s k c
    constructor
    · rintro ⟨T, e, q, k', c', h1, h2, h3, h4⟩
      obtain ⟨q, m2, rfl⟩ := node_back h2
      obtain ⟨e, rfl⟩ : ∃ e', e = e' / t := ⟨e * t, by field_simp⟩
      obtain ⟨c', rfl⟩ : ∃ e', c' = e' / t := ⟨c' * t, by field_simp⟩
      rw [rule_seen ht] at h3
      exact ⟨_, e, q, k', c', (eaten_seen ht).1 h1, m2, (on_seen ht).1 h3, by simpa using ih.1 h4⟩
    · rintro ⟨T, e, q, k', c', h1, h2, h3, h4⟩
      rw [← time_back ht T] at h1
      exact ⟨_, e / t, convertNode t q, k', c' / t, (eaten_seen ht).2 h1, by rw [node_seen, h2]; rfl, by rw [rule_seen ht]; exact (on_seen ht).2 h3, ih.2 (by simpa using h4)⟩

theorem deep_seen (g : Rule) {b : S12.Address} {s : ℝ≥0} {k : Fin 2} {c : ℝ} : Deep g (seenBy t z a v) b s k (c / t) ↔ Deep g v b (t.toNNReal * s) k c := by
  unfold Deep; simp only [falls_seen ht]

variable (ha : a ≠ 0) (hd : Function.Injective v.2.1.1.1.2)
include ha hd

theorem loc_seen (g : Rule) {b : S12.Address} {s : ℝ≥0} {k : Fin 2} {c : ℝ} : Loc g (seenBy t z a v) b s k (c / t) = affineSphere z a ⁻¹' Loc g v b (t.toNNReal * s) k c := by
  ext w
  simp only [Loc, mem_ofPred_eq, mem_preimage, falls_seen ht, core_seen ha hd]

theorem named_seen (g : Rule) {b : S12.Address} {x : ℝ} {w : ST1.Sphere} : Named g (seenBy t z a v) b (x / t) w ↔ Named g v b x (affineSphere z a w) := by
  have ht0 := ht.ne'
  constructor
  · rintro ⟨p, k, c, h1, h2, h3, h4⟩
    obtain ⟨p, m1, rfl⟩ := node_back h1
    obtain ⟨c, rfl⟩ : ∃ e', c = e' / t := ⟨c * t, by field_simp⟩
    rw [loc_seen ht ha hd] at h4
    exact ⟨p, k, c, m1, (on_seen ht).1 h2, by simpa using (deep_seen ht g).1 h3, by simpa using h4⟩
  · rintro ⟨p, k, c, h1, h2, h3, h4⟩
    refine ⟨_, k, c / t, by rw [node_seen, h1]; rfl, (on_seen ht).2 h2, (deep_seen ht g).2 (by simpa using h3), ?_⟩
    rw [loc_seen ht ha hd]; simpa using h4

end
end CriticalFK.P2199
