import CriticalFK.P2181Rule
import CriticalFK.P2254Run
import CriticalFK.P2254Clear

/-! P2263, part 4, sequences only: if the common slots with a number b > 0 of the consumer are finitely many arcs over b, each empty or long (`AllLong`), then every limit of such slots is a
limit of common places (`Broad`). Among the slots at the distances θ P from the given one, θ small, two lie in one run of `Listed`; so this run is long. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2263
open P1647 P1645
open P2181 hiding Clear
open P2254 (Clear)

variable {P : ℕ → ℝ} {S T : ℕ → List (ℕ × ℕ)}

/-- The common slots (d, b) with b > 0 are finitely many arcs over b, each empty or long. -/
def AllLong (P : ℕ → ℝ) (S T : ℕ → List (ℕ × ℕ)) : Prop := ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧
  P2254.Runs (fun lo hi => Clear P fun j => hi j - lo j) τ fun j b d => 0 < b ∧ ∃ d' b' : ℕ, Hit (S j) (T j) d' b' ∧ (d' : ℤ) = d ∧ (b' : ℤ) = b

/-- One lower bound for the lengths of all arcs which are not empty. -/
theorem least_len (hP : Tendsto P atTop atTop) (L : List Tri) (hL : ∀ a ∈ L, Clear P fun j => a.2.1 j - a.1 j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ a ∈ L, a.1 j < a.2.1 j → δ * P j ≤ ((a.2.1 j - a.1 j : ℤ) : ℝ) := by
  induction L with
  | nil => exact ⟨1, one_pos, by simp⟩
  | cons a L ih =>
    obtain ⟨δ, h0, h1⟩ := ih fun b hb => hL b (List.mem_cons_of_mem _ hb)
    rcases (hL a List.mem_cons_self).len hP with h2 | ⟨δ', h3, h4⟩
    · refine ⟨δ, h0, ?_⟩
      filter_upwards [h1, h2] with j k1 k2 b hb hlt
      rcases List.mem_cons.1 hb with rfl | hb
      · omega
      · exact k1 b hb hlt
    · refine ⟨min δ δ', lt_min h0 h3, ?_⟩
      filter_upwards [h1, h4, hP.eventually_gt_atTop 0] with j k1 k2 k3 b hb hlt
      rcases List.mem_cons.1 hb with rfl | hb
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) k3.le).trans k2
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) k3.le).trans (k1 b hb hlt)

/-- Around a common slot there are many others, to one of the two sides. -/
theorem AllLong.near (hP : Tendsto P atTop atTop) (H : AllLong P S T) : ∃ (τ : ℤ) (δ : ℝ), (τ = 1 ∨ τ = -1) ∧ 0 < δ ∧ ∀ θ : ℝ, 0 < θ → θ < δ → ∀ᶠ j in atTop, ∀ d b : ℕ, Hit (S j) (T j) d b → 1 ≤ b →
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∃ d' b' : ℕ, Hit (S j) (T j) d' b' ∧ (d' : ℤ) = d + τ * (s * ⌊θ * P j⌋₊) ∧ (b' : ℤ) = b + s * ⌊θ * P j⌋₊ := by
  obtain ⟨τ, hτ, L, h1, h2⟩ := H
  obtain ⟨δ, h3, h4⟩ := least_len hP L h1
  refine ⟨τ, δ / 4, hτ, by positivity, fun θ h5 h6 => ?_⟩
  filter_upwards [h2, h4, hP.eventually_gt_atTop (2 / δ)] with j k3 k4 k7 d b k1 k2
  obtain ⟨a, ha, u1, u2, u3⟩ := (k3 b d).1 ⟨by exact_mod_cast k2, _, _, k1, rfl, rfl⟩
  have k5 := k4 a ha (by omega)
  have k8 : 2 < P j * δ := (div_lt_iff₀ h3).1 k7
  have hp : 0 < P j := (div_pos two_pos h3).trans k7
  have arc : ∀ f : ℤ, a.1 j ≤ f → f < a.2.1 j → ∃ d' b' : ℕ, Hit (S j) (T j) d' b' ∧ (d' : ℤ) = a.2.2 j + τ * f ∧ (b' : ℤ) = f := fun f v1 v2 =>
    ((k3 f _).2 ⟨a, ha, v1, v2, rfl⟩).2
  have hm : (⌊θ * P j⌋₊ : ℝ) ≤ θ * P j := Nat.floor_le (by positivity)
  have hw : 2 * (⌊θ * P j⌋₊ : ℤ) < a.2.1 j - a.1 j := by
    have : 2 * (⌊θ * P j⌋₊ : ℝ) < ((a.2.1 j - a.1 j : ℤ) : ℝ) := by nlinarith
    exact_mod_cast this
  by_cases h7 : (b : ℤ) + ⌊θ * P j⌋₊ < a.2.1 j
  · obtain ⟨d', b', v1, v2, v3⟩ := arc (b + ⌊θ * P j⌋₊) (by omega) h7
    exact ⟨1, .inl rfl, d', b', v1, by rw [v2, u3]; ring, by rw [v3]; ring⟩
  · obtain ⟨d', b', v1, v2, v3⟩ := arc (b - ⌊θ * P j⌋₊) (by omega) (by omega)
    exact ⟨-1, .inr rfl, d', b', v1, by rw [v2, u3]; ring, by rw [v3]; ring⟩

theorem nat_lim (hP : Tendsto P atTop atTop) {y : ℕ → ℤ} {a : ℝ} (h : Tendsto (fun j => (y j : ℝ) / P j) atTop (𝓝 a)) (h0 : ∃ᶠ j in atTop, 0 ≤ y j) :
    Tendsto (fun j => ((y j).toNat : ℝ) / P j) atTop (𝓝 a) := by
  have h1 : 0 ≤ a := le_often (tendsto_const_nhds (x := (0:ℝ))) h ((h0.and_eventually (hP.eventually_gt_atTop 0)).mono fun j ⟨a, b⟩ => div_nonneg (by exact_mod_cast a) b.le)
  have h2 := h.max (tendsto_const_nhds (x := (0:ℝ)))
  rw [max_eq_left h1] at h2
  refine h2.congr' ((hP.eventually_gt_atTop 0).mono fun j hj => ?_)
  have h3 : (((y j).toNat : ℤ) : ℝ) = max (y j : ℝ) 0 := by rw [Int.toNat_eq_max]; push_cast; rfl
  rw [Int.cast_natCast] at h3
  dsimp only; rw [h3, ← max_div_div_right hj.le, zero_div]

/-- **Long arcs give `Broad`.** -/
theorem broad_of (hP : Tendsto P atTop atTop) (hR : Runs P S T) (hF : Full P S) (H : AllLong P S T) : Broad P S T := by
  intro d c φ v hfr hd hc ε hε
  obtain ⟨σ, N, lo, hi, k, l, r, o, R⟩ := runs_listed hP hR
  obtain ⟨τ, δ, hτ, hδ, hn⟩ := H.near hP
  have key : ∀ θ : Ioo (0:ℝ) (min δ ε), ∃ q : Bool × Fin N, let s : ℤ := if q.1 then 1 else -1
      l q.2 ≤ φ + τ * (s * θ) ∧ φ + τ * (s * θ) ≤ r q.2 ∧ v + s * θ = o q.2 + sg σ * (φ + τ * (s * θ)) := by
    rintro ⟨θ, h1, h2⟩
    have h3 := hn θ h1 (h2.trans_le (min_le_left _ _))
    have h4 : ∃ᶠ j in atTop, ∃ q : Bool × Fin N, ∃ d' b' : ℕ, (d' : ℤ) = d j + τ * ((if q.1 then 1 else -1) * ⌊θ * P j⌋₊) ∧ (b' : ℤ) = c j + (if q.1 then 1 else -1) * ⌊θ * P j⌋₊ ∧
        lo q.2 j ≤ d' ∧ (d' : ℤ) < hi q.2 j ∧ (b' : ℤ) = k q.2 j + sg σ * d' := by
      refine (hfr.and_eventually (h3.and R.hit)).mono fun j ⟨⟨a1, a2⟩, a3, a4⟩ => ?_
      obtain ⟨s, hs, d', b', a5, a6, a7⟩ := a3 _ _ a1 a2
      obtain ⟨i, a8, a9, a10⟩ := (a4 d' b').1 a5
      rcases hs with rfl | rfl
      · exact ⟨(true, i), d', b', by simpa using a6, by simpa using a7, a8, a9, a10⟩
      · exact ⟨(false, i), d', b', by simpa using a6, by simpa using a7, a8, a9, a10⟩
    obtain ⟨q, h5⟩ := Filter.frequently_exists.1 h4
    refine ⟨q, ?_⟩
    intro s
    have hm : Tendsto (fun j => (⌊θ * P j⌋₊ : ℝ) / P j) atTop (𝓝 θ) := (tendsto_nat_floor_mul_div_atTop h1.le).comp hP
    have l1 : Tendsto (fun j => ((d j + τ * (s * ⌊θ * P j⌋₊) : ℤ) : ℝ) / P j) atTop (𝓝 (φ + τ * (s * θ))) :=
      (hd.add ((hm.const_mul (s : ℝ)).const_mul (τ : ℝ))).congr fun j => by push_cast; ring
    have l2 : Tendsto (fun j => ((c j + s * ⌊θ * P j⌋₊ : ℤ) : ℝ) / P j) atTop (𝓝 (v + s * θ)) :=
      (hc.add (hm.const_mul (s : ℝ))).congr fun j => by push_cast; ring
    exact R.often hP (d := fun j => (d j + τ * (s * ⌊θ * P j⌋₊) : ℤ).toNat) (b := fun j => (c j + s * ⌊θ * P j⌋₊ : ℤ).toNat)
      (nat_lim hP l1 (h5.mono fun j ⟨d', b', a1, _⟩ => by rw [← a1]; positivity))
      (nat_lim hP l2 (h5.mono fun j ⟨d', b', _, a1, _⟩ => by rw [← a1]; positivity))
      (h5.mono fun j ⟨d', b', a1, a2, a3, a4, a5⟩ => by
        have e1 : (d j + τ * (s * ⌊θ * P j⌋₊) : ℤ) = d' := a1.symm
        have e2 : (c j + s * ⌊θ * P j⌋₊ : ℤ) = b' := a2.symm
        simp only [e1, e2, Int.toNat_natCast]
        exact ⟨a3, a4, a5⟩)
  choose g hg using key
  have hpos : (0:ℝ) < min δ ε := lt_min hδ hε
  have : Infinite (Ioo (0:ℝ) (min δ ε)) := (Ioo_infinite hpos).to_subtype
  obtain ⟨⟨θ, t1, t2⟩, ⟨θ', t3, t4⟩, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite g
  have a1 := hg ⟨θ, t1, t2⟩
  have a2 := hg ⟨θ', t3, t4⟩
  rw [← he] at a2
  generalize g ⟨θ, t1, t2⟩ = q at a1 a2
  have hne : θ ≠ θ' := fun h => hne (Subtype.ext h)
  have t2 : θ < ε := t2.trans_le (min_le_right _ _)
  have t4 : θ' < ε := t4.trans_le (min_le_right _ _)
  dsimp only at a1 a2
  have hs : ((if q.1 then 1 else -1 : ℤ) : ℝ) = 1 ∨ ((if q.1 then 1 else -1 : ℤ) : ℝ) = -1 := by cases q.1 <;> simp
  have hτ' : (τ : ℝ) = 1 ∨ (τ : ℝ) = -1 := by rcases hτ with rfl | rfl <;> simp
  generalize ((if q.1 then 1 else -1 : ℤ) : ℝ) = s at a1 a2 hs
  refine ⟨σ, o q.2, φ + τ * (s * ((θ + θ') / 2)), R.com hP hF (i := q.2) ?_ ?_, ?_, ?_⟩
  · rcases lt_or_gt_of_ne hne with h | h <;> rcases hs with rfl | rfl <;> rcases hτ' with h' | h' <;> rw [h'] at a1 a2 ⊢ <;> linarith [a1.1, a2.1]
  · rcases lt_or_gt_of_ne hne with h | h <;> rcases hs with rfl | rfl <;> rcases hτ' with h' | h' <;> rw [h'] at a1 a2 ⊢ <;> linarith [a1.2.1, a2.2.1]
  · rw [abs_lt]; rcases hs with rfl | rfl <;> rcases hτ' with h' | h' <;> rw [h'] <;> constructor <;> linarith
  · have e : o q.2 + sg σ * (φ + τ * (s * ((θ + θ') / 2))) - v = s * ((θ + θ') / 2) := by linarith [a1.2.2, a2.2.2]
    rw [e, abs_lt]; rcases hs with rfl | rfl <;> constructor <;> linarith

end CriticalFK.P2263
#print axioms CriticalFK.P2263.broad_of
