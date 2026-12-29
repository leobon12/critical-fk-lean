import CriticalFK.P1996Defs
import CriticalFK.P597Units

/-! P1996: spans, remaining cells and ranks of the input `inUnit t (reframe z a v)`: they are those of v, in the unit t, seen through w ↦ z + a w. Deterministic. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1996
open I01 P701 P1621 P1622 P598 P1998

/-- The input v in the unit t, its chart seen through the similarity. -/
abbrev seenBy (t : ℝ) (z a : ℂ) (v : SurfaceInput) : SurfaceInput := inUnit t (reframe z a v)

theorem core_unit (g : ReadChart) (t : ℝ) (v : SurfaceInput) (b : S12.Address) : core g (inUnit t v) b = core g v b := by
  have h (e : S12.Address) : (nodeAt (inUnit t v) e).isSome = (nodeAt v e).isSome := by
    unfold nodeAt inUnit convertTree
    dsimp only
    cases v.1 e <;> rfl
  unfold core
  simp only [h]
  rfl

theorem node_unit (t : ℝ) (v : SurfaceInput) (b : S12.Address) : nodeAt (inUnit t v) b = (nodeAt v b).map (convertNode t) := by
  unfold nodeAt inUnit convertTree
  dsimp only
  cases v.1 b <;> rfl

section
variable {t : ℝ} (ht : 0 < t)
include ht

theorem side_unit (p : S12.PrimaryNode) (k : Fin 2) (s : ℝ≥0) : sideOf (convertNode t p) k s = t⁻¹ * sideOf p k (t.toNNReal * s) := by
  show (convertPath t p.2.2.2.2.2.2.1) s k = _
  rw [P597.convertPath_apply _ ht]
  rfl

theorem perim_unit (p : S12.PrimaryNode) : perimOf (convertNode t p) = t⁻¹ * perimOf p := by
  unfold perimOf
  rw [side_unit ht, side_unit ht, mul_zero, mul_add]

theorem life_unit (p : S12.PrimaryNode) (s : ℝ≥0) : (s : ℝ≥0∞) < lifeOf (convertNode t p) ↔ ((t.toNNReal * s : ℝ≥0) : ℝ≥0∞) < lifeOf p := by
  show (s : ℝ≥0∞) < lifeOf p / ENNReal.ofReal t ↔ _
  rw [ENNReal.lt_div_iff_mul_lt (.inl (by simpa using ht)) (.inl ENNReal.ofReal_ne_top), ENNReal.coe_mul, mul_comm]
  rfl

theorem born_unit (v : SurfaceInput) (a : S12.Address) (i : ℕ) (k : Fin 2) (τ : ℝ≥0) : BornAt (inUnit t v) a i k τ ↔ BornAt v a i k (t.toNNReal * τ) := by
  have hT : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.2 ht
  have hi : (0 : ℝ) < t⁻¹ := inv_pos.2 ht
  have lim (p c : S12.PrimaryNode) : (Tendsto (sideOf (convertNode t p) k) (𝓝[<] τ) (𝓝 (sideOf (convertNode t p) k τ + if (convertNode t c).2.1 = true then -perimOf (convertNode t c) else perimOf (convertNode t c)))) ↔
      Tendsto (sideOf p k) (𝓝[<] (t.toNNReal * τ)) (𝓝 (sideOf p k (t.toNNReal * τ) + if c.2.1 = true then -perimOf c else perimOf c)) := by
    have e1 : sideOf (convertNode t p) k = fun s => t⁻¹ * sideOf p k (t.toNNReal * s) := funext fun s => side_unit ht p k s
    have e2 : (sideOf (convertNode t p) k τ + if (convertNode t c).2.1 = true then -perimOf (convertNode t c) else perimOf (convertNode t c)) =
        t⁻¹ * (sideOf p k (t.toNNReal * τ) + if c.2.1 = true then -perimOf c else perimOf c) := by
      rw [side_unit ht, perim_unit ht]
      show _ + (if c.2.1 = true then _ else _) = _
      split_ifs <;> ring
    rw [e2, e1]
    have hm : map (fun s : ℝ≥0 => t.toNNReal * s) (𝓝[<] τ) = 𝓝[<] (t.toNNReal * τ) := by
      let φ : ℝ≥0 ≃o ℝ≥0 := OrderIso.mulLeft₀ _ hT
      have h1 : map φ (𝓝[<] τ) = 𝓝[φ '' Iio τ] (φ τ) := φ.toHomeomorph.isEmbedding.map_nhdsWithin_eq _ _
      rw [φ.image_Iio] at h1
      exact h1
    constructor
    · intro h
      have h2 := h.const_mul t
      simp only [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at h2
      rw [← hm]; exact tendsto_map'_iff.2 h2
    · intro h
      rw [← hm] at h
      exact (tendsto_map'_iff.1 h).const_mul t⁻¹
  constructor
  · rintro ⟨p, c, h1, h2, h3, h4, h5, h6⟩
    rw [node_unit] at h1 h2
    obtain ⟨p₀, e1, rfl⟩ := Option.map_eq_some_iff.1 h1
    obtain ⟨c₀, e2, rfl⟩ := Option.map_eq_some_iff.1 h2
    refine ⟨p₀, c₀, e1, e2, ?_, mul_pos hT h4, (life_unit ht _ _).1 h5, (lim _ _).1 h6⟩
    rw [perim_unit ht] at h3
    exact pos_of_mul_pos_right h3 hi.le
  · rintro ⟨p, c, h1, h2, h3, h4, h5, h6⟩
    refine ⟨_, _, by rw [node_unit, h1]; rfl, by rw [node_unit, h2]; rfl, ?_, pos_of_mul_pos_right h4 hT.le, (life_unit ht _ _).2 h5, (lim _ _).2 h6⟩
    rw [perim_unit ht]; exact mul_pos hi h3

/-- Times: every time of the old clock is T times one of the new clock. -/
theorem time_back (s : ℝ≥0) : t.toNNReal * (t.toNNReal⁻¹ * s) = s :=
  mul_inv_cancel_left₀ (Real.toNNReal_pos.2 ht).ne' s

variable {z a : ℂ} (ha : a ≠ 0) {v : SurfaceInput} (hd : Function.Injective v.2.1.1.1.2)
include ha hd

omit ht in
theorem core_seen (b : S12.Address) : core .marks (seenBy t z a v) b = affineSphere z a ⁻¹' core .marks v b := by
  rw [core_unit, P1991.core_reframe ha hd]

omit ha hd in
theorem born_seen (b : S12.Address) (i : ℕ) (k : Fin 2) (τ : ℝ≥0) : BornAt (seenBy t z a v) b i k τ ↔ BornAt v b i k (t.toNNReal * τ) :=
  (born_unit ht _ _ _ _ _).trans (P1991.born_reframe _ _ _ _ _ _ _)

omit ht in
theorem closure_seen (S : Set ℕ) (b : S12.Address) : closure (⋃ i ∈ S, core .marks (seenBy t z a v) (kid b i)) = affineSphere z a ⁻¹' closure (⋃ i ∈ S, core .marks v (kid b i)) := by
  simp only [core_seen ha hd]
  rw [← P1991.move_coe ha]
  simp only [Homeomorph.preimage_closure, preimage_iUnion]

theorem span_seen (b : S12.Address) (s r : ℝ≥0) : span (seenBy t z a v) b s r = affineSphere z a ⁻¹' span v b (t.toNNReal * s) (t.toNNReal * r) := by
  have hT : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.2 ht
  unfold span
  rw [closure_seen ha hd]
  have e : {i | ∃ k τ, BornAt (seenBy t z a v) b i k τ ∧ s < τ ∧ τ < r} = {i | ∃ k τ, BornAt v b i k τ ∧ t.toNNReal * s < τ ∧ τ < t.toNNReal * r} := ?_
  · rw [e]
  ext i
  simp only [born_seen ht, mem_ofPred_eq]
  constructor
  · rintro ⟨k, τ, h1, h2, h3⟩
    exact ⟨k, _, h1, mul_lt_mul_of_pos_left h2 hT, mul_lt_mul_of_pos_left h3 hT⟩
  · rintro ⟨k, τ, h1, h2, h3⟩
    rw [← time_back ht τ] at h1 h2 h3
    exact ⟨k, _, h1, lt_of_mul_lt_mul_left h2 hT.le, lt_of_mul_lt_mul_left h3 hT.le⟩

theorem rest_seen (b : S12.Address) (s : ℝ≥0) : rest .marks (seenBy t z a v) b s = affineSphere z a ⁻¹' rest .marks v b (t.toNNReal * s) := by
  have hT : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.2 ht
  unfold rest
  rw [closure_seen ha hd]
  have e : {i | ∃ k τ, BornAt (seenBy t z a v) b i k τ ∧ s < τ} = {i | ∃ k τ, BornAt v b i k τ ∧ t.toNNReal * s < τ} := ?_
  · rw [e]
  ext i
  simp only [born_seen ht, mem_ofPred_eq]
  constructor
  · rintro ⟨k, τ, h1, h2⟩
    exact ⟨k, _, h1, mul_lt_mul_of_pos_left h2 hT⟩
  · rintro ⟨k, τ, h1, h2⟩
    rw [← time_back ht τ] at h1 h2
    exact ⟨k, _, h1, lt_of_mul_lt_mul_left h2 hT.le⟩

omit ht hd in
/-- The window of x, seen through the similarity, is the window of y. -/
theorem window_seen (W : Window) : affineSphere z a ⁻¹' (pt '' points (seen z a W)) = pt '' points W := by
  have key (w : ℂ) : z + a * w ∈ points (seen z a W) ↔ w ∈ points W := by
    show a⁻¹ * (z + a * w - z) ∈ (W : Set ℂ) ↔ w ∈ (W : Set ℂ)
    rw [add_sub_cancel_left, inv_mul_cancel_left₀ ha]
  ext p
  induction p using OnePoint.rec with
  | infty =>
    constructor
    · rintro ⟨w, _, h⟩; exact absurd h (OnePoint.coe_ne_infty w)
    · rintro ⟨w, _, h⟩; exact absurd h (OnePoint.coe_ne_infty w)
  | coe w =>
    constructor
    · rintro ⟨u, h1, h2⟩
      have h2 : u = z + a * w := OnePoint.coe_injective h2
      exact ⟨w, (key w).1 (h2 ▸ h1), rfl⟩
    · rintro ⟨u, h1, h2⟩
      have h2 : u = w := OnePoint.coe_injective h2
      exact ⟨z + a * w, (key w).2 (h2 ▸ h1), rfl⟩

end
end CriticalFK.P1996
