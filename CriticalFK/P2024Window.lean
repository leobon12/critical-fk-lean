import CriticalFK.P2024Defs

/-! P2024, part 2 (deterministic): the children which a caller cuts off between two times form a `Thread`. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2024
open I01 P598

variable {v : SurfaceInput} {a : S12.Address} {Z : ℝ≥0} {c : ℝ≥0 → ST1.Sphere} {own : Set ℕ} {m : ℕ → ℕ} {τ : ℕ → ℝ≥0} {σ : ℕ → Fin 2} {s ζ : ℝ≥0}

/-- Sign and direction of an address. -/
def Pos (v : SurfaceInput) (d : S12.Address) : Prop := ∃ p, nodeAt v d = some p ∧ p.2.1 = true
def Up (v : SurfaceInput) (d : S12.Address) : Prop := ∃ p, nodeAt v d = some p ∧ p.2.2.1 = true

theorem born_kid {i : ℕ} {k : Fin 2} {u : ℝ≥0} (h : BornAt v a i k u) : ∃ p, nodeAt v (kid a i) = some p ∧ 0 < perimOf p := by
  obtain ⟨-, p, -, h1, h2, -⟩ := h; exact ⟨p, h1, h2⟩

theorem neg_of {d : S12.Address} {p} (h : nodeAt v d = some p) (hn : ¬ Pos v d) : p.2.1 = false :=
  Bool.eq_false_iff.2 fun h1 => hn ⟨p, h, h1⟩

/-- The small children fix the piece of the curve. -/
theorem window_curve (W : Walk v a Z c) (h0 : 0 < ζ) (hZ : s + ζ ≤ Z) (hm : InjOn m own) (hb : ∀ k ∈ own, BornAt v a (m k) (σ k) (s + τ k)) (hin : ∀ k ∈ own, 0 < τ k ∧ τ k < ζ)
    (hall : ∀ j k' u, BornAt v a j k' u → s < u → u < s + ζ → ∃ k ∈ own, m k = j) :
    c '' Icc s (s + ζ) = {z | ∀ F : Finset ℕ, z ∈ closure (⋃ k ∈ {k | k ∈ own ∧ k ∉ F}, core .marks v (kid a (m k)))} := by
  rw [← W.curve s (s + ζ) (lt_add_of_pos_right _ h0) hZ]
  apply Subset.antisymm
  · intro z hz F
    have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ k ∈ F, k ∈ own → ∀ p, nodeAt v (kid a (m k)) = some p → ε ≤ perimOf p := by
      refine (eventually_all_finset F).2 fun k _ => ?_
      by_cases hk : k ∈ own
      · obtain ⟨p, h2, h3⟩ := born_kid (hb k hk)
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h3)] with ε h4 _ p' hp'
        cases Option.some.inj (h2.symm.trans hp'); exact le_of_lt h4
      · exact .of_forall fun _ h => absurd h hk
    obtain ⟨ε, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    refine closure_mono (iUnion₂_subset ?_) (mem_iInter₂.1 hz ε h3)
    rintro i ⟨k', u, p, g1, g2, g3, g4, g5⟩
    obtain ⟨k, hk, rfl⟩ := hall i k' u g1 g2 g3
    exact subset_iUnion₂ (s := fun k (_ : k ∈ {k | k ∈ own ∧ k ∉ F}) => core .marks v (kid a (m k))) k ⟨hk, fun hF => (h2 k hF hk p g4).not_gt g5⟩
  · intro z hz
    refine mem_iInter₂.2 fun ε hε => ?_
    have hf : {k | k ∈ own ∧ ∃ p, nodeAt v (kid a (m k)) = some p ∧ ε ≤ perimOf p}.Finite :=
      Set.Finite.of_finite_image ((W.few ε hε).subset (by rintro _ ⟨k, ⟨-, h⟩, rfl⟩; exact h)) fun k hk l hl e => hm hk.1 hl.1 e
    refine closure_mono (iUnion₂_subset ?_) (hz hf.toFinset)
    rintro k ⟨hk, hF⟩
    obtain ⟨p, h2, h3⟩ := born_kid (hb k hk)
    refine subset_iUnion₂ (s := fun i (_ : i ∈ {i | ∃ k τ c, BornAt v a i k τ ∧ s < τ ∧ τ < s + ζ ∧ nodeAt v (kid a i) = some c ∧ perimOf c < ε}) => core .marks v (kid a i)) (m k)
      ⟨σ k, s + τ k, p, hb k hk, lt_add_of_pos_right _ (hin k hk).1, add_lt_add_right (hin k hk).2 s, h2, not_le.1 fun h => hF (hf.mem_toFinset.2 ⟨hk, p, h2, h⟩)⟩

/-- **The thread of a window.** -/
theorem thread_of (W : Walk v a Z c) (h0 : 0 < ζ) (hZ : s + ζ ≤ Z) (hm : InjOn m own) (hb : ∀ k ∈ own, BornAt v a (m k) (σ k) (s + τ k)) (hin : ∀ k ∈ own, 0 < τ k ∧ τ k < ζ)
    (hall : ∀ j k' u, BornAt v a j k' u → s < u → u < s + ζ → ∃ k ∈ own, m k = j) :
    Thread c s (s + ζ) own (fun k => core .marks v (kid a (m k))) (fun k => Pos v (kid a (m k))) (fun k => Up v (kid a (m k))) (fun k => s + τ k) σ := by
  have hsub : Icc s (s + ζ) ⊆ Icc 0 Z := Icc_subset_Icc zero_le hZ
  have hT : ∀ k ∈ own, s + τ k ∈ Icc s (s + ζ) := fun k hk => ⟨le_self_add, by have := (hin k hk).2; gcongr⟩
  refine ⟨lt_add_of_pos_right _ h0, W.cont.mono hsub, W.inj.mono hsub, fun k hk => ⟨lt_add_of_pos_right _ (hin k hk).1, add_lt_add_right (hin k hk).2 s⟩,
    window_curve W h0 hZ hm hb hin hall, fun k hk => W.touch _ _ _ (hb k hk), fun k hk ⟨p, h1, h2⟩ u hu => W.before _ _ _ p (hb k hk) h1 h2 u (hu.2.trans hZ), fun k hk hn u hu => ?_, fun k hk ⟨p, h1, h2⟩ => ?_,
    fun k hk l hl hkl => ?_, fun k hk hn => ?_⟩
  · obtain ⟨p, h1, -⟩ := born_kid (hb k hk)
    exact W.after _ _ _ p (hb k hk) h1 (neg_of h1 hn) u (hu.2.trans hZ)
  · rw [W.turn _ _ _ p (hb k hk) h1 h2]
    exact ⟨fun h => ⟨p, h1, h⟩, fun ⟨p', h3, h4⟩ => by cases Option.some.inj (h1.symm.trans h3); exact h4⟩
  · refine (W.apart _ _ _ _ _ _ (hb k hk) (hb l hl) hkl).trans ?_
    rintro z (rfl | rfl)
    exacts [mem_image_of_mem _ (hT k hk), mem_image_of_mem _ (hT l hl)]
  · obtain ⟨p, h1, -⟩ := born_kid (hb k hk)
    obtain ⟨i, u, p', g1, g2, g3, g4, g5, g6⟩ := W.near _ _ _ p (hb k hk) h1 (neg_of h1 hn) s (lt_add_of_pos_right _ (hin k hk).1)
    obtain ⟨l, hl, rfl⟩ := hall i _ u g1 g4 (g5.trans (add_lt_add_right (hin k hk).2 s))
    exact ⟨l, hl, ⟨p', g2, g3⟩, (W.once _ _ _ _ _ (hb l hl) g1).1, fun h => g6 (h.trans (image_mono hsub))⟩

end CriticalFK.P2024
