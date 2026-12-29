import CriticalFK.P1178Plan
import CriticalFK.P1311Fan

/-! P1379: the perimeter of a fixed child is the size of exactly one jump of the limit path of its parent.
The central sign is not known to converge: it is made constant along a subsequence, which is enough to read path and
lifetime of the limit node. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1379
open S48 S07 I01 P1178
open P660 (oneData)

/-- The scalar jump of the scaled path at the time of a jump of the path. -/
theorem jump_at {v : CornerPath} (hv : CornerRegular v) {L : ℝ} (hL : 0 < L) {τ : ℝ≥0} {b : Side} {n : ℕ}
    (hn : jumpEnumeration v n = some (Real.toNNReal L⁻¹ * τ, b)) :
    |P1153.G (P661.limPath v L) τ| = L * jumpSize v n := by
  set c : ℝ≥0 := Real.toNNReal L⁻¹ with hc
  have hc0 : 0 < c := Real.toNNReal_pos.2 (inv_pos.2 hL)
  have hb : IsJump v (c * τ, b) := ((P142.isJumpEnumeration.2 v).1 _).2 ⟨n, hn⟩
  have ht : ∀ t, P1153.tot (P661.limPath v L) t = L * sidePath v .left (c * t) + L * sidePath v .right (c * t) := fun t => by
    unfold P1153.tot; rw [P661.limPath_apply]; rfl
  have hτ : 0 < τ := pos_of_mul_pos_right (a := c) hb.1 zero_le
  have : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hτ⟩
  have hm : Tendsto (fun t : ℝ≥0 => c * t) (𝓝[<] τ) (𝓝[<] (c * τ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun t : ℝ≥0 => c * t := by fun_prop
      exact (this.tendsto τ).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using mul_lt_mul_of_pos_left ht hc0
  have hs : ∀ a, Tendsto (fun t => sidePath v a (c * t)) (𝓝[<] τ) (𝓝 (sideLeft v a (c * τ))) := fun a =>
    ((P142.cadlag_side v a).tendsto_nhdsLT_leftLim _).comp hm
  have h1 : Tendsto (P1153.tot (P661.limPath v L)) (𝓝[<] τ)
      (𝓝 (L * sideLeft v .left (c * τ) + L * sideLeft v .right (c * τ))) :=
    (((hs .left).const_mul L).add ((hs .right).const_mul L)).congr fun t => (ht t).symm
  have h2 : P1153.G (P661.limPath v L) τ = L * (sideJump v .left (c * τ) + sideJump v .right (c * τ)) := by
    unfold P1153.G
    rw [tendsto_nhds_unique (P1153.tot_left _ τ) h1, ht]
    unfold sideJump; ring
  have h3 : |sideJump v .left (c * τ) + sideJump v .right (c * τ)| = jumpSize v n := by
    unfold jumpSize
    rw [hn]
    dsimp only
    have h4 := hv.2.2.2.2.2.2 (c * τ)
    have h5 := hb.2.2
    cases b
    · rw [h4.resolve_left h5, add_zero]
    · rw [h4.resolve_right h5, zero_add]
  rw [h2, abs_mul, abs_of_pos hL, h3]

/-- A nonzero scalar jump of the scaled path is a jump of the path. -/
theorem jump_of_ne {v : CornerPath} (hv : CornerRegular v) {L : ℝ} {τ : ℝ≥0}
    (h : P1153.G (P661.limPath v L) τ ≠ 0) :
    ∃ n b, jumpEnumeration v n = some (Real.toNNReal L⁻¹ * τ, b) := by
  by_cases hJ : ∃ b, IsJump v (Real.toNNReal L⁻¹ * τ, b)
  · obtain ⟨b, hb⟩ := hJ
    obtain ⟨n, hn⟩ := ((P142.isJumpEnumeration.2 v).1 _).1 hb
    exact ⟨n, b, hn⟩
  · refine absurd ?_ h
    have h1 : ContinuousAt (fun t => P661.limPath v L t) τ := P661.limPath_cont hv fun a ha => hJ ⟨a, ha⟩
    have h0 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) => u 0 + u 1) := by fun_prop
    have h2 : ContinuousAt (P1153.tot (P661.limPath v L)) τ := h0.continuousAt.comp h1
    rcases eq_or_ne τ 0 with rfl | hτ
    · exact P1153.G_zero _
    have : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 hτ⟩
    unfold P1153.G
    rw [tendsto_nhds_unique (P1153.tot_left _ τ) (h2.tendsto.mono_left nhdsWithin_le_nhds), sub_self]

/-- **One jump of the scaled path**, at a positive time before the end; no other time has a jump of this size. -/
theorem isolated {v : CornerPath} (hv : CornerRegular v) (hR : v ∈ P660.RankSet) {L : ℝ} (hL : 0 < L) (i : ℕ) :
    0 < L * jumpSize v (bySize v i) ∧ ∃ τ : ℝ≥0, 0 < τ ∧ (τ : ℝ) < L * v.1.toReal ∧
      |P1153.G (P661.limPath v L) τ| = L * jumpSize v (bySize v i) ∧
      ∀ σ, |P1153.G (P661.limPath v L) σ| = L * jumpSize v (bySize v i) → σ = τ := by
  have hs := (P910.bySize_rank hv.2.1 hR i).1
  have hm : 0 < L * jumpSize v (bySize v i) := mul_pos hL (P660.jump_pos hs)
  obtain ⟨⟨t, b⟩, hj⟩ := Option.isSome_iff_exists.1 hs
  have hJ : IsJump v (t, b) := ((P142.isJumpEnumeration.2 v).1 _).2 ⟨_, hj⟩
  have hc0 : 0 < Real.toNNReal L⁻¹ := Real.toNNReal_pos.2 (inv_pos.2 hL)
  have hcL : Real.toNNReal L⁻¹ * Real.toNNReal L = 1 := by
    rw [← Real.toNNReal_mul (inv_pos.2 hL).le, inv_mul_cancel₀ hL.ne', Real.toNNReal_one]
  have ht : Real.toNNReal L⁻¹ * (Real.toNNReal L * t) = t := by rw [← mul_assoc, hcL, one_mul]
  refine ⟨hm, Real.toNNReal L * t, mul_pos (Real.toNNReal_pos.2 hL) hJ.1, ?_, jump_at hv hL (b := b) (by rw [ht]; exact hj),
    fun σ hσ => ?_⟩
  · rw [NNReal.coe_mul, Real.coe_toNNReal _ hL.le]
    refine mul_lt_mul_of_pos_left ?_ hL
    have h1 := (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hv.2.1.ne).2 hJ.2.1
    simpa using h1
  · obtain ⟨n, b', hn⟩ := jump_of_ne hv (L := L) (τ := σ) fun h => by rw [h, abs_zero] at hσ; exact hm.ne hσ
    have h1 := (jump_at hv hL hn).symm.trans hσ
    have h2 := hR.1 n _ (by rw [hn]; rfl) hs (mul_left_cancel₀ hL.ne' h1)
    rw [h2, hj] at hn
    have h3 : t = Real.toNNReal L⁻¹ * σ := congrArg Prod.fst (Option.some.inj hn)
    refine mul_left_cancel₀ hc0.ne' ?_
    rw [ht, h3]

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

theorem size_append (Φ : FanSpace T Z) (z : Z) (i : ℕ) : ∀ a b, Φ.sizeFrom z b (a ++ [i]) =
    Φ.sizeFrom z b a * jumpSize (Φ.path z (b ++ a)) (bySize (Φ.path z (b ++ a)) i)
  | [], b => by simp [FanSpace.sizeFrom]
  | k :: a, b => by
    rw [List.cons_append, FanSpace.sizeFrom, FanSpace.sizeFrom, size_append Φ z i a (b ++ [k]), mul_assoc]
    simp only [List.append_assoc, List.singleton_append]

/-- An address with a child which is not the red root, read on its side. -/
theorem address_split (a : List ℕ) (i : ℕ) (h : a ++ [i] ≠ [0]) :
    ∃ s b k, sideAddress s b = a ∧ sideAddress s (b ++ [k]) = a ++ [i] := by
  match a, i with
  | [], 0 => exact absurd rfl h
  | [], k + 1 => exact ⟨false, [], k, rfl, rfl⟩
  | 0 :: a, i => exact ⟨true, a, i, rfl, rfl⟩
  | (l + 1) :: a, i => exact ⟨false, l :: a, i, rfl, rfl⟩

/-- **The limit node** is the node of the fan, with some value of the direction. -/
theorem node_eq {Φ : FanSpace T Z} (h0 : Φ.start = none) {P x q e H L} (hS : P660.Seen Φ P x q e H L)
    (hq : RegularPair Φ q) (s : Bool) (a : List ℕ) :
    ∃ n d, L.tree (sideAddress s a) = .inr (P661.nodeLim Φ n q.1 d (q.2 s) a) := by
  obtain ⟨-, hP, hr, -, hp, hL, -⟩ := hS
  obtain ⟨hg, hgs, -⟩ := hq s
  have hc : ∀ᶠ j in atTop, ∃ c, finiteCaller (x j) (sideAddress s a) = some c := (hp 1 one_pos).2 s a |>.mono
    fun j ⟨c, h, _⟩ => ⟨c, h⟩
  -- a direction which is taken infinitely often
  obtain ⟨d, hd⟩ : ∃ d : Bool, ∃ᶠ j in atTop, ∃ c, finiteCaller (x j) (sideAddress s a) = some c ∧
      callerDirection (x j).2.1 c = d := by
    by_contra hn
    push Not at hn
    have h1 := hn true
    have h2 := hn false
    obtain ⟨j, ⟨c, hc⟩, h1, h2⟩ := (hc.and (h1.and h2)).exists
    cases hh : callerDirection (x j).2.1 c
    · exact h2 c hc hh
    · exact h1 c hc hh
  obtain ⟨φ, hφ, hφd⟩ := extraction_of_frequently_atTop hd
  choose c hc hcd using hφd
  have hφt := hφ.tendsto_atTop
  refine ⟨Encodable.encode (sideAddress s a), d, ?_⟩
  refine tendsto_nhds_unique ((hL (sideAddress s a)).comp hφt) ?_
  have h1 := P661.callerNode_tendsto (Φ := Φ) (z := q.2 s) (a := a) (r := q.1) (d := d) (P := P ∘ φ)
    (unit := fun j => pairAreaUnit (P (φ j))) (x := fun j => (x (φ j)).2.1) (c := c) (place := fun j => H (φ j))
    (emb := S08.closureExtension (e s)) h0 (hP.comp hφt) (mul_pos hr (P660.size_pos hgs a [])).le (hg.regular a) hg.marks
    (Encodable.encode (sideAddress s a)) (Eventually.of_forall hcd) fun ε hε => by
      filter_upwards [hφt.eventually ((hp ε hε).2 s a)] with j ⟨c', h1, h2⟩
      obtain rfl := Option.some.inj ((hc j).symm.trans h1)
      exact h2
  refine ((continuous_inr.tendsto _).comp h1).congr fun j => ?_
  simp only [Function.comp, finitePrimary, hc j]

theorem Gap1_of : CriticalFK.P1178.Gap1 := by
  intro Ω Z _ _ _ _ T Φ _ h0 P x q e H L hS hq A i hA
  obtain ⟨s, a, k, rfl, h2⟩ := address_split A i hA
  rw [← h2]
  obtain ⟨n, d, hn⟩ := node_eq h0 hS hq s a
  obtain ⟨hg, hgs, hR⟩ := hq s
  have hv := hg.regular a
  have hl : 0 < q.1 * Φ.size (q.2 s) a := mul_pos hS.2.2.1 (P660.size_pos hgs a [])
  obtain ⟨hm, τ, h3, h4, h5, h6⟩ := isolated hv (hR a) hl k
  have hlife : (P1153.life (P661.nodeLim Φ n q.1 d (q.2 s) a)).toReal = q.1 * Φ.size (q.2 s) a * (Φ.path (q.2 s) a).1.toReal :=
    ENNReal.toReal_ofReal (mul_nonneg hl.le ENNReal.toReal_nonneg)
  refine ⟨_, τ, _, hn, ENNReal.ofReal_ne_top, h3, ?_, hm, h5, fun σ _ hσ => h6 σ hσ, ?_⟩
  · rw [hlife]; exact h4
  · have h7 := P660.perAt_tendsto hS.2.2.2.2.1 s (a ++ [k])
    have h8 : Φ.size (q.2 s) (a ++ [k]) = _ := size_append Φ (q.2 s) k a []
    rw [h8, ← mul_assoc] at h7
    exact h7

end CriticalFK.P1379
#print axioms CriticalFK.P1379.Gap1_of
