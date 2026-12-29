import CriticalFK.P1676Rel
import CriticalFK.P1676Low
import CriticalFK.P1645Plan

/-! P1676: `P1645.Gap3`: no accidental relation on the raw path of two independent Cauchy processes. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1676
open F04 F04.Jumps P143 P1644 P1645 P1153

theorem ix_inj {s s' : F14.Side} (h : ix s = ix s') : s = s' := by
  cases s <;> cases s' <;> first | rfl | exact absurd h (by decide)

theorem jump_side {w : S12.SidePath} {t : ℝ≥0} (h : G w t ≠ 0) : ∃ s, J (sideVal w s) t := by
  by_contra hn
  push Not at hn
  have h0 : Function.leftLim (P1311.cd w 0) t = P1311.cd w 0 t := not_not.1 (hn .left)
  have h1 : Function.leftLim (P1311.cd w 1) t = P1311.cd w 1 t := not_not.1 (hn .right)
  apply h
  rcases eq_or_lt_of_le (zero_le (a := t)) with rfl | h2
  · exact G_zero w
  · have := leftNeBot h2
    have h3 : Function.leftLim (tot w) t = Function.leftLim (P1311.cd w 0) t + Function.leftLim (P1311.cd w 1) t :=
      leftLim_eq_of_tendsto ((P1311.cd_left w 0 t).add (P1311.cd_left w 1 t))
    unfold G
    rw [h3, h0, h1]
    exact sub_self _

/-- The fixed time in the name of a cut. -/
def fixT : P1645.Spec → ℝ≥0 := Sum.elim id fun _ => 0

/-- A cut is a fixed time or a jump of one side. -/
theorem cut_place {w : S12.SidePath} {σ : P1645.Spec} (h : RawSpec w σ) : (cutOf w σ).1 = fixT σ ∨ ∃ s, J (sideVal w s) (cutOf w σ).1 := by
  rcases σ with t | ⟨κ, f, r, b⟩
  · exact .inl rfl
  · refine .inr (jump_side ?_)
    obtain ⟨-, h⟩ := h
    have h1 : (cutOf w (.inr (κ, f, r, b))).1 = h.choose := dite_eq_left h
    rw [h1]
    obtain ⟨h2, h3, -⟩ := h.choose_spec
    exact abs_pos.1 (lt_trans (by exact_mod_cast h2) h3)

def zz (z : ℝ × ℝ) : Fin 2 → ℝ := ![z.1, z.2]

variable {z : ℝ × ℝ} {l : ℝ} {v : S07.RawPath}

theorem dil_raw (hl : 0 < l) (s : F14.Side) :
    Dil l (Real.toNNReal l⁻¹) (two (P145.shiftPath z v) (ix s)).val (sideVal (rawSides z l v) s) := by
  refine ⟨hl, Real.toNNReal_pos.2 (inv_pos.2 hl), fun t => ?_, (two _ _).property⟩
  cases s <;> rfl

theorem sh_raw (q : ℝ≥0) (i : Fin 2) : Sh q (-zz z i) (two (P145.shiftPath z v) i).val (two v i).val := fun r _ => by
  fin_cases i
  · exact (neg_add_cancel_left z.1 (v.val r).1).symm
  · exact (neg_add_cancel_left z.2 (v.val r).2).symm

/-- The infimum of a window is a special value of the raw path. -/
theorem low_raw (hl : 0 < l) {F : Set ℝ≥0} {s : F14.Side} {σ σ' : P1645.Spec} (h1 : RawSpec (rawSides z l v) σ) (h2 : RawSpec (rawSides z l v) σ')
    (hF : Real.toNNReal l⁻¹ * fixT σ ∈ F) (hF' : Real.toNNReal l⁻¹ * fixT σ' ∈ F)
    (h0 : lowLim (rawSides z l v) s (cutOf (rawSides z l v) σ) (cutOf (rawSides z l v) σ') ≠ 0) :
    ∃ t, PF F (two v) (ix s) t (-zz z (ix s) + lowLim (rawSides z l v) s (cutOf (rawSides z l v) σ) (cutOf (rawSides z l v) σ') / l) := by
  set w := rawSides z l v
  set x := lowLim w s (cutOf w σ) (cutOf w σ') with hx
  have D := fun s => dil_raw (z := z) (v := v) hl s
  have hreg : IsCadlag (sideVal w s) := (side w (ix s)).property
  obtain ⟨t, h3, h4⟩ := low_place (c := cutOf w σ) (c' := cutOf w σ') hreg h0
  change Val _ _ x at h3
  change _ ∨ _ ∨ (BackAt _ _ x ∧ FwdAt _ _ x) at h4
  set θ := Real.toNNReal l⁻¹ * t with hθ
  have H := fun i => sh_raw (z := z) (v := v) (θ + 1) i
  have hlt : θ < θ + 1 := lt_add_one θ
  have cut : ∀ {ρ : P1645.Spec}, RawSpec w ρ → Real.toNNReal l⁻¹ * fixT ρ ∈ F → t = (cutOf w ρ).1 → θ ∈ F ∨ ∃ j, J (two v j).val θ := by
    intro ρ q1 q2 q3
    rcases cut_place q1 with q4 | ⟨s', q4⟩
    · left; rw [hθ, q3, q4]; exact q2
    · right
      rw [← q3] at q4
      exact ⟨ix s', (H _).jump (two _ _).property hlt ((D s').jump q4)⟩
  refine ⟨θ, (H _).val (two _ _).property hlt ((D s).val h3), ?_⟩
  rcases h4 with h4 | h4 | h4
  · exact (cut h1 hF h4).imp_right .inl
  · exact (cut h2 hF' h4).imp_right .inl
  · exact .inr (.inr ⟨(H _).back hlt ((D s).back h4.1), (H _).fwd hlt ((D s).fwd h4.2)⟩)

/-- **`P1645.Gap3`**: in a relation between infima of the raw path all equal values cancel, except the two starting values. -/
theorem Gap3_of : CriticalFK.P1645.Gap3 := by
  intro P hP z _ _ l hl c N W e
  let κ := Real.toNNReal l⁻¹
  let F : Set ℝ≥0 := range (fun k => κ * fixT (W k).2.1) ∪ range (fun k => κ * fixT (W k).2.2)
  have hF : F.Countable := (countable_range _).union (countable_range _)
  filter_upwards [rel_last hP hF (c / l) (zz z)] with v hv
  intro w y hW hsum s x hx hx0
  by_contra hne
  let cl : Fin N → Fin 2 × ℝ := fun k => (ix (W k).1, y k)
  let E : Fin 2 × ℝ → ℤ := fun p => ∑ k with cl k = p, e k
  let S : Finset (Fin 2 × ℝ) := (Finset.univ.image cl).filter fun p => p.2 ≠ 0 ∧ E p ≠ 0
  let X : Fin 2 × ℝ → ℝ := fun p => -zz z p.1 + p.2 / l
  have hplace : ∀ p ∈ S, ∃ t, PF F (two v) p.1 t (X p) := fun p hp => by
    obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 hp
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h1
    exact low_raw hl (hW k).1 (hW k).2 (.inl ⟨k, rfl⟩) (.inr ⟨k, rfl⟩) h2
  choose! τ hτ using hplace
  have hS : ∑ p ∈ S, (E p : ℝ) * p.2 = c := by
    rw [← hsum, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image cl) (g := cl) fun k _ => Finset.mem_image_of_mem _ (Finset.mem_univ k)]
    have h1 : ∀ p ∈ Finset.univ.image cl, ∑ k with cl k = p, (e k : ℝ) * y k = (E p : ℝ) * p.2 := fun p _ => by
      simp only [E]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [← (Finset.mem_filter.1 hk).2]
    rw [Finset.sum_congr rfl h1]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hn => ?_
    by_cases h2 : p.2 = 0
    · rw [h2, mul_zero]
    · have h3 : E p = 0 := by
        by_contra h3
        exact hn (Finset.mem_filter.2 ⟨hp, h2, h3⟩)
      rw [h3, Int.cast_zero, zero_mul]
  have hrel : ∑ p ∈ S, (E p : ℝ) * X p = c / l + ∑ i, ((-∑ p ∈ S with p.1 = i, E p : ℤ) : ℝ) * zz z i := by
    have h1 : ∑ i, ((-∑ p ∈ S with p.1 = i, E p : ℤ) : ℝ) * zz z i = ∑ p ∈ S, (E p : ℝ) * -zz z p.1 := by
      rw [← Finset.sum_fiberwise S (fun p => p.1)]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.1 hp).2, mul_neg]
    rw [h1, ← hS, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [X]
    ring
  have h0 := no_place hv (S := S) (e := E) (X := X) (τ := τ) (fun p _ p' _ h1 h2 => ?_) (fun p hp => (Finset.mem_filter.1 hp).2.2) hτ hrel
  · have hE : E (ix s, x) = ∑ k with (W k).1 = s ∧ y k = x, e k := by
      refine Finset.sum_congr (Finset.filter_congr fun k _ => ?_) fun _ _ => rfl
      rw [Prod.ext_iff]
      exact and_congr_left fun _ => ⟨ix_inj, fun h => congrArg ix h⟩
    rw [← hE] at hne
    have hmem : (ix s, x) ∈ S := by
      obtain ⟨k, hk, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hk).2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k), hx, hne⟩
    have h1 := (hτ _ hmem).1
    rw [h0 _ hmem] at h1
    have h2 : (two v (ix s)).val 0 = -zz z (ix s) + x / l := h1.elim id fun h => by rwa [leftLim_zero] at h
    rw [sh_raw (z := z) 1 (ix s) 0 one_pos] at h2
    have h3 := (dil_raw (z := z) (v := v) hl s).eq 0
    rw [mul_zero, add_left_cancel h2, mul_div_cancel₀ _ hl.ne'] at h3
    exact hx0 h3.symm
  · refine Prod.ext h1 ?_
    simp only [X, h1] at h2
    exact (div_left_inj' hl.ne').1 (add_left_cancel h2)

end CriticalFK.P1676
#print axioms CriticalFK.P1676.Gap3_of
