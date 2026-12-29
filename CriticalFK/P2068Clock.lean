import CriticalFK.P1996Locate

/-! P2068, part 3 (deterministic): the clocks of two linked inputs. A sweep of v in W is the sweep of v' between two times which are those of v, in the unit t, up to one shift; the same for remaining cells.
All shifts which occur lie in ONE countable set: the shift of a sweep is the shift of every smaller sweep with rational ends (`P1996.Unique`: different spots of v' show different sets). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2068
open I01 P701 P1621 P1622 P598 P1998 P1996

section One
variable {v v' : SurfaceInput} {W : Set ℂ}

/-- The shift of the sweep between two rational times. -/
def shiftOf (v v' : SurfaceInput) (i : S12.Address × ℚ × ℚ) : ℝ :=
  if h : ∃ l' : Spot, IsSpan v' l' ∧ span v' l'.1 l'.2.1 l'.2.2 = span v i.1 (Real.toNNReal i.2.1) (Real.toNNReal i.2.2) then (h.choose.2.1 : ℝ) - (Real.toNNReal i.2.1 : ℝ) else 0

def shifts (v v' : SurfaceInput) : Set ℝ := range (shiftOf v v')
theorem shifts_countable (v v' : SurfaceInput) : (shifts v v').Countable := countable_range _

/-- If equal parts of two windows are the same sets, the difference of the beginnings is one of the countably many shifts. -/
theorem shift_mem (hU : Unique v') {a a' : S12.Address} {s s' ℓ : ℝ≥0} (hℓ : 0 < ℓ) (h1 : ∀ r < ℓ, ∃ p, nodeAt v' a' = some p ∧ ((s' + r : ℝ≥0) : ℝ≥0∞) < lifeOf p)
    (h : ∀ u r : ℝ≥0, u < r → r < ℓ → span v a (s + u) (s + r) = span v' a' (s' + u) (s' + r)) : (s' : ℝ) - s ∈ shifts v v' := by
  obtain ⟨q1,-,a1,a2⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).1 (lt_add_of_pos_right s hℓ)
  obtain ⟨q2,-,b1,b2⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).1 a2
  obtain ⟨u,hu⟩ : ∃ u, Real.toNNReal q1 = s + u := ⟨Real.toNNReal q1 - s,(add_tsub_cancel_of_le a1.le).symm⟩
  obtain ⟨r,hr⟩ : ∃ r, Real.toNNReal q2 = s + r := ⟨Real.toNNReal q2 - s,(add_tsub_cancel_of_le (a1.trans b1).le).symm⟩
  have hur : u < r := by rw [hu, hr] at b1; exact (add_lt_add_iff_left s).1 b1
  have hrl : r < ℓ := by rw [hr] at b2; exact (add_lt_add_iff_left s).1 b2
  have e := h u r hur hrl
  obtain ⟨p,h2,h3⟩ := h1 r hrl
  have hs : IsSpan v' (a',s' + u,s' + r) := ⟨p,h2,(add_lt_add_iff_left s').2 hur,h3⟩
  have hx : ∃ l' : Spot, IsSpan v' l' ∧ span v' l'.1 l'.2.1 l'.2.2 = span v a (Real.toNNReal q1) (Real.toNNReal q2) := ⟨_,hs,by rw [hu, hr]; exact e.symm⟩
  refine ⟨(a,q1,q2),?_⟩
  unfold shiftOf
  rw [dite_eq_left hx]
  have e2 := hU.span _ _ hx.choose_spec.1 hs (hx.choose_spec.2.trans (by rw [hu, hr]; exact e))
  have e3 : hx.choose.2.1 = s' + u := congrArg (fun l : Spot => l.2.1) e2
  dsimp only
  rw [e3, hu]
  push_cast; ring

theorem sweep_partner (hP : (v,v') ∈ Passages .marks W) (hU : Unique v') {l : Spot} (hl : IsSpan v l) (hin : span v l.1 l.2.1 l.2.2 ⊆ pt '' W) :
    ∃ l' : Spot, IsSpan v' l' ∧ span v' l'.1 l'.2.1 l'.2.2 = span v l.1 l.2.1 l.2.2 ∧ ∃ σ ∈ shifts v v', (l'.2.1 : ℝ) = l.2.1 + σ ∧ (l'.2.2 : ℝ) = l.2.2 + σ := by
  obtain ⟨l',g1,g2,g3,-,-⟩ := passage_partner hP hl hin
  have hlt : l.2.1 < l.2.2 := by obtain ⟨-,-,h,-⟩ := hl; exact h
  have hℓ : 0 < l.2.2 - l.2.1 := tsub_pos_of_lt hlt
  have e := g3 0 _ le_rfl
  rw [add_zero, add_zero, add_tsub_cancel_of_le hlt.le, ← g2] at e
  have hm : (l'.2.1 : ℝ) - l.2.1 ∈ shifts v v' := by
    refine shift_mem hU hℓ (fun r hr => ?_) fun u r _ hr => g3 u r hr.le
    obtain ⟨p,h1,-,h3⟩ := g1
    refine ⟨p,h1,lt_of_le_of_lt ?_ h3⟩
    rw [g2]
    exact_mod_cast add_le_add_right hr.le l'.2.1
  refine ⟨l',g1,e.symm,_,hm,by ring,?_⟩
  rw [g2, NNReal.coe_add, NNReal.coe_sub hlt.le]; ring

theorem rest_partner (hE : (v,v') ∈ Ends .marks W) (hU : Unique v') {l : Spot} (hl : IsRest v l) (hr : HasRim v l.1) (hin : rest .marks v l.1 l.2.1 ⊆ pt '' W) :
    ∃ l' : Spot, IsRest v' l' ∧ rest .marks v' l'.1 l'.2.1 = rest .marks v l.1 l.2.1 ∧ ∃ σ ∈ shifts v v', (l'.2.1 : ℝ) = l.2.1 + σ := by
  obtain ⟨a,s,t⟩ := l
  obtain ⟨p,h1,h2⟩ := hl
  obtain ⟨p₀,h3,h4⟩ := hr
  dsimp only at h1 h2 h3 h4 hin ⊢
  rw [h1] at h3; cases h3
  obtain ⟨a',s',q,q',e1,e2,-,-,-,e6,-,-,e9,e10⟩ := hE a s p h1 h2 h4 hin
  rw [h1] at e1; cases e1
  obtain ⟨T,t1,t2⟩ : ∃ T : ℝ≥0, s < T ∧ (T : ℝ≥0∞) < lifeOf p := by
    obtain ⟨T,t1,t2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h2
    exact ⟨T,by exact_mod_cast t1,t2⟩
  have dec {s τ r : ℝ≥0} (h1 : s < τ) (h2 : τ < s + r) : ∃ u, 0 < u ∧ u < r ∧ τ = s + u :=
    ⟨τ - s,tsub_pos_of_lt h1,by rwa [← add_lt_add_iff_left s, add_tsub_cancel_of_le h1.le],(add_tsub_cancel_of_le h1.le).symm⟩
  have hm : (s' : ℝ) - s ∈ shifts v v' := by
    refine shift_mem (a := a) (a' := a') hU (tsub_pos_of_lt t1) (fun r hr => ⟨q',e2,(e6 r).1 (lt_trans ?_ t2)⟩) fun u r hur _ => ?_
    · have := add_lt_add_right hr s
      rw [add_tsub_cancel_of_le t1.le] at this
      exact_mod_cast this
    · unfold span
      congr 1
      refine Subset.antisymm (iUnion₂_subset ?_) (iUnion₂_subset ?_)
      · rintro i ⟨k,τ,g1,g2,g3⟩
        obtain ⟨y,y1,y2,rfl⟩ := dec (le_self_add.trans_lt g2) g3
        obtain ⟨i',g4,g5⟩ := (e10 y k y1).1 i g1
        rw [SameChild.core_eq g5]
        exact subset_iUnion₂_of_subset i' ⟨k,_,g4,add_lt_add_right ((add_lt_add_iff_left s).1 g2) s',add_lt_add_right y2 s'⟩ subset_rfl
      · rintro i ⟨k,τ,g1,g2,g3⟩
        obtain ⟨y,y1,y2,rfl⟩ := dec (le_self_add.trans_lt g2) g3
        obtain ⟨i',g4,g5⟩ := (e10 y k y1).2 i g1
        rw [← SameChild.core_eq g5]
        exact subset_iUnion₂_of_subset i' ⟨k,_,g4,add_lt_add_right ((add_lt_add_iff_left s').1 g2) s,add_lt_add_right y2 s⟩ subset_rfl
  refine ⟨(a',s',0),⟨q',e2,?_⟩,e9.symm,_,hm,by ring⟩
  simpa using (e6 0).1 (by simpa using h2)
end One

section Two
variable {v v' : SurfaceInput} {t : ℝ} (ht : 0 < t) {z a : ℂ} (ha : a ≠ 0) (hd : Function.Injective v.2.1.1.1.2) (W : Window)
include ht ha hd

omit ha hd in
theorem down_coe (s : ℝ≥0) : ((t.toNNReal⁻¹ * s : ℝ≥0) : ℝ) = t⁻¹ * s := by rw [NNReal.coe_mul, NNReal.coe_inv, Real.coe_toNNReal _ ht.le]

/-- **Clocks of sweeps.** -/
theorem sweep_clock (hP : (seenBy t z a v,v') ∈ Passages .marks (points W)) (hU : Unique v') {l : Spot} (hl : IsSpan v l) (hin : span v l.1 l.2.1 l.2.2 ⊆ pt '' points (seen z a W)) :
    ∃ l' : Spot, IsSpan v' l' ∧ span v' l'.1 l'.2.1 l'.2.2 = affineSphere z a ⁻¹' span v l.1 l.2.1 l.2.2 ∧
      ∃ σ ∈ shifts (seenBy t z a v) v', (l'.2.1 : ℝ) = t⁻¹ * l.2.1 + σ ∧ (l'.2.2 : ℝ) = t⁻¹ * l.2.2 + σ := by
  have e0 : span (seenBy t z a v) (down t l).1 (down t l).2.1 (down t l).2.2 = affineSphere z a ⁻¹' span v l.1 l.2.1 l.2.2 := by
    rw [span_seen ht ha hd]
    show _ ⁻¹' span v l.1 (t.toNNReal * (t.toNNReal⁻¹ * l.2.1)) (t.toNNReal * (t.toNNReal⁻¹ * l.2.2)) = _
    rw [time_back ht, time_back ht]
  obtain ⟨l',g1,g2,σ,g3,g4,g5⟩ := sweep_partner hP hU (down_span ht hl) (by rw [e0, ← window_seen ha W]; exact preimage_mono hin)
  exact ⟨l',g1,g2.trans e0,σ,g3,by rw [g4]; exact congrArg (· + σ) (down_coe ht _),by rw [g5]; exact congrArg (· + σ) (down_coe ht _)⟩

/-- **Clocks of remaining cells.** -/
theorem rest_clock (hE : (seenBy t z a v,v') ∈ Ends .marks (points W)) (hU : Unique v') {l : Spot} (hl : IsRest v l) (hr : HasRim v l.1)
    (hin : rest .marks v l.1 l.2.1 ⊆ pt '' points (seen z a W)) :
    ∃ l' : Spot, IsRest v' l' ∧ rest .marks v' l'.1 l'.2.1 = affineSphere z a ⁻¹' rest .marks v l.1 l.2.1 ∧ ∃ σ ∈ shifts (seenBy t z a v) v', (l'.2.1 : ℝ) = t⁻¹ * l.2.1 + σ := by
  have e0 : rest .marks (seenBy t z a v) (down t l).1 (down t l).2.1 = affineSphere z a ⁻¹' rest .marks v l.1 l.2.1 := by
    rw [rest_seen ht ha hd]
    show _ ⁻¹' rest .marks v l.1 (t.toNNReal * (t.toNNReal⁻¹ * l.2.1)) = _
    rw [time_back ht]
  obtain ⟨l',g1,g2,σ,g3,g4⟩ := rest_partner hE hU (down_rest ht hl) (down_rim ht hr) (by rw [e0, ← window_seen ha W]; exact preimage_mono hin)
  exact ⟨l',g1,g2.trans e0,σ,g3,by rw [g4]; exact congrArg (· + σ) (down_coe ht _)⟩
end Two

end CriticalFK.P2068
