import CriticalFK.P1752Mass

/-! P1752: each mark ends exactly one cut, so `markUnit` is a product over the marks; and the spots of a
realized pair, read from the key. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1752
open I01

variable {c : FiniteChartCode}

/-- The cut which ends at a mark. -/
def endUse (κ : Mark c) : ℕ × MosaicRequest :=
  if h : ∃ p : ℕ × MosaicRequest, (reqs c)[p.1]? = some p.2 ∧
    ∃ lo hi, timeAt p.2 true = some (.mark lo hi κ.1) then h.choose else (0, .fresh [])

def endI (κ : Mark c) : ℕ := (endUse κ).1
def endA (κ : Mark c) : MosaicRequest := (endUse κ).2

theorem end_spec (hL : P1300.Linked (reqs c)) (κ : Mark c) : (reqs c)[endI κ]? = some (endA κ) ∧
    ∃ lo hi, timeAt (endA κ) true = some (.mark lo hi κ.1) := by
  have h : ∃ p : ℕ × MosaicRequest, (reqs c)[p.1]? = some p.2 ∧
      ∃ lo hi, timeAt p.2 true = some (.mark lo hi κ.1) := by
    obtain ⟨h1, h2⟩ := use_spec κ
    cases hb : useB κ with
    | true => exact ⟨(_, _), h1, _, _, hb ▸ h2⟩
    | false =>
      rw [hb] at h2
      obtain ⟨r, hr, hr'⟩ := hL _ (List.mem_of_getElem? h1) _ _ _ (begins_time h2)
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hr
      exact ⟨(j, r), hj, _, _, ends_time hr'⟩
  unfold endI endA endUse
  rw [dite_eq_left h]
  exact h.choose_spec

theorem end_time {x : PalmSample} {P : ℝ} {m : MosaicMarks} (hx : c.Realized x P m)
    (hL : P1300.Linked (reqs c)) (κ : Mark c) : timeAt (endA κ) true = some (.mark (low κ) (high κ) κ.1) ∧
      spots c x P m κ = spotAt (pieceOf c x P m (endI κ) (endA κ)) true := by
  obtain ⟨h1, lo, hi, h2⟩ := end_spec hL κ
  obtain ⟨h3, h4, h5⟩ := spots_use hx κ h1 h2
  exact ⟨by rw [h3, h4]; exact h2, h5⟩

theorem time_endMark {a : MosaicRequest} {lo hi : ℚ} {k : ℕ} :
    timeAt a true = some (.mark lo hi k) ↔ P1302.endMark a = some (lo,hi,k) := by
  cases a with
  | sweep b t u => cases u <;> simp [timeAt, P1302.endMark]
  | chunk b ε t u => cases u <;> simp [timeAt, P1302.endMark]
  | central t u => cases u <;> simp [timeAt, P1302.endMark]
  | _ => simp [timeAt, P1302.endMark]

theorem unit_eq {x : PalmSample} {P : ℝ} {m : MosaicMarks} (hx : c.Realized x P m)
    (hL : P1300.Linked (reqs c)) (Q : ℝ) :
    P1300.markUnit c Q = ∏ κ : Mark c, P1302.cutWeight Q (endA κ) := by
  refine (P1302.markUnit_eq c Q).trans ?_
  let F : ℕ → ℝ := fun i => ((reqs c)[i]?.map (P1302.cutWeight Q)).getD 1
  have hinj : Function.Injective (endI (c := c)) := by
    intro κ κ' h
    have h1 := end_time hx hL κ
    have h2 := end_time hx hL κ'
    have e : endA κ = endA κ' := Option.some.inj
      ((end_spec hL κ).1.symm.trans ((congrArg (fun i => (reqs c)[i]?) h).trans (end_spec hL κ').1))
    have h3 := h1.1
    rw [e, h2.1] at h3
    simp only [Option.some.injEq, MosaicTime.mark.injEq] at h3
    exact Subtype.ext h3.2.2.symm
  have h1 : ((reqs c).map (P1302.cutWeight Q)).prod = ∏ i ∈ Finset.range (reqs c).length, F i := by
    rw [← Fin.prod_univ_fun_getElem, Finset.prod_range]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [F]
  have h2 : ∏ κ : Mark c, P1302.cutWeight Q (endA κ) = ∏ i ∈ Finset.univ.image (endI (c := c)), F i := by
    rw [Finset.prod_image fun a _ b _ h => hinj h]
    refine Finset.prod_congr rfl fun κ _ => ?_
    simp [F, (end_spec hL κ).1]
  rw [h2]
  refine h1.trans (Finset.prod_subset ?_ ?_).symm
  · intro i hi
    obtain ⟨κ, -, rfl⟩ := Finset.mem_image.1 hi
    exact Finset.mem_range.2 (List.getElem?_eq_some_iff.1 (end_spec hL κ).1).1
  · intro i hi hn
    have ha := List.getElem?_eq_getElem (Finset.mem_range.1 hi)
    simp only [F, ha, Option.map_some, Option.getD_some]
    refine P1302.cutWeight_one ?_
    by_contra h
    obtain ⟨⟨lo, hi', k⟩, h⟩ := Option.ne_none_iff_exists'.1 h
    have hk := time_endMark.2 h
    let κ : Mark c := ⟨k, (i, _, true, lo, hi'), ha, hk⟩
    have h3 := time_endMark.1 (end_time hx hL κ).1
    have hne : endI κ ≠ i := fun h => hn (Finset.mem_image.2 ⟨κ, Finset.mem_univ _, h⟩)
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact P1302.cut_inj hx hx.1.1.2.2 hl (end_spec hL κ).1 ha h3 h rfl
    · exact P1302.cut_inj hx hx.1.1.2.2 hl ha (end_spec hL κ).1 h h3 rfl

/-- The axis of a mark, read from the key. -/
def axisOf (c : FiniteChartCode) (k : RawChartKey c) (κ : Mark c) : Option ℕ :=
  if isCut (endA κ) = true then some (∑ j ∈ ringOf (reqs c) (endI κ), outerOf c k j) else none

/-- The spot of a mark is a sum of recorded sizes. -/
theorem spot_read {bound : ℕ} {P : ℝ} {k : RawChartKey c} {z : List ℕ × (Mark c → Spot)}
    (hz : z ∈ types c bound P k) (κ : Mark c) : (z.2 κ).2 = axisOf c k κ ∧
    ((isCut (endA κ) = true ∧ ∃ J ⊆ ringOf (reqs c) (endI κ), J.Nonempty ∧ (z.2 κ).1 = ∑ j ∈ J, outerOf c k j) ∨
      (isCut (endA κ) = false ∧ ∃ J ⊆ sweepSet c, J.Nonempty ∧ ∃ g ≤ (reqs c).length,
        (z.2 κ).1 = ∑ j ∈ J, durOf c k j + g)) := by
  obtain ⟨x, u, hx, hB, rfl, hs⟩ := type_map hz
  obtain ⟨h1, h2⟩ := end_time hx hB.2.1 κ
  have ha := (end_spec hB.2.1 κ).1
  rw [← hs, h2]
  by_cases hc : isCut (endA κ) = true
  · rw [spot_cut hc]
    refine ⟨?_, .inl ⟨hc, ?_⟩⟩
    · rw [axisOf, ite_eq_left hc]
      exact congrArg some (ring_length hx hB.2.1 ha hc)
    · obtain ⟨J, hJ, hi, -, h⟩ := ring_place hx hB.2.1 _ _ _ ha hc rfl
      exact ⟨J, hJ, ⟨_, hi⟩, h⟩
  · have hc' : isCut (endA κ) = false := by simpa using hc
    rw [axisOf, ite_eq_right hc]
    generalize endA κ = a at *
    cases a with
    | sweep n t u' =>
      refine ⟨rfl, .inr ⟨rfl, ?_⟩⟩
      obtain ⟨J, hJ, G, hG, hi, -, h⟩ := clock_place hx hB.2.2.1 _ _ _ ha (.inl rfl) rfl
      exact ⟨J, hJ, ⟨_, hi rfl⟩, G.card, (Finset.card_le_card hG).trans (by simp), h⟩
    | chunk | central => simp [isCut] at hc'
    | _ => simp [timeAt] at h1

end CriticalFK.P1752
