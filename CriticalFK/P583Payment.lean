import CriticalFK.P583Valid
import CriticalFK.P583Sum
import CriticalFK.P583Position

/-! P583: the payment of one exact choice, and the total weight of all groups (p.209). -/
noncomputable section
open scoped BigOperators ENNReal Classical
namespace CriticalFK.P583
open CriticalFK.I01

variable {d : ℕ} {f : AddressFrame d} {w : TagTable d f.scales.J}

def dep (w : TagTable d f.scales.J) (e : Fin w.links) : ℕ := (w.link e).1.val

/-- The possible positions of the move before the representative of one link. -/
def posBox (c : f.Code w) (e : Fin w.links) : Finset (Fin f.horizon) :=
  Finset.univ.filter fun k =>
    S21.firstTerminalState c (f.codeLayout w c) f.scales f.shift e ≤ k.val ∧
    (k.val : ℤ) + 1 ≤ S21.lastTerminalState c (f.codeLayout w c) f.scales f.shift f.horizon e

/-- The weight of one group at one position; it depends on the code only. -/
def weight (θ c₂ : ℝ) (c : f.Code w) (G : Finset (Fin w.links)) (k : Fin f.horizon) : ℝ :=
  if ∀ e ∈ G, k ∈ posBox c e then
    (f.scales.r (G.sup (dep w)))⁻¹ * Real.exp (-c₂ * f.scales.g * S21.groupSpan (dep w) G) *
      majorant c w.depth f.scales f.shift θ (G.sup (dep w)) k
  else 0

theorem weight_nonneg (hr : ∀ j, 0 < f.scales.r j) (θ c₂ : ℝ) (c : f.Code w) (G k) :
    0 ≤ weight θ c₂ c G k := by
  unfold weight
  split_ifs
  · exact mul_nonneg (mul_nonneg (inv_nonneg.2 (hr _).le) (Real.exp_pos _).le)
      (majorant_nonneg hr θ _ k)
  · exact le_rfl

theorem posBox_card (c : f.Code w) (e : Fin w.links) (h1 : 1 ≤ f.scales.r (dep w e)) :
    ((posBox c e).card : ℝ) ≤ 2 * f.scales.r (dep w e) := by
  set x : ℝ := f.shift + S21.terminalIndex c (f.codeLayout w c) f.scales f.shift e *
    f.scales.r (dep w e) with hx
  refine (slots_card x (x + f.scales.r (dep w e)) (by linarith) _ fun k hk => ?_).trans (by linarith)
  obtain ⟨-, h2, h3⟩ := Finset.mem_filter.1 hk
  have h4 := Int.ceil_le.1 ((le_max_right _ _).trans h2)
  have h5 : (k.val : ℤ) + 1 ≤ ⌈f.shift + (S21.terminalIndex c (f.codeLayout w c) f.scales
      f.shift e + 1) * f.scales.r (dep w e)⌉ - 1 := h3.trans (min_le_right _ _)
  have h6 := Int.lt_ceil.1 (show (k.val : ℤ) < _ by omega : (k.val : ℤ) <
    ⌈f.shift + (S21.terminalIndex c (f.codeLayout w c) f.scales
      f.shift e + 1) * f.scales.r (dep w e)⌉)
  push_cast at h4 h6
  refine ⟨h4, ?_⟩
  rw [hx]; linarith

/-- The payment of one exact choice. -/
theorem payment_le (hT : 0 < f.scales.T) (hR : 2 ≤ f.scales.R) {θ c₂ : ℝ} (hθ : 0 ≤ θ)
    (hc₂ : 0 < c₂) {c : f.Code w} (q : f.Assignment w c)
    (hq : q.Valid c (f.codeLayout w c) f.scales f.shift) {δ : ℕ × ℕ × ℕ}
    (h : AddressFrame.dims q = δ) : (f.planOf w q h).forcedPayment θ c₂ ≤
      ENNReal.ofReal (∏ k ∈ used q.forced, weight θ c₂ c (grp q.forced k) k) := by
  subst h
  have hr := P404.r_pos hT hR
  have hg : 0 ≤ f.scales.g := Real.log_natCast_nonneg _
  rw [ENNReal.ofReal_prod_of_nonneg fun k _ => weight_nonneg hr _ _ _ _ _]
  have e1 : ∏ k ∈ used q.forced, ENNReal.ofReal (weight θ c₂ c (grp q.forced k) k) =
      ∏ i : Fin q.indices.card, ENNReal.ofReal (weight θ c₂ c
        (grp q.forced (q.indices.equivFin.symm i).1) (q.indices.equivFin.symm i).1) := by
    rw [Equiv.prod_comp q.indices.equivFin.symm
      (fun x => ENNReal.ofReal (weight θ c₂ c (grp q.forced x.1) x.1))]
    exact (Finset.prod_coe_sort q.indices
      (fun k => ENNReal.ofReal (weight θ c₂ c (grp q.forced k) k))).symm
  rw [e1]
  unfold S22.IntegrationPlan.forcedPayment
  refine Finset.prod_le_prod fun i _ => ENNReal.ofReal_le_ofReal ?_
  set k := (q.indices.equivFin.symm i) with hk
  set G := grp q.forced k.1 with hG
  have hGne : G.Nonempty := by
    obtain ⟨e, he⟩ := mem_indices.1 k.2
    exact ⟨e, by simpa [hG, grp] using he⟩
  have hbox : ∀ e ∈ G, k.1 ∈ posBox c e := by
    intro e he
    have he' : q.forced e = some k.1 := by simpa [hG, grp] using he
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hq.2.2.2.2.2.1 e k.1 he'⟩
  have hpos := positionWeight_le (U := f.shift) (θ := θ) (c := c) (f.planOf w q rfl) hT hR hθ
    hq.2.2.2.2.2.2.1 (fun a => by
      have ht : AddressFrame.testOf (f := f) (AddressFrame.graphOf q)
          (((AddressFrame.testSet (f := f) (AddressFrame.graphOf q)).equivFin.symm
            (Fin.cast rfl a))).1.1 (((AddressFrame.testSet (f := f)
            (AddressFrame.graphOf q)).equivFin.symm (Fin.cast rfl a))).1.2 =
          some ((f.planOf w q rfl).tests a) := (Option.some_get _).symm
      obtain ⟨h1, h2, -⟩ := testOf_some ht
      rw [h2]; exact (center_some h1).2.1) i
  have hspan : S21.groupSpan (dep w) G ≤
      (f.planOf w q rfl).finest i - (f.planOf w q rfl).coarsest i := by
    unfold S21.groupSpan
    rw [dite_eq_left hGne]
    have h1 : sInf {j | ∃ e ∈ q.group k.1, j = (w.link e).1.val} ≤
        (G.image (dep w)).min' (hGne.image _) := by
      obtain ⟨e, he, h⟩ := Finset.mem_image.1 (Finset.min'_mem _ (hGne.image (dep w)))
      rw [← h]
      exact Nat.sInf_le ⟨e, he, rfl⟩
    exact Nat.sub_le_sub_left h1 (G.sup (dep w))
  unfold weight
  rw [ite_eq_left hbox]
  refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (inv_nonneg.2 (hr _).le))
    hpos ?_ (mul_nonneg (inv_nonneg.2 (hr _).le) (Real.exp_pos _).le)
  · have h1 : ((S21.groupSpan (dep w) G : ℕ) : ℝ) ≤
        (((f.planOf w q rfl).finest i - (f.planOf w q rfl).coarsest i : ℕ) : ℝ) := by
      exact_mod_cast hspan
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hc₂.le hg)
    change -c₂ * f.scales.g * _ ≤ _
    linarith
  · unfold S22.IntegrationPlan.positionWeight
    refine zero_le_one.trans (le_csSup ?_ (by simp))
    exact ((Set.finite_singleton _).union (Set.finite_range _)).bddAbove

/-- Total weight of all groups at all positions. -/
theorem weight_sum (hw : f.Proper w) (h64 : 64 ≤ f.scales.R) (hT : 0 < f.scales.T)
    (h1 : ∀ j ≤ f.scales.J+1, 1 ≤ f.scales.r j) (hK : 0 < f.stride) {θ c₂ : ℝ}
    (hθ1 : θ < 1) (hc₂ : 0 < c₂)
    (hq : Real.exp (-(c₂ * f.scales.g * f.stride)) ≤ (1/2)^(2*d+1)) (c : f.Code w) :
    ∑ G ∈ Finset.univ.filter (fun G : Finset (Fin w.links) => G.Nonempty),
      ∑ k, weight θ c₂ c G k ≤ 2^(d+1) * (2 * w.links +
        d * (1 - (f.scales.R:ℝ)^(-(1-θ)))⁻¹ * ((f.scales.R + 9) * c.total w.depth)) := by
  have hr := P404.r_pos hT (by omega : 2 ≤ f.scales.R)
  have hR1 : (1:ℝ) < f.scales.R := by exact_mod_cast (by omega : 1 < f.scales.R)
  have hg : 0 < f.scales.g := Real.log_pos hR1
  have hJ : ∀ e, dep w e ≤ f.scales.J := fun e => Nat.lt_succ_iff.1 (w.link e).1.isLt
  have hD : ∀ j, (Finset.univ.filter fun e => dep w e = j).card ≤ d := link_fiber
  set A : Fin w.links → ℝ := fun e => (f.scales.r (dep w e))⁻¹ *
    ∑ k ∈ posBox c e, majorant c w.depth f.scales f.shift θ (dep w e) k with hA
  have hA0 : ∀ e, 0 ≤ A e := fun e => mul_nonneg (inv_nonneg.2 (hr _).le)
    (Finset.sum_nonneg fun k _ => majorant_nonneg hr θ _ k)
  refine (group_sum hc₂ hg hK hq (dep w) (link_phase hw) hD
    (fun G => ∑ k, weight θ c₂ c G k) A hA0 ?_).trans ?_
  · intro G e he hs
    have e1 : Real.exp (-c₂ * f.scales.g * S21.groupSpan (dep w) G) * A e =
        ∑ k, if k ∈ posBox c e then (f.scales.r (G.sup (dep w)))⁻¹ *
          Real.exp (-c₂ * f.scales.g * S21.groupSpan (dep w) G) *
          majorant c w.depth f.scales f.shift θ (G.sup (dep w)) k else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum,
        ← hs, hA]
      ring
    rw [e1]
    refine Finset.sum_le_sum fun k _ => ?_
    unfold weight
    by_cases hb : ∀ e ∈ G, k ∈ posBox c e
    · rw [ite_eq_left hb, ite_eq_left (hb e he)]
    · rw [ite_eq_right hb]
      split_ifs
      · exact mul_nonneg (mul_nonneg (inv_nonneg.2 (hr _).le) (Real.exp_pos _).le)
          (majorant_nonneg hr θ _ k)
      · exact le_rfl
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hρ1 : (f.scales.R:ℝ)^(-(1-θ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hR1 (by linarith)
    calc ∑ e, A e ≤ ∑ e, (2 + ∑ l ∈ Finset.range (f.scales.J+1), if dep w e < l+1 then
          ((f.scales.R:ℝ)^(-(1-θ)))^(l+1-dep w e) *
            ((f.scales.R+9) * (c.boxes w.depth l).card) else 0) :=
          Finset.sum_le_sum fun e _ => majorant_sum rfl (by omega) hT h1 _
            (posBox_card c e (h1 _ (by have := hJ e; omega)))
      _ ≤ 2 * w.links + d * (1 - (f.scales.R:ℝ)^(-(1-θ)))⁻¹ *
          ∑ l ∈ Finset.range (f.scales.J+1), ((f.scales.R + 9) * (c.boxes w.depth l).card : ℝ) := by
          rw [Finset.sum_add_distrib]
          refine add_le_add (by simp [mul_comm]) ?_
          exact convolution (dep w) hD (Real.rpow_nonneg (by linarith) _) hρ1
            (fun l => (f.scales.R + 9) * (c.boxes w.depth l).card) fun l => by positivity
      _ = _ := by
          rw [← Finset.mul_sum]
          unfold S21.AddressCode.total
          push_cast; rfl

end CriticalFK.P583
