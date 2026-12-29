import CriticalFK.P469Row

/-! The values at the endpoints of one row and their limiting values. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S42

def rowProfile (N : Nest) (σ : List ℕ) (t : ℝ) : ℝ :=
  if Even σ.length then N.base σ + (outer (N.row σ)).toReal - rowPast N σ t
  else N.base σ + rowPast N σ t

theorem rowProfile_end {N : Nest} {x : ℝ → ℝ} (hF : Fills N) (hT : Traces N x)
    {σ : List ℕ} {j : ℕ} {p : ℝ × (ℝ × ℝ)} (hp : N (j :: σ) = some p) :
    x (rowEnd N σ j) = rowProfile N σ (rowEnd N σ j) := by
  have ht := hT j σ p.1 p.2.1 p.2.2 hp
  dsimp only at ht
  rw [rowProfile, rowPast_end hF hp]
  by_cases he : Even σ.length
  · simp only [he, ite_true] at ht ⊢
    rw [rowEnd_some hp, ht.2.2, Nest.base, ite_eq_left he]
    ring
  · simp only [he, ite_false] at ht ⊢
    rw [rowEnd_some hp, ht.2.2, Nest.base, ite_eq_right he, hp]
    simp only [Option.map_some, Option.getD_some]
    ring

theorem rowProfile_start {N : Nest} {x : ℝ → ℝ} (hF : Fills N) (hT : Traces N x)
    {σ : List ℕ} {j : ℕ} {p : ℝ × (ℝ × ℝ)} (hp : N (j :: σ) = some p) :
    (if Even σ.length then x (N.start (j :: σ)) else Function.leftLim x (N.start (j :: σ))) =
      rowProfile N σ (N.start (j :: σ)) := by
  have ht := hT j σ p.1 p.2.1 p.2.2 hp
  dsimp only at ht
  rw [rowProfile, rowPast_start hF hp]
  by_cases he : Even σ.length
  · simp only [he, ite_true] at ht ⊢
    rw [ht.1, Nest.base, ite_eq_left he]
  · simp only [he, ite_false] at ht ⊢
    rw [ht.1, Nest.base, ite_eq_right he, hp]
    simp only [Option.map_some, Option.getD_some]
    ring

theorem rowProfile_continuous {N : Nest} (hF : Fills N) {σ : List ℕ}
    {p : ℝ × (ℝ × ℝ)} (hp : N σ = some p) {t : ℝ}
    (ht : ∀ k q, N (k :: σ) = some q →
      t ∉ Ioc (N.start (k :: σ)) (N.start (k :: σ) + q.2.2)) :
    ContinuousAt (rowProfile N σ) t := by
  have hc := rowPast_continuous hF hp ht
  unfold rowProfile
  split_ifs
  · exact continuousAt_const.sub hc
  · exact continuousAt_const.add hc

theorem rowPast_at_parent_end {N : Nest} (hF : Fills N) {σ : List ℕ}
    {p : ℝ × (ℝ × ℝ)} (hp : N σ = some p) :
    rowPast N σ (N.start σ + p.2.2) = (outer (N.row σ)).toReal := by
  rw [rowPast, atomicPast, ← rowWeight_sum hF hp]
  apply tsum_congr
  intro k
  cases hq : N (k :: σ) with
  | none => simp [rowWeight_none hq]
  | some q => simp only [rowEnd_some hq, (P457.child_start hF hq hp).2, ite_true]

theorem child_end_before {N : Nest} (hF : Fills N) {σ : List ℕ}
    {p : ℝ × (ℝ × ℝ)} (hp : N σ = some p) {t : ℝ}
    (ht : t ∈ Ioc (N.start σ) (N.start σ + p.2.2))
    (hno : ∀ k q, N (k :: σ) = some q →
      t ∉ Ioc (N.start (k :: σ)) (N.start (k :: σ) + q.2.2))
    {a : ℝ} (ha : a < t) :
    ∃ k q, N (k :: σ) = some q ∧ rowEnd N σ k ∈ Ioo a t := by
  have hm : max a (N.start σ) < t := max_lt ha ht.1
  have hv : volume (Ioo (max a (N.start σ)) t) ≠ 0 := by
    rw [Real.volume_Ioo, ne_eq, ENNReal.ofReal_eq_zero]
    exact not_le.mpr (sub_pos.mpr hm)
  obtain ⟨v, hv, hc⟩ : ∃ v ∈ Ioo (max a (N.start σ)) t,
      ∀ τ r, N τ = some r → v ∈ P457.seg N τ r →
        ∃ k q, N (k :: τ) = some q ∧ v ∈ P457.seg N (k :: τ) q := by
    by_contra h
    exact hv (measure_mono_null (fun v hv hc => h ⟨v, hv, hc⟩) (P457.ae_child hF))
  obtain ⟨k, q, hq, hvq⟩ := hc σ p hp
    ⟨(le_max_right _ _).trans hv.1.le, hv.2.trans_le ht.2⟩
  have hstart : N.start (k :: σ) < t := hvq.1.trans_lt hv.2
  have hend : N.start (k :: σ) + q.2.2 < t := by
    by_contra! h
    exact hno k q hq ⟨hstart, h⟩
  refine ⟨k, q, hq, ?_⟩
  rw [rowEnd_some hq]
  exact ⟨((le_max_left _ _).trans_lt hv.1).trans hvq.2, hend⟩

theorem child_start_after {N : Nest} (hF : Fills N) {σ : List ℕ}
    {p : ℝ × (ℝ × ℝ)} (hp : N σ = some p) {t : ℝ}
    (ht : t ∈ Ioo (N.start σ) (N.start σ + p.2.2))
    (hno : ∀ k q, N (k :: σ) = some q →
      t ∉ Ioc (N.start (k :: σ)) (N.start (k :: σ) + q.2.2))
    {a : ℝ} (ha : t < a) :
    ∃ k q, N (k :: σ) = some q ∧ N.start (k :: σ) ∈ Ico t a := by
  have hm : t < min a (N.start σ + p.2.2) := lt_min ha ht.2
  have hv : volume (Ioo t (min a (N.start σ + p.2.2))) ≠ 0 := by
    rw [Real.volume_Ioo, ne_eq, ENNReal.ofReal_eq_zero]
    exact not_le.mpr (sub_pos.mpr hm)
  obtain ⟨v, hv, hc⟩ : ∃ v ∈ Ioo t (min a (N.start σ + p.2.2)),
      ∀ τ r, N τ = some r → v ∈ P457.seg N τ r →
        ∃ k q, N (k :: τ) = some q ∧ v ∈ P457.seg N (k :: τ) q := by
    by_contra h
    exact hv (measure_mono_null (fun v hv hc => h ⟨v, hv, hc⟩) (P457.ae_child hF))
  obtain ⟨k, q, hq, hvq⟩ := hc σ p hp
    ⟨(ht.1.trans hv.1).le, hv.2.trans_le (min_le_right _ _)⟩
  have hstart : t ≤ N.start (k :: σ) := by
    by_contra! h
    exact hno k q hq ⟨h, (hv.1.trans hvq.2).le⟩
  exact ⟨k, q, hq, hstart, hvq.1.trans_lt (hv.2.trans_le (min_le_left _ _))⟩

theorem rowProfile_left_value {N : Nest} {x : ℝ → ℝ} (hF : Fills N) (hT : Traces N x)
    {σ : List ℕ} {p : ℝ × (ℝ × ℝ)} (hp : N σ = some p) {t : ℝ}
    (ht : t ∈ Ioc (N.start σ) (N.start σ + p.2.2))
    (hno : ∀ k q, N (k :: σ) = some q →
      t ∉ Ioc (N.start (k :: σ)) (N.start (k :: σ) + q.2.2))
    (hL : Tendsto x (𝓝[<] t) (𝓝 (Function.leftLim x t))) :
    Function.leftLim x t = rowProfile N σ t := by
  have he : ∃ᶠ v in 𝓝[<] t, x v = rowProfile N σ v := by
    rw [frequently_iff]
    intro U hU
    obtain ⟨a, ha, hU⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hU
    obtain ⟨k, q, hq, hv⟩ := child_end_before hF hp ht hno ha
    exact ⟨_, hU hv, rowProfile_end hF hT hq⟩
  have hl := hL.sub ((rowProfile_continuous hF hp hno).tendsto.mono_left nhdsWithin_le_nhds)
  by_contra h
  obtain ⟨v, hv, hn⟩ := (he.and_eventually (hl.eventually_ne (sub_ne_zero.mpr h))).exists
  exact hn (sub_eq_zero.mpr hv)

end CriticalFK.P469

#print axioms CriticalFK.P469.rowProfile_left_value
