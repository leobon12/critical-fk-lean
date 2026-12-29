import CriticalFK.S17StatementsShortcuts

/-! P373: oriented coordinates of half-squares, and the continuous rectangle cut. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P373
open CriticalFK.S17

/-- Coordinate along the crossing direction, as a function of the displacement. -/
def al (e : Fin 4) (w : ℂ) : ℝ :=
  if e = 0 then w.re else if e = 1 then -w.re else if e = 2 then w.im else -w.im

def ac (e : Fin 4) (w : ℂ) : ℝ := if e < 2 then w.im else w.re

theorem along_eq (R : HalfRectangle) (z : ℂ) : R.along z = al R.direction (z - R.center) := rfl
theorem across_eq (R : HalfRectangle) (z : ℂ) : R.across z = ac R.direction (z - R.center) := rfl

theorem continuous_al (e : Fin 4) : Continuous (al e) := by
  unfold al; split_ifs <;> fun_prop

theorem continuous_ac (e : Fin 4) : Continuous (ac e) := by
  unfold ac; split_ifs <;> fun_prop

theorem al_sub (e : Fin 4) (u v : ℂ) : al e (u - v) = al e u - al e v := by
  unfold al; split_ifs <;> simp <;> ring

theorem ac_sub (e : Fin 4) (u v : ℂ) : ac e (u - v) = ac e u - ac e v := by
  unfold ac; split_ifs <;> simp

theorem al_zero (e : Fin 4) : al e 0 = 0 := by unfold al; split_ifs <;> simp

theorem ac_zero (e : Fin 4) : ac e 0 = 0 := by unfold ac; split_ifs <;> simp

theorem max_al_ac (e : Fin 4) (w : ℂ) : max |al e w| |ac e w| = max |w.re| |w.im| := by
  fin_cases e <;> simp [al, ac, max_comm]

theorem abs_al_le (e : Fin 4) (w : ℂ) : |al e w| ≤ max |w.re| |w.im| :=
  max_al_ac e w ▸ le_max_left _ _

theorem abs_ac_le (e : Fin 4) (w : ℂ) : |ac e w| ≤ max |w.re| |w.im| :=
  max_al_ac e w ▸ le_max_right _ _

theorem max_le_norm (w : ℂ) : max |w.re| |w.im| ≤ ‖w‖ :=
  max_le (Complex.abs_re_le_norm w) (Complex.abs_im_le_norm w)

theorem al_dist (e : Fin 4) (z u v : ℂ) : |al e (u - z) - al e (v - z)| ≤ dist u v := by
  rw [← al_sub, sub_sub_sub_cancel_right, dist_eq_norm]
  exact (abs_al_le e _).trans (max_le_norm _)

theorem ac_dist (e : Fin 4) (z u v : ℂ) : |ac e (u - z) - ac e (v - z)| ≤ dist u v := by
  rw [← ac_sub, sub_sub_sub_cancel_right, dist_eq_norm]
  exact (abs_ac_le e _).trans (max_le_norm _)

/-- A displacement is at most twice the larger oriented coordinate. -/
theorem norm_le_two (e : Fin 4) (w : ℂ) {m : ℝ} (h1 : |al e w| ≤ m) (h2 : |ac e w| ≤ m) :
    ‖w‖ ≤ 2 * m := by
  have h := max_al_ac e w
  have h3 : max |w.re| |w.im| ≤ m := h ▸ max_le h1 h2
  have := Complex.norm_le_abs_re_add_abs_im w
  have := (le_max_left _ _).trans h3
  have := (le_max_right _ _).trans h3
  linarith

theorem al_exit {z w : ℂ} {d : ℝ} (h : d ≤ squareAdvance z w) :
    d ≤ al (exitDirection z w d) (w - z) := by
  unfold squareAdvance at h
  unfold exitDirection
  split_ifs with h1 h2 h3
  · simpa [al] using h1
  · simp [al]; simp at h2; linarith
  · simpa [al] using h3
  · simp only [not_le] at h1 h2 h3
    have hr : |(w - z).re| < d := abs_lt.2 ⟨h2, h1⟩
    rcases le_max_iff.1 h with h | h
    · exact absurd h (not_le.2 hr)
    · rcases le_abs.1 h with h | h
      · exact absurd h (not_le.2 h3)
      · simpa [al] using h

theorem continuous_advance (γ : C(unitInterval, ℂ)) :
    Continuous fun t => squareAdvance (γ 0) (γ t) := by
  unfold squareAdvance; fun_prop

theorem mem_carrier {R : HalfRectangle} {z : ℂ} : z ∈ R.carrier ↔
    0 ≤ al R.direction (z - R.center) ∧ al R.direction (z - R.center) ≤ R.width ∧
      |ac R.direction (z - R.center)| ≤ R.width := Iff.rfl

theorem mem_face {R : HalfRectangle} {b : Bool} {z : ℂ} : z ∈ R.face b ↔
    z ∈ R.carrier ∧ al R.direction (z - R.center) = if b then R.width else 0 := Iff.rfl

/-- First clause of U9.rectangle-cut. -/
theorem continuous_cut (γ : C(unitInterval, ℂ)) (d : ℝ) (hd : 0 < d)
    (h : d ≤ squareAdvance (γ 0) (γ 1)) :
    let R := cutRectangle γ d
    let a := lastMidline γ d
    let b := firstSquareExit γ d
    a < b ∧ R.center = γ 0 ∧ R.width = d ∧
      γ a ∈ R.face false ∧ γ b ∈ R.face true ∧ γ '' Icc a b ⊆ R.carrier ∧
      ∀ t < b, squareAdvance (γ 0) (γ t) < d := by
  intro R a b
  have hc := continuous_advance γ
  have hbmem : d ≤ squareAdvance (γ 0) (γ b) :=
    (isClosed_le continuous_const hc).sInf_mem (s := {t | d ≤ squareAdvance (γ 0) (γ t)}) ⟨1, h⟩
  have hlt : ∀ t < b, squareAdvance (γ 0) (γ t) < d := by
    intro t ht
    by_contra h'
    exact absurd (sInf_le (show t ∈ {t | d ≤ squareAdvance (γ 0) (γ t)} from not_lt.1 h'))
      (not_le.2 ht)
  have h0 : squareAdvance (γ 0) (γ 0) = 0 := by simp [squareAdvance]
  have hb0 : (0 : unitInterval) < b := by
    refine lt_of_le_of_ne b.2.1 fun h' => ?_
    rw [← h', h0] at hbmem; linarith
  have hbeq : squareAdvance (γ 0) (γ b) = d := by
    refine le_antisymm ?_ hbmem
    have : Icc 0 b ⊆ {t | squareAdvance (γ 0) (γ t) ≤ d} := by
      rw [← closure_Ico hb0.ne]
      exact closure_minimal (fun t ht => (hlt t ht.2).le) (isClosed_le hc continuous_const)
    exact this ⟨hb0.le, le_rfl⟩
  have hle : ∀ t ≤ b, squareAdvance (γ 0) (γ t) ≤ d := fun t ht =>
    ht.lt_or_eq.elim (fun h => (hlt t h).le) fun h => h ▸ hbeq.le
  let e := exitDirection (γ 0) (γ b) d
  have hal : ∀ t, R.along (γ t) = al e (γ t - γ 0) := fun t => rfl
  have hac : ∀ t, R.across (γ t) = ac e (γ t - γ 0) := fun t => rfl
  have hca : Continuous fun t => al e (γ t - γ 0) := (continuous_al e).comp (by fun_prop)
  have hbal : al e (γ b - γ 0) = d :=
    le_antisymm ((le_abs_self _).trans ((abs_al_le e _).trans hbeq.le)) (al_exit hbmem)
  have hamem : a ≤ b ∧ al e (γ a - γ 0) = 0 :=
    ((isClosed_le continuous_id continuous_const).inter (isClosed_eq hca continuous_const)).sSup_mem
      (s := {t | t ≤ b ∧ al e (γ t - γ 0) = 0}) ⟨0, hb0.le, by simp [al_zero]⟩
  have hab : a < b := by
    refine lt_of_le_of_ne hamem.1 fun h' => ?_
    have := hamem.2; rw [h', hbal] at this; exact hd.ne' this
  have hpos : ∀ t ∈ Icc a b, 0 ≤ al e (γ t - γ 0) := by
    intro t ht
    by_contra hneg
    obtain ⟨τ, hτ, hτ0⟩ := intermediate_value_Icc ht.2 hca.continuousOn
      (show (0 : ℝ) ∈ _ from ⟨(not_le.1 hneg).le, by rw [hbal]; exact hd.le⟩)
    have h1 : τ ≤ a := le_sSup (show τ ∈ {t | t ≤ b ∧ al e (γ t - γ 0) = 0} from ⟨hτ.2, hτ0⟩)
    have h2 : t = a := le_antisymm (hτ.1.trans h1) ht.1
    rw [h2, hamem.2] at hneg; exact hneg le_rfl
  have hcar : ∀ t ∈ Icc a b, γ t ∈ R.carrier := fun t ht =>
    ⟨hpos t ht, (le_abs_self _).trans ((abs_al_le e _).trans (hle t ht.2)),
      (abs_ac_le e _).trans (hle t ht.2)⟩
  refine ⟨hab, rfl, rfl, ⟨hcar a ⟨le_rfl, hab.le⟩, ?_⟩, ⟨hcar b ⟨hab.le, le_rfl⟩, ?_⟩, ?_, hlt⟩
  · rw [ite_eq_right (by simp)]; exact hamem.2
  · rw [ite_eq_left rfl]; exact hbal
  · rintro _ ⟨t, ht, rfl⟩; exact hcar t ht

end CriticalFK.P373
