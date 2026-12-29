import CriticalFK.P2067Tree
import CriticalFK.P114Seam

/-! P2110, part 9: a rim is run through once: an arc between two fractions determines the fractions. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2110
open I01 P701 P598 P2067

/-- The path runs around once: only the ends 0 and 1 may coincide. -/
def Once (ρ : ℝ → ST1.Sphere) : Prop := ∀ c ∈ Ioo (0 : ℝ) 1, ∀ c' ∈ Icc (0 : ℝ) 1, ρ c = ρ c' → c = c'

/-- The fractions of an arc. -/
theorem Once.arc {ρ : ℝ → ST1.Sphere} (h : Once ρ) {A B C D : ℝ} (hA : 0 ≤ A) (hAB : A < B) (hB : B ≤ 1) (hC : 0 ≤ C) (hCD : C < D) (hD : D ≤ 1) (e : ρ '' Icc A B = ρ '' Icc C D) : A = C ∧ B = D := by
  have key : ∀ {A B C D : ℝ}, 0 ≤ A → A < B → B ≤ 1 → 0 ≤ C → D ≤ 1 → ρ '' Icc A B = ρ '' Icc C D → ∀ c ∈ Ioo (0 : ℝ) 1, c ∈ Icc A B → c ∈ Icc C D := fun {A B C D} _ _ _ hC hD e c hc hm => by
    have : ρ c ∈ ρ '' Icc C D := e ▸ mem_image_of_mem _ hm
    obtain ⟨c',h1,h2⟩ := this
    rw [h c hc c' ⟨hC.trans h1.1,h1.2.trans hD⟩ h2.symm]; exact h1
  have half : ∀ {A B C D : ℝ}, 0 ≤ A → A < B → B ≤ 1 → 0 ≤ C → C < D → D ≤ 1 → ρ '' Icc A B = ρ '' Icc C D → C ≤ A ∧ B ≤ D := fun {A B C D} hA hAB hB hC hCD hD e => by
    constructor
    · by_contra hn
      obtain ⟨c,h1,h2⟩ := exists_between (lt_min hAB (not_le.1 hn))
      have := key hA hAB hB hC hD e c ⟨hA.trans_lt h1,(h2.trans_le (min_le_left _ _)).trans_le hB⟩ ⟨h1.le,(h2.trans_le (min_le_left _ _)).le⟩
      exact absurd this.1 (not_le.2 (h2.trans_le (min_le_right _ _)))
    · by_contra hn
      obtain ⟨c,h1,h2⟩ := exists_between (max_lt hAB (not_le.1 hn))
      have := key hA hAB hB hC hD e c ⟨(hA.trans (le_max_left _ _)).trans_lt h1,h2.trans_le hB⟩ ⟨((le_max_left _ _).trans h1.le),h2.le⟩
      exact absurd this.2 (not_le.2 ((le_max_right _ _).trans_lt h1))
  have h1 := half hA hAB hB hC hCD hD e
  have h2 := half hC hCD hD hA hAB hB e.symm
  exact ⟨h2.1.antisymm h1.1,h1.2.antisymm h2.2⟩

variable {v : SurfaceInput} {D : K13.Data} {V : S12.Address → K13.Visit}

/-- **The rim of a fresh caller is run through once.** -/
theorem rim_once (F : P2036.TreeFacts v) (T : Toured v D V) {d : S12.Address} (hd : d = [] ∨ ∃ b n k τ c, d = kid b n ∧ BornAt v b n k τ ∧ nodeAt v d = some c ∧ c.2.1 = true) : Once (ringPath v D V d) := by
  have R := T.ready F
  obtain ⟨p,hw⟩ : ∃ p, Whole D (V d) p := by
    rcases hd with rfl | ⟨b,n,k,τ,c,rfl,h1,h2,h3⟩
    · exact ⟨_,whole_of T.tour.blue⟩
    · exact ⟨_,enters_kid F T h1 h2 h3⟩
  have hm := R.tour.met d
  obtain ⟨s,hs,H⟩ := (T.nice _ hm).disk
  have hf := P231.fits_slot (T.shown.charts _ hm)
  have in' : ∀ t, S04.boundaryLabel (K13.rim D.1 (V d).caller) (V d).touch t ∈ P223.cB := fun t => by
    rw [show P223.cB = closure IGBlueprint.D from rfl, show closure IGBlueprint.D = Metric.closedBall (0 : ℂ) 1 from closure_ball _ one_ne_zero]
    exact P1863.circle_closed (P91.label_mem _ hw.circle t)
  intro c hc c' hc' e
  obtain ⟨n,hn⟩ := P114.label_eq_int hs H hw.circle (hf.2 (in' _) (in' _) e)
  have hn' : |(n : ℝ)| < 1 := by
    rw [← hn, abs_lt]
    unfold P1480.turnTo
    split_ifs <;> constructor <;> linarith [hc.1,hc.2,hc'.1,hc'.2]
  have h0 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hn')
  rw [h0] at hn
  unfold P1480.turnTo at hn
  split_ifs at hn <;> simp at hn <;> linarith

end CriticalFK.P2110
