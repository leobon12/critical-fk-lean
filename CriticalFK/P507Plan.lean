import CriticalFK.P1257RedContact
import CriticalFK.P507Contact
import CriticalFK.P554

/-! Gaps: `RecurrenceGeneral` (deterministic, for every geometry) and `TipLinks` (finite geometry of one
drawing). `TipLinks` is a gap of this plan, no named step. The size of `ell` does not enter the
constants: `JoinReader` with `L < max 1 ell` makes a red tip constant (`small_reader`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P507
open I01 ST1 S19 P1257

/-- Contact of two interleaving separators, for one geometry (`I01.U10_10_intersections_real`). -/
def Contact (g : SegmentGeometry Sphere ℕ) : Prop :=
  ∀ e c scale T k N t₁ t₂ j₁ j₂ l₁ r₁ l₂ r₂,
    GoodWitness g e c scale T k N t₁ j₁ → GoodWitness g e c scale T k N t₂ j₂ →
    ComponentInterval g j₁ t₁ l₁ r₁ → ComponentInterval g j₂ t₂ l₂ r₂ →
    l₁ < l₂ → l₂ < r₁ → r₁ < r₂ →
    ∃ u ∈ (g.candidates j₁).vertices, ∃ v ∈ (g.candidates j₂).vertices, g.distance u v ≤ 1

theorem contact_of (h : I01.U10_10_intersections_real) (red : Bool) (ell : ℝ) (p : ℕ)
    (x : S03.Disk p × (ℕ → Bool)) : Contact (drawing red ell p x) := h red ell 0 p x

/-- A tip on the real part of a separator is close to every vertex of the separator. -/
def TipLink (g : SegmentGeometry Sphere ℕ) (L : ℝ) : Prop :=
  ∀ j t, ValidSeparator g (g.candidates j) → g.trajectory t ∈ (g.candidates j).realTrace →
    ∀ u ∈ (g.candidates j).vertices, g.distance (g.blue t) u ≤ separatorCost (g.candidates j) + L

/-- GAP. The deterministic argument of p. 178, one proof for every geometry with contact. Without
`TipLink` it is false (`H17.general_false`): `Contact` speaks of vertices, `JoinReader` of tips. -/
def RecurrenceGeneral : Prop :=
  ∀ ξ e c, e.Admissible ξ → c.Admissible → ∃ C > 0, ∃ J N₀ : ℕ,
    ∀ (g : SegmentGeometry Sphere ℕ) (T : ℕ) scale L k N,
    0 < T → g.lifetime ≤ T → 0 < scale → 1 ≤ L → N₀ ≤ N → Contact g → TipLink g L →
    JoinReader g L → BadTimeSuccess g e c scale T k N →
    Recurrence e C J scale L k N (joiningModulus g T)

/-- GAP. Finite geometry of one drawing: the corner read at a point of a half edge is joined to the
vertex of this half edge by one edge of the disk; then go along the path. -/
def TipLinks : Prop :=
  ∃ C₀ ≥ 1, ∀ red ell p x, TipLink (drawing red ell p x) (C₀ * max 1 ell)

/-- Two different corners, one of them red, are at distance at least `max 1 ell`. -/
theorem red_far {p : ℕ} {D : S03.Disk p} (J : JoinedDisk p D) (ell : ℝ) {u v : ℕ}
    (hu : 4*(J.index+1) ≤ u) (h : cornerOf J.sample u ≠ cornerOf J.sample v) :
    max 1 ell ≤ redDistance J ell u v := by
  have hn : ∀ d, cornerOf J.sample u ≠ bluePoint (representative J.sample.1) d := by
    intro d hd
    unfold cornerOf at hd
    rw [ite_eq_right (by omega)] at hd
    have h1 := (P266.corner_eq_iff _ (_, 2) ((d, false), 0)).1 hd
    simp [P266.label] at h1
  have h1 : (1:ℝ) ≤ max 1 ell := le_max_left _ _
  have step : ∀ y, cornerOf J.sample u ≠ y → max 1 ell ≤ stepCost J ell (cornerOf J.sample u) y := by
    intro y hy
    have : ¬ PrimalStep J (cornerOf J.sample u) y := fun ⟨d, hd, _⟩ => hn d hd
    unfold stepCost
    rw [ite_eq_right hy, ite_eq_right this]
    split_ifs
    · exact le_rfl
    · exact jumpCost_ge J ell
  refine le_ciInf fun l => ?_
  induction l with
  | nil => exact step _ h
  | cons a l ih =>
    by_cases ha : cornerOf J.sample u = a
    · subst ha; exact ih.trans (le_add_of_nonneg_left (stepCost_nonneg J ell _ _))
    · exact (step a ha).trans (le_add_of_nonneg_right (chainCost_nonneg (stepCost_nonneg J ell) _ _ _))

theorem reader_mono {g : SegmentGeometry Sphere ℕ} {L L' : ℝ} (h : JoinReader g L) (hL : L ≤ L') :
    JoinReader g L' :=
  ⟨h.1, h.2.1, h.2.2.1, fun u hu v hv huv => (h.2.2.2.1 u hu v hv huv).trans hL,
    fun j u v h1 h2 h3 => (h.2.2.2.2 j u v h1 h2 h3).trans (by linarith)⟩

theorem dist_nonneg' {g : SegmentGeometry Sphere ℕ} {L : ℝ} (h : JoinReader g L) (u v : ℕ) :
    0 ≤ g.distance u v := by
  have h1 := h.1 u v u
  rw [h.2.2.1, h.2.1 v u] at h1; linarith

theorem modulus_nonneg {g : SegmentGeometry Sphere ℕ} {L : ℝ} (h : JoinReader g L) (T : ℝ) (N : ℕ) :
    0 ≤ joiningModulus g T N :=
  Real.sSup_nonneg (by rintro r ⟨u, -, v, -, -, rfl⟩; exact dist_nonneg' h _ _)

theorem unit_const {X : Type*} {f : ℝ → X} {l : ℝ}
    (h : ∀ u ∈ Icc 0 l, ∀ v ∈ Icc 0 l, |u-v| ≤ 1 → f u = f v) : ∀ u ∈ Icc 0 l, f u = f 0 := by
  have key : ∀ n : ℕ, ∀ u ∈ Icc 0 l, u ≤ n → f u = f 0 := by
    intro n
    induction n with
    | zero => intro u hu hn; rw [le_antisymm (by simpa using hn) hu.1]
    | succ n ih =>
      intro u hu hn
      have h0 : (0:ℝ) ∈ Icc 0 l := ⟨le_rfl, hu.1.trans hu.2⟩
      by_cases h1 : u ≤ 1
      · exact h u hu 0 h0 (by rw [sub_zero, abs_of_nonneg hu.1]; exact h1)
      · push_cast at hn
        have hm : u - 1 ∈ Icc 0 l := ⟨by linarith, by linarith [hu.2]⟩
        exact (h u hu _ hm (by norm_num)).trans (ih _ hm (by linarith))
  exact fun u hu => key ⌈u⌉₊ u hu (Nat.le_ceil u)

/-- **`ell` does not matter**: if the join reader of a red drawing holds with `L < max 1 ell`, then
the tip reader never moves. -/
theorem small_reader {ell L : ℝ} {p : ℕ} {x : S03.Disk p × (ℕ → Bool)}
    (h : JoinReader (drawing true ell p x) L) (hL : L < max 1 ell) (T : ℝ) (N : ℕ) :
    joiningModulus (drawing true ell p x) T N ≤ 0 := by
  unfold drawing at h ⊢
  cases hj : joinedAt true x.1 with
  | none =>
    refine Real.sSup_le ?_ le_rfl
    rintro r ⟨u, -, v, -, -, rfl⟩
    exact le_rfl
  | some J =>
    simp only [hj] at h ⊢
    have hc := unit_const (f := fun t => cornerOf J.sample ((geometryOf J true ell x.2).blue t)) (l := (geometryOf J true ell x.2).lifetime)
      (fun u hu v hv huv => by
        by_contra hne
        exact absurd (h.2.2.2.1 u hu v hv huv) (not_le.2 (hL.trans_le (red_far J ell
          (Nat.le_add_right _ _) hne))))
    refine Real.sSup_le ?_ le_rfl
    rintro r ⟨u, hu, v, hv, -, rfl⟩
    have e : cornerOf J.sample ((geometryOf J true ell x.2).blue u) =
        cornerOf J.sample ((geometryOf J true ell x.2).blue v) := (hc u hu).trans (hc v hv).symm
    change redDistance J ell _ _ ≤ 0
    unfold redDistance
    rw [e, chainDist_self (stepCost_nonneg J ell) (stepCost_self J ell)]

/-- The coloured recurrence, for every `ell` and with constants which do not depend on it. -/
theorem U10_10_recurrence_real_plan (h : RecurrenceGeneral) (ht : TipLinks)
    (hc : I01.U10_10_intersections_real) : I01.U10_10_recurrence_real := by
  obtain ⟨C₀, hC₀, ht⟩ := ht
  intro red ξ e c he hb
  obtain ⟨C, hC, J, N₀, h⟩ := h ξ e c he hb
  refine ⟨C * C₀, by positivity, J, N₀, fun ell p x scale L k N hs hL hN hj hbad => ?_⟩
  have hexp : ∀ y : ℝ, 0 < Real.exp y := Real.exp_pos
  have hJ : ∀ n, 0 ≤ joiningModulus (drawing red ell p x) (F14.segmentBudget p) n :=
    modulus_nonneg hj _
  have main : TipLink (drawing red ell p x) (C₀ * L) →
      Recurrence e (C * C₀) J scale L k N
        (joiningModulus (drawing red ell p x) (F14.segmentBudget p)) := by
    intro hl
    have h1 := h (drawing red ell p x) (F14.segmentBudget p) scale (C₀ * L) k N
      (F14.segmentBudget_pos p) (P554.lifetime_le p x) hs (by nlinarith) hN (contact_of hc red ell p x) hl
      (reader_mono hj (by nlinarith)) hbad
    unfold Recurrence at h1 ⊢
    have a1 := mul_le_mul_of_nonneg_right hC₀ (mul_nonneg hC.le (hJ (⌊e.a*N⌋₊ - J)))
    have a2 := mul_le_mul_of_nonneg_right hC₀ (mul_nonneg (mul_pos hC
      (hexp (e.tau*(e.b-1)*N))).le (hJ (⌊e.b*N⌋₊ - J)))
    have a3 := mul_le_mul_of_nonneg_right hC₀ (mul_pos (mul_pos hC (hexp ((e.b-1)*N)))
      (mul_pos hs (hexp (-e.s*(k+N))))).le
    linarith
  cases red with
  | false =>
    refine main fun j t h1 h2 u hu => ((ht false 1 p x) j t h1 h2 u hu).trans ?_
    rw [max_self]
    change separatorCost ((drawing false ell p x).candidates j) + _ ≤ _
    gcongr
  | true =>
    by_cases hl : max 1 ell ≤ L
    · exact main fun j t h1 h2 u hu => ((ht true ell p x) j t h1 h2 u hu).trans (by gcongr)
    · unfold Recurrence
      refine (small_reader hj (not_le.1 hl) _ _).trans ?_
      have := hJ (⌊e.a*N⌋₊ - J); have := hJ (⌊e.b*N⌋₊ - J)
      positivity

end CriticalFK.P507
#print axioms CriticalFK.P507.U10_10_recurrence_real_plan
