import CriticalFK.S06StatementsImages

/-! P121: `U4_7_images`. Two branches of the network with tolerance give endpoints at distance at
least ε/2 whose interior distance is at most t/4 + 2η; the last clause of `InteriorMetric` gives one
path between them. -/

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical

namespace CriticalFK.P121
open CriticalFK.S06

/-- The trivial partition. -/
theorem dist_le_length (D : ℂ → ℂ → ℝ≥0∞) (p : ℝ → ℂ) {a b : ℝ} (h : a ≤ b) :
    D (p a) (p b) ≤ length D p a b := by
  let t : ℕ → ℝ := fun n => if n = 0 then a else b
  have ht : Monotone t := by
    refine monotone_nat_of_le_succ fun n => ?_
    by_cases hn : n = 0 <;> simp [t, hn, h]
  have := le_iSup_of_le (f := fun n : ℕ => ⨆ (t : ℕ → ℝ) (_ : Monotone t) (_ : t 0 = a)
    (_ : t n = b), ∑ i ∈ Finset.range n, D (p (t i)) (p (t (i + 1)))) 1
    (le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le (by simp [t])
      (le_iSup_of_le (by simp [t]) le_rfl))))
  refine le_trans ?_ this
  simp [t]

theorem length_le_weighted (D : ℂ → ℂ → ℝ≥0∞) (p : ℝ → ℂ) :
    length D p 0 1 ≤ weightedLength D (fun _ => 1) p := by
  let t : ℕ → ℝ := fun n => if n = 0 then 0 else 1
  have ht : Monotone t := by
    refine monotone_nat_of_le_succ fun n => ?_
    by_cases hn : n = 0 <;> simp [t, hn]
  have := le_iSup_of_le (f := fun n : ℕ => ⨆ (t : ℕ → ℝ) (_ : Monotone t) (_ : t 0 = 0)
    (_ : t n = 1), ∑ i ∈ Finset.range n,
      (⨅ u ∈ Icc (t i) (t (i + 1)), (fun _ : ℂ => (1 : ℝ≥0∞)) (p u)) *
        length D p (t i) (t (i + 1))) 1
    (le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le (by simp [t])
      (le_iSup_of_le (by simp [t]) le_rfl))))
  refine le_trans ?_ this
  rw [Finset.sum_range_one]
  have h1 : (1 : ℝ≥0∞) ≤ ⨅ u ∈ Icc (t 0) (t (0 + 1)), (fun _ : ℂ => (1 : ℝ≥0∞)) (p u) :=
    le_iInf₂ fun _ _ => le_rfl
  calc length D p 0 1 = 1 * length D p (t 0) (t (0 + 1)) := by simp [t]
    _ ≤ _ := mul_le_mul_left h1 _

/-- The deterministic step. -/
theorem lowerCost_le {U A : Set ℂ} {D : ℂ → ℂ → ℝ≥0∞} {T : ℝ≥0∞} {ε t : ℝ} (hε : 0 < ε)
    (ht : 0 < t) (hD : InteriorMetric U D) (hN : NetworkBound U D (fun _ => 1) id A T)
    (hA : ENNReal.ofReal ε ≤ Metric.ediam A) (hT : T ≤ ENNReal.ofReal (t / 8)) :
    lowerCost U D (ε / 2) ≤ ENNReal.ofReal t := by
  obtain ⟨-, -, hsymm, htri, -, -, hinf⟩ := hD
  obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ A, ∃ b ∈ A, 3 * ε / 4 < dist a b := by
    by_contra hcon
    push Not at hcon
    have h1 : Metric.ediam A ≤ ENNReal.ofReal (3 * ε / 4) := Metric.ediam_le fun x hx y hy => by
      rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hcon x hx y hy)
    have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hA.trans h1)
    linarith
  set η := min (ε / 8) (t / 8) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨v, hv, p, hp⟩ := hN 2 ![a, b] (by intro i; fin_cases i <;> simp [ha, hb]) η hη0
  have key : ∀ i, D v ((p i).1 1) ≤ ENNReal.ofReal (t / 4) := by
    intro i
    obtain ⟨h0, -, hw⟩ := hp i
    calc D v ((p i).1 1) = D ((p i).1 0) ((p i).1 1) := by rw [h0]
      _ ≤ length D (p i).1 0 1 := dist_le_length D _ zero_le_one
      _ ≤ _ := length_le_weighted D _
      _ ≤ T + ENNReal.ofReal η := hw
      _ ≤ ENNReal.ofReal (t / 8) + ENNReal.ofReal (t / 8) :=
        add_le_add hT (ENNReal.ofReal_le_ofReal (min_le_right _ _))
      _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have hU : ∀ i, (p i).1 1 ∈ U := fun i => (p i).2 1 ⟨zero_le_one, le_rfl⟩
  have hx := (hp 0).2.1
  have hy := (hp 1).2.1
  simp only [id, Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
  set x := (p 0).1 1
  set y := (p 1).1 1
  have hxy : ε / 2 ≤ dist x y := by
    have h1 : dist a b ≤ dist a x + dist x y + dist y b := dist_triangle4 _ _ _ _
    have h2 : η ≤ ε / 8 := min_le_left _ _
    rw [dist_comm a x] at h1
    linarith
  have hDxy : D x y < ENNReal.ofReal t := by
    calc D x y ≤ D x v + D v y := htri x (hU 0) v hv y (hU 1)
      _ ≤ ENNReal.ofReal (t / 4) + ENNReal.ofReal (t / 4) :=
        add_le_add (by rw [hsymm x (hU 0) v hv]; exact key 0) (key 1)
      _ = ENNReal.ofReal (t / 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff ht).2 (by linarith)
  rw [hinf x (hU 0) y (hU 1)] at hDxy
  simp only [iInf_lt_iff] at hDxy
  obtain ⟨q, hq0, hq1, hq⟩ := hDxy
  refine (iInf₂_le q ?_).trans hq.le
  calc ENNReal.ofReal (ε / 2) ≤ edist x y := by
        rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hxy
    _ ≤ _ := Metric.edist_le_ediam_of_mem
        (show x ∈ q.1 '' Icc 0 1 from ⟨0, ⟨le_rfl, zero_le_one⟩, hq0⟩)
        (show y ∈ q.1 '' Icc 0 1 from ⟨1, ⟨zero_le_one, le_rfl⟩, hq1⟩)

theorem U4_7_images_of : CriticalFK.S06.U4_7_images := by
  intro Ω _ P U D L A T hD _ ε hε hL hN t ht
  have h : ∀ᵐ ω ∂P, (∃ i, ENNReal.ofReal ε ≤ Metric.ediam (A i ω)) →
      L ω ≤ ENNReal.ofReal t ∨ ∃ i, ENNReal.ofReal (t / 8) < T i ω := by
    filter_upwards [hD, hL.2, hN] with ω h1 h2 h3
    rintro ⟨i, hi⟩
    by_cases hT : ENNReal.ofReal (t / 8) < T i ω
    · exact Or.inr ⟨i, hT⟩
    · exact Or.inl (h2.2.trans (lowerCost_le hε ht h1 (h3 i) hi (not_lt.1 hT)))
  refine ⟨h, le_trans (measure_mono_ae ?_) (measure_union_le _ _)⟩
  filter_upwards [h] with ω hω
  exact hω

end CriticalFK.P121
