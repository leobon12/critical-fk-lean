import CriticalFK.P2022Squeeze
import CriticalFK.P1925Words

/-! P2022: the limit for one choice of sides, near one typical scale. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P2022
open I01 P1402 P1925
open P1302 (callers readsTarget)
open P1751 (rimLen hiddenMass)
open P1893 (Generic Draft Loose SameKind codeAt keyOf)
open H22 (layout markCell hiddenOf)

variable {c : FiniteChartCode}

/-- The claim of `LocalSum` for the hidden data with the sides σ. -/
def SideSum (c : FiniteChartCode) (bound : ℕ) (P : ℕ → ℝ) (ok : ℕ → RawChartKey c → Prop) (s : ChartScales) (σ : List (List F14.Side)) : Prop :=
  ∃ (V : Set ChartScales) (F : ChartScales → ℝ), IsOpen V ∧ s ∈ V ∧ ContinuousOn F V ∧ (∀ s' ∈ V, 0 ≤ F s') ∧
    ∀ s' ∈ V, ∀ δ > 0, NearAt c P ok s' fun j k => ∀ m ∈ markCell c bound (P j) k, ∑' z : withSides c (P j) m k σ, hiddenMass c z ≠ ∞ ∧
      |(∑' z : withSides c (P j) m k σ, hiddenMass c z).toReal - F (keyScales c (P j) k)| ≤ δ

theorem good_of {bound : ℕ} {P : ℝ} (hP : 0 < P) {m : MosaicMarks} {k : RawChartKey c} (hm : boundedChartMarks c bound m) {x : PalmSample}
    (h : H22.Live c P m x) (hk : rawChartKey c x P m = k) :
    ∃ y, Good c bound P k m (sides c P m y) y ∧ H22.hidden c P m y = H22.hidden c P m x := by
  obtain ⟨y, h5, h6⟩ := P1893.draft_of hP h
  have F := P1893.full_of h.1 h5
  exact ⟨y, ⟨hm, h6, h5.1.1.2, F.key_eq.symm.trans hk, rfl⟩, F.hidden_eq.symm⟩

theorem cell_good {bound : ℕ} {P : ℝ} (hP : 0 < P) {m : MosaicMarks} {k : RawChartKey c} (hm : m ∈ markCell c bound P k) :
    ∃ σ y, Good c bound P k m σ y := by
  obtain ⟨x, hx, hl⟩ : ∃ x, x ∈ H22.mapsAt c P k m ∧ H22.Live c P m x := by
    by_contra hno
    push Not at hno
    refine hm.2 (measure_mono_null (fun x hx => ?_) (H22.ae_live (c := c) (P := P) (m := m)))
    exact ⟨hx.1, hno x hx⟩
  obtain ⟨y, hy, -⟩ := good_of hP hm.1 hl hx.2
  exact ⟨_, y, hy⟩

/-- The limit law of the letters. -/
def law (D : Data c) (e : S12.Address → ℕ → ℝ) (b : D.Birth) (a : Option (Fin D.q)) : ℝ := cellLaw D.q (D.n b) (e b) a

/-- Order of the ends of the cells. -/
def Ordered (D : Data c) (e : S12.Address → ℕ → ℝ) : Prop := ∀ b, 0 < D.n b ∧ e b 0 = 0 ∧ ∀ i < D.n b, e b i < e b (i + 1)

theorem law_law {D : Data c} {e : S12.Address → ℕ → ℝ} (h : Ordered D e) : IsLaw (law D e) := fun b =>
  cellLaw_law (D.hn b b.2.1) (h b).2.1 (h b).1 (h b).2.2

theorem law_pos {D : Data c} {e : S12.Address → ℕ → ℝ} (h : Ordered D e) (b : D.Birth) : ∀ z ∈ D.Z b, 0 < law D e b (some z) := by
  intro z hz
  have h1 := (Finset.mem_filter.1 hz).2.1
  simp only [law, cellLaw, h1, ite_true]
  exact div_pos (by linarith [(h b).2.2 _ h1]) (end_pos (h b).2.1 (h b).1 (h b).2.2)

theorem late_all {D : Data c} : ∀ w ∈ D.L₀ ∪ D.L₁, Late D.M D.Z w := fun _ hw => hw.elim D.late₀ fun h => h.1

/-- Words with a letter `none` have no mass in the limit. -/
theorem limit_eq {D : Data c} (e : S12.Address → ℕ → ℝ) : ∑' w : (D.L₀ ∪ D.L₁ : Set _), wordMass (law D e) w.1 = ∑' w : D.L₀, wordMass (law D e) w.1 := by
  rw [tsum_subtype (D.L₀ ∪ D.L₁) (wordMass (law D e)), tsum_subtype D.L₀ (wordMass (law D e))]
  refine tsum_congr fun w => ?_
  by_cases h0 : w ∈ D.L₀
  · rw [indicator_of_mem h0, indicator_of_mem (.inl h0)]
  · rw [indicator_of_notMem h0]
    by_cases h1 : w ∈ D.L₁
    · rw [indicator_of_mem (.inr h1)]
      obtain ⟨b, hb⟩ := h1.2
      exact Finset.prod_eq_zero (Finset.mem_univ b) (List.prod_eq_zero (List.mem_map.2 ⟨none, hb, rfl⟩))
    · rw [indicator_of_notMem fun h => h.elim h0 h1]

/-- The two sums over words are near to the limit. -/
theorem sums_near {D : Data c} {e : S12.Address → ℕ → ℝ} (h : Ordered D e) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ p, IsLaw p →
    (∀ b a, |p b a - law D e b a| ≤ δ) → ∀ L, (L = D.L₀ ∨ L = D.L₀ ∪ D.L₁) →
      Summable (fun w : L => wordMass p w.1) ∧ |∑' w : L, wordMass p w.1 - ∑' w : D.L₀, wordMass (law D e) w.1| ≤ ε := by
  obtain ⟨δ, h1, h2⟩ := wordSums D.Birth D.q D.M D.Z (law D e) (law_law h) (law_pos h) ε hε
  refine ⟨δ, h1, fun p hp hd L hL => ?_⟩
  rcases hL with rfl | rfl
  · exact h2 p hp hd _ fun w hw => D.late₀ hw
  · rw [← limit_eq]
    exact h2 p hp hd _ late_all

theorem mass_nonneg {D : Data c} {p : D.Birth → Option (Fin D.q) → ℝ} (hp : IsLaw p) (w : D.Birth → List (Option (Fin D.q))) : 0 ≤ wordMass p w :=
  Finset.prod_nonneg fun b _ => List.prod_nonneg fun r hr => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 hr; exact (hp b).1 a

/-- The limit law depends continuously on the scale. -/
theorem law_near {D : Data c} {V : Set ChartScales} (oV : IsOpen V) {e : S12.Address → ℕ → ChartScales → ℝ} (ce : ∀ b i, ContinuousOn (e b i) V)
    (he : ∀ s ∈ V, Ordered D fun b i => e b i s) {s : ChartScales} (hs : s ∈ V) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s' in 𝓝 s, ∀ b a, |law D (fun b i => e b i s') b a - law D (fun b i => e b i s) b a| ≤ δ := by
  refine eventually_all.2 fun b => eventually_all.2 fun a => ?_
  have hc : ContinuousAt (fun s' => law D (fun b i => e b i s') b a) s := by
    have h1 : ∀ i, ContinuousAt (e b i) s := fun i => (ce b i).continuousAt (oV.mem_nhds hs)
    cases a with
    | none => exact continuousAt_const
    | some i =>
      simp only [law, cellLaw]
      split_ifs
      · exact ((h1 _).sub (h1 _)).div (h1 _) (end_pos (e := fun i => e b i s) (he s hs b).2.1 (he s hs b).1 (he s hs b).2.2).ne'
      · exact continuousAt_const
  exact (Metric.tendsto_nhds.1 hc δ hδ).mono fun s' h => by rw [← Real.dist_eq]; exact h.le

/-- From two real bounds to the claim. -/
theorem between {A B F ε : ℝ} {a : ℝ≥0∞} (hB : 0 ≤ B) (h1 : ENNReal.ofReal A ≤ a) (h2 : a ≤ ENNReal.ofReal B) (h3 : |A - F| ≤ ε) (h4 : |B - F| ≤ ε) :
    a ≠ ∞ ∧ |a.toReal - F| ≤ ε := by
  have ha : a ≠ ∞ := (h2.trans_lt ENNReal.ofReal_lt_top).ne
  have h5 : A ≤ a.toReal := (ENNReal.ofReal_le_iff_le_toReal ha).1 h1
  have h3 := abs_le.1 h3
  have h4 := abs_le.1 h4
  have h6 : a.toReal ≤ B := ENNReal.toReal_le_of_le_ofReal hB h2
  exact ⟨ha, abs_le.2 ⟨by linarith [h3.1], by linarith [h4.2]⟩⟩

end CriticalFK.P2022
