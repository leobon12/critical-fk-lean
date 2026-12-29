import CriticalFK.P2016Twins
import CriticalFK.P2016Along
import CriticalFK.P2016Place
import CriticalFK.P2016Parallel
import CriticalFK.P2088
import CriticalFK.P1925Plan

/-! P2016. **THE SAME SIDES OCCUR EVERYWHERE NEAR s** (`P1925.Gap3`): twins of all charts, with their code. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P2016
open I01 P1299 P1402 P1893
open P1302 (callers setTape)
open P1751 (requests)

/-- The text of `P1893.TwinCharts` without `IsProper`; the twin is of the same kind. -/
def TwinCharts (c : FiniteChartCode) (bound : ℕ) (P : ℕ → ℝ) (ok : ℕ → RawChartKey c → Prop) (V : Set ChartScales) (n₀ : ℕ) : Prop :=
  ∀ j ≥ n₀, ∀ m x, boundedChartMarks c bound m → Draft c (P j) m x → codeAt c (P j) m x = c →
    KeyFine c (P j) (keyOf c (P j) m x) → ok j (keyOf c (P j) m x) → keyScales c (P j) (keyOf c (P j) m x) ∈ V →
      ∀ j' ≥ n₀, ∀ k', KeyFine c (P j') k' → ok j' k' → keyScales c (P j') k' ∈ V →
        ∃ u' y, boundedChartMarks c bound (u',m.2) ∧ Draft c (P j') (u',m.2) y ∧ codeAt c (P j') (u',m.2) y = c ∧ keyOf c (P j') (u',m.2) y = k' ∧
          SameKind c (P j) m x (P j') (u',m.2) y

/-- **Twins of all charts.** -/
theorem twinAll (hB : Build) (hO : Order) (hS : Settle) : TwinAll :=
  twins_of P2088.Gap1_of P1987.keySound_of own_of marks_of names_of (legalFit_of sheets_of) T2093.Gap6_of T2094.Gap7_of T2095.Gap8_of hB hO hS

/-- Twins with the right code: the proof of `P1893.twin_charts`. -/
theorem twin_charts (hS : Settle) (hT : TwinAll) (hM : Matched) (hp : PortsSettle) (ht : TransportsSettle) :
    OnScales fun c bound P => ∃ ok : ℕ → RawChartKey c → Prop, Usual c P ok ∧ ∀ s, Generic c s →
      ∃ V, IsOpen V ∧ s ∈ V ∧ ∃ n₀, TwinCharts c bound P ok V n₀ := by
  intro c hc bound P hP hlim
  obtain ⟨ok1, a1, b1⟩ := hS c hc bound P hP hlim
  obtain ⟨ok2, a2, b2⟩ := hT c hc bound P hP hlim
  refine ⟨fun j k => ok1 j k ∧ ok2 j k, a1.and a2, fun s hs => ?_⟩
  obtain ⟨V0, hV0, hs0, n0, h0⟩ := b2 s hs
  have b1 := b1 s hs
  by_contra hno
  push Not at hno
  obtain ⟨B, hB⟩ := (𝓝 s).exists_antitone_basis
  have hV : ∀ n, IsOpen (interior (B n) ∩ V0) ∧ s ∈ interior (B n) ∩ V0 := fun n =>
    ⟨isOpen_interior.inter hV0, mem_interior_iff_mem_nhds.2 (hB.1.mem_of_mem trivial), hs0⟩
  have key : ∀ n : ℕ, ∃ (j : ℕ) (m : MosaicMarks) (x : PalmSample) (j' : ℕ) (u' : Seeds) (y : PalmSample),
      (n ≤ j ∧ boundedChartMarks c bound m ∧ Draft c (P j) m x ∧ codeAt c (P j) m x = c ∧ KeyFine c (P j) (keyOf c (P j) m x) ∧
        ok1 j (keyOf c (P j) m x) ∧ keyScales c (P j) (keyOf c (P j) m x) ∈ B n) ∧
      (n ≤ j' ∧ boundedChartMarks c bound (u', m.2) ∧ Draft c (P j') (u', m.2) y ∧ KeyFine c (P j') (keyOf c (P j') (u', m.2) y) ∧
        ok1 j' (keyOf c (P j') (u', m.2) y) ∧ keyScales c (P j') (keyOf c (P j') (u', m.2) y) ∈ B n) ∧
      SameKind c (P j) m x (P j') (u', m.2) y ∧
      ∀ z, Draft c (P j') (u', m.2) z → keyOf c (P j') (u', m.2) z = keyOf c (P j') (u', m.2) y → SameKind c (P j') (u', m.2) y (P j') (u', m.2) z → codeAt c (P j') (u', m.2) z ≠ c := by
    intro n
    have h1 := hno _ (hV n).1 (hV n).2 (max n n0)
    unfold TwinCharts at h1
    push Not at h1
    obtain ⟨j, hj, m, x, g1, g2, g3, g4, g5, g6, j', hj', k', g8, g9, g10, g11⟩ := h1
    obtain ⟨u', y, e1, e2, e3, e6⟩ := h0 j (le_trans (le_max_right _ _) hj) _ g4 g5.2 g6.2 m x g1 g2 g3 rfl j'
      (le_trans (le_max_right _ _) hj') k' g8 g9.2 g10.2
    refine ⟨j, m, x, j', u', y, ⟨le_trans (le_max_left _ _) hj, g1, g2, g3, g4, g5.1, interior_subset g6.1⟩,
      ⟨le_trans (le_max_left _ _) hj', e1, e2, e3 ▸ g8, e3 ▸ g9.1, e3 ▸ interior_subset g10.1⟩, e6, fun z z1 z2 z3 z4 => ?_⟩
    exact g11 u' z e1 z1 z4 (z2.trans e3) (e6.trans z3)
  choose J M X J' U Y k1 k2 k3 k4 using key
  have A : Approach c bound P ok1 s J M X := ⟨tendsto_atTop_mono (fun n => (k1 n).1) tendsto_id,
    fun i => ⟨(k1 i).2.1, (k1 i).2.2.1, (k1 i).2.2.2.2.1, (k1 i).2.2.2.2.2.1⟩, hB.tendsto fun i => (k1 i).2.2.2.2.2.2⟩
  have A' : Approach c bound P ok1 s J' (fun i => (U i, (M i).2)) Y := ⟨tendsto_atTop_mono (fun n => (k2 n).1) tendsto_id,
    fun i => ⟨(k2 i).2.1, (k2 i).2.2.1, (k2 i).2.2.2.1, (k2 i).2.2.2.2.1⟩, hB.tendsto fun i => (k2 i).2.2.2.2.2⟩
  obtain ⟨ψ, hψ, hk⟩ := kinds (c := c) bound (P ∘ J) M X fun i => (k1 i).2.1
  have F := b1 _ _ _ ((A.sub hψ).mix (A'.sub hψ)) (by
    have := alike_mix (c := c) (Q := P ∘ J ∘ ψ) (Q' := P ∘ J' ∘ ψ) (M := M ∘ ψ) (M' := (fun i => (U i, (M i).2)) ∘ ψ) (X := X ∘ ψ) (X' := Y ∘ ψ)
      hk fun i => k3 (ψ i)
    rw [← inter_comp P] at this
    exact this)
  rw [inter_comp P] at F
  obtain ⟨φ, hφ, u, hu, hL⟩ := hM c hc _ _ _ _ _ _ F
  have hθ : StrictMono (ψ ∘ φ) := hψ.comp hφ
  have A'' : Approach c bound P ok1 s (J' ∘ ψ ∘ φ) ((fun i => (U i, (M i).2)) ∘ ψ ∘ φ) (fun i => setTape (Y (ψ (φ i))) (u i)) := by
    have := A'.sub hθ
    refine ⟨this.late, fun i => ⟨(this.good i).1, (hu i).draft, ?_, ?_⟩, this.near.congr fun i => ?_⟩
    · have h1 := (this.good i).2.2.1
      have h2 := (hu i).key
      dsimp only [Function.comp_apply] at h1 h2 ⊢
      rw [h2]; exact h1
    · have h1 := (this.good i).2.2.2
      have h2 := (hu i).key
      dsimp only [Function.comp_apply] at h1 h2 ⊢
      rw [h2]; exact h1
    · have h2 := (hu i).key
      dsimp only [Function.comp_apply] at h2 ⊢
      rw [h2]
  have F' := b1 _ _ _ ((A.sub hθ).mix A'') (by
    have := alike_mix (c := c) (Q := P ∘ J ∘ ψ ∘ φ) (Q' := P ∘ J' ∘ ψ ∘ φ) (M := M ∘ ψ ∘ φ) (M' := (fun i => (U i, (M i).2)) ∘ ψ ∘ φ)
      (X := X ∘ ψ ∘ φ) (X' := fun i => setTape (Y (ψ (φ i))) (u i)) (fun i j => hk (φ i) (φ j)) fun i => (k3 (ψ (φ i))).trans (hu i).kind
    rw [← inter_comp P] at this
    exact this)
  rw [inter_comp P] at F'
  have hfix := code_settles hp ht hc F' hL
  have e : (fun j => codeAt c (inter (P ∘ J ∘ ψ ∘ φ) (P ∘ J' ∘ ψ ∘ φ) j) (inter (M ∘ ψ ∘ φ) ((fun i => (U i, (M i).2)) ∘ ψ ∘ φ) j)
      (inter (X ∘ ψ ∘ φ) (fun i => setTape (Y (ψ (φ i))) (u i)) j)) =
      inter (fun i => codeAt c (P (J (ψ (φ i)))) (M (ψ (φ i))) (X (ψ (φ i))))
        fun i => codeAt c (P (J' (ψ (φ i)))) (U (ψ (φ i)), (M (ψ (φ i))).2) (setTape (Y (ψ (φ i))) (u i)) := by
    funext i; unfold inter; split_ifs <;> rfl
  rw [e] at hfix
  obtain ⟨i, hi⟩ := (inter_fixed hfix).exists
  exact k4 (ψ (φ i)) _ (hu i).draft (hu i).key (hu i).kind (hi.symm.trans (k1 (ψ (φ i))).2.2.2.1)

/-- **`P1925.Gap3`.** -/
theorem Gap3_of : CriticalFK.P1925.Gap3 := by
  intro hB hO hS _ _ hM hp ht c hc bound P hP hlim
  obtain ⟨ok, h1, h2⟩ := twin_charts hS (twinAll hB hO hS) hM hp ht c hc bound P hP hlim
  refine ⟨ok, h1, fun s hs => ?_⟩
  obtain ⟨V, hV, hsV, n₀, h3⟩ := h2 s hs
  refine ⟨V, hV, hsV, n₀, fun j hj j' hj' k k' f o v f' o' v' σ m x g => ?_⟩
  obtain ⟨g1, g2, g3, rfl, rfl⟩ := g
  obtain ⟨u', y, e1, e2, e3, e4, e5⟩ := h3 j hj m x g1 g2 g3 f o v j' hj' k' f' o' v'
  exact ⟨(u', m.2), y, e1, e2, e3, e4, e5.side⟩

end CriticalFK.P2016
#print axioms CriticalFK.P2016.Gap3_of
