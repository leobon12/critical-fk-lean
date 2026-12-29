import CriticalFK.P526Short
import CriticalFK.P526Tree
import CriticalFK.P1259Count
import CriticalFK.P70Units

/-! P526: in a critical disk whose perimeter is in a window, with high probability no node of the
balanced recursion above a fixed macroscopic level has a word shorter than ρ times its budget. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal Classical
namespace CriticalFK.P526
open F14 S19

theorem ShortNode.mono {ρ m m' : ℝ} (h : m' ≤ m) {s : RecursionTree} (hs : ShortNode ρ m s) : ShortNode ρ m' s := by
  obtain ⟨q, w, ts⟩ := s
  exact ⟨h.trans_lt hs.1, hs.2⟩

/-- The recursion tree in a window: P10.6 (first crossing, band counts) and the word estimate. -/
theorem tree_lifetimes (hP : S19.P10_6) {a b w : ℝ} (ha : 0 < a) (hab : a ≤ b) (hw : 0 < w) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ᶠ n in atTop, ∀ p, PerimeterWindow a b n p →
      treeLaw p {t | ∃ α s, nodeAt α t = some s ∧ ShortNode ρ (w * S03.B n) s} ≤ ENNReal.ofReal η := by
  obtain ⟨C, hbC, hC⟩ := hP.1 a b ha hab (η/2) (half_pos hη)
  have hC0 : 0 < C := ha.trans_le (hab.trans hbC.le)
  obtain ⟨δ₀, hδ₀, h2⟩ := hP.2.1 a b C ha hab hbC
  obtain ⟨A, hA, h2⟩ := h2 (δ₀/2) ⟨half_pos hδ₀, half_lt_self hδ₀⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, C * Real.exp (-(K+1:ℝ)) ≤ w := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)).const_mul C
    rw [mul_zero] at h
    exact (h.eventually (ge_mem_nhds hw)).exists
  set S : ℝ := ∑ k ∈ Finset.range (K+1), A * Real.exp ((2 + δ₀/2) * k)
  have hS : 0 < S := Finset.sum_pos (fun k _ => by positivity) ⟨0, by simp⟩
  obtain ⟨D, hD, h3⟩ := short_words
  set ρ := min 1 (η / (2 * D * S))
  have hρ : 0 < ρ := lt_min one_pos (by positivity)
  have hρS : D * ρ * S ≤ η/2 := by
    have h : ρ ≤ η / (2 * D * S) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h3 ρ hρ (min_le_left _ _))
  refine ⟨ρ, hρ, ?_⟩
  have hBt : ∀ᶠ n in atTop, (N:ℝ) / (C * Real.exp (-(K+1:ℝ))) + 1 ≤ S03.B n := P70.B_tendsto.eventually_ge_atTop _
  filter_upwards [hC C le_rfl, h2, hBt] with n hC h2 hB p hp
  have hu : 0 < C * Real.exp (-(K+1:ℝ)) := by positivity
  have hB0 : 0 < S03.B n := by
    have : 0 ≤ (N:ℝ) / (C * Real.exp (-(K+1:ℝ))) := by positivity
    linarith
  set P := C * S03.B n
  have hP0 : 0 < P := by positivity
  have hm : P * Real.exp (-(K+1:ℝ)) ≤ w * S03.B n := by
    calc _ = C * Real.exp (-(K+1:ℝ)) * S03.B n := by ring
      _ ≤ _ := by gcongr
  have hNP : (N:ℝ) ≤ P * Real.exp (-(K+1:ℝ)) := by
    have h := (div_le_iff₀ hu).mp ((le_add_of_nonneg_right zero_le_one).trans hB)
    calc _ ≤ _ := h
      _ = _ := by ring
  have h5 := short_nodes (ρ := ρ) (ε := D * ρ) hP0 K (fun q hq => hN q (by exact_mod_cast (hNP.trans hq.le))) p hp.1
  have hsub : {t | ∃ α s, nodeAt α t = some s ∧ ShortNode ρ (w * S03.B n) s} ⊆
      {t | ∃ α, FirstCrossing P t α} ∪
      {t | ∃ α s, nodeAt α t = some s ∧ BeforeCrossing P t α ∧ ShortNode ρ (P * Real.exp (-(K+1:ℝ))) s} := by
    rintro t ⟨α, s, hs, hsh⟩
    by_cases h : BeforeCrossing P t α
    · exact Or.inr ⟨α, s, hs, h, hsh.mono hm⟩
    · exact Or.inl (P1259.crossing_exists (by rw [hs]; exact Option.some_ne_none s) h)
  have h6 : ENNReal.ofReal (D * ρ) * ∑ k ∈ Finset.range (K+1), ∫⁻ t, bandCount P k t ∂ treeLaw p ≤
      ENNReal.ofReal (η/2) := by
    calc _ ≤ ENNReal.ofReal (D * ρ) * ENNReal.ofReal S := by
          gcongr
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
          exact Finset.sum_le_sum fun k _ => h2 p hp k
      _ = ENNReal.ofReal (D * ρ * S) := (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hρS
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add (hC p hp) (h5.trans h6)).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- Codes with a node above the level `m` whose word is shorter than `ρ` times its budget. -/
def ShortCode (ρ m : ℝ) : Set DiskCode :=
  {d | ∃ e ∈ P1259.codeNodes (d.nodes+1) d, m < e.perimeter ∧
    ((balancedSegment e).word.length : ℝ) < ρ * segmentBudget e.perimeter}

/-- Every code of the recursion list is a node of the recursion tree. -/
theorem code_node (fuel : ℕ) : ∀ d : DiskCode, d.WellFormed → ∀ e ∈ P1259.codeNodes fuel d,
    e.WellFormed ∧ ∃ α, nodeAt α (I01.diskRecursion d) = some (I01.diskRecursion e) := by
  induction fuel with
  | zero => intro d _ e he; simp [P1259.codeNodes] at he
  | succ fuel ih =>
    intro d hd e he
    rw [P1259.codeNodes, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨hd, [], rfl⟩
    · obtain ⟨c, hc, he⟩ := List.mem_flatMap.mp he
      obtain ⟨h1, α, h2⟩ := ih c (P504.children_wf hd hc) e he
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc
      refine ⟨h1, i :: α, ?_⟩
      rw [P504.recursion_eq d hd, P390.nodeAt_cons, List.getElem?_map, hi]
      exact h2

theorem disk_lifetimes (hP : S19.P10_6) {a b w : ℝ} (ha : 0 < a) (hab : a ≤ b) (hw : 0 < w) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ᶠ n in atTop, ∀ p, PerimeterWindow a b n p →
      I01.diskLaw p {x | I01.diskCode x.1 x.2 ∈ ShortCode ρ (w * S03.B n)} ≤ ENNReal.ofReal η := by
  obtain ⟨ρ, hρ, h⟩ := tree_lifetimes hP ha hab hw hη
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [h] with n h p hp
  refine le_trans ?_ (h p hp)
  rw [← P504.recursion_law p]
  refine le_trans (measure_mono ?_) (Measure.le_map_apply
    (P504.realization_measurable P503.DiskEncoding_of p).2.1.aemeasurable _)
  rintro x ⟨e, he, h1, h2⟩
  obtain ⟨hwf, α, hα⟩ := code_node _ _ (P503.DiskEncoding_of.1 _ x.1 x.2).1 e he
  refine ⟨α, _, hα, ?_⟩
  rw [P504.recursion_eq e hwf]
  exact ⟨h1, h2⟩

end CriticalFK.P526
