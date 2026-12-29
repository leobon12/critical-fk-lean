import CriticalFK.P1160Good
import CriticalFK.P1160Conv

/-! P1160: the nodes of the limit tree of the maps with n edges are good: almost sure facts about
one node carry over from the pair of fans. -/
noncomputable section
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1160
open S48 I01 S03 P659 P1153

/-- The value at one address. -/
def val (L : PrimaryLimit) (A : S12.Address) : ℝ × Part := (L.perimeter [], part (P661.nodePart (L.tree A)))

theorem perimeter_start (L : PrimaryLimit) : L.perimeter [] = P1311.start (L.tree []) := by
  unfold PrimaryLimit.perimeter PrimaryLimit.node P1311.start
  cases L.tree [] <;> rfl

theorem val_measurable {Ω : Type} [MeasurableSpace Ω] {L : Ω → PrimaryLimit} (h : Measurable fun ω => (L ω).tree) (A : S12.Address) :
    Measurable fun ω => val (L ω) A := by
  unfold val
  simp only [perimeter_start]
  exact (P1311.start_measurable.comp ((measurable_pi_apply []).comp h)).prodMk
    (part_continuous.measurable.comp (P661.nodePart_continuous.measurable.comp ((measurable_pi_apply A).comp h)))

/-- Free pairs along a subsequence of given scales, with good limits. -/
theorem free_exists (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (P : ℕ → ℝ) (hP : ∀ j, 0 < P j)
    (hPl : Tendsto P atTop atTop) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ (Y : Type) (_ : MeasurableSpace Y) (p : PrimaryData Y), p.scale = P ∘ s ∧
      IsProbabilityMeasure p.law ∧ (∀ j, Measurable (p.finite j) ∧ p.law.map (p.finite j) = pairLaw (p.scale j)) ∧
      Measurable (fun y => (p.limit y).tree) ∧
      ∀ᵐ y ∂p.law, (∀ a, Tendsto (fun j => finitePrimary (p.finite j y) (p.scale j) (pairAreaUnit (p.scale j)) a) atTop (𝓝 ((p.limit y).tree a))) ∧
        ∀ A, Good (val (p.limit y) A) := by
  replace h3 := P660.Placement_of h3
  obtain ⟨Ω, i1, i2, T, hT, hF⟩ := h1
  obtain ⟨Z, i3, i4, Φ, h0, h⟩ := P652.FanExists_of Ω T hT hF none (by simp)
  obtain ⟨s, hs, Y, i5, i6, law, x, q, β, e, H, a1, a2, a3, a4, a5, a6⟩ := h3 Ω Z T Φ h h0 P hP hPl
  let R : P661.Raw Z Y := ⟨law, P ∘ s, x, fun y => (β y, q y), e, H⟩
  have hq : Measurable R.q := a4.prodMk a3
  have hΦ := h.2.2.2.1
  have hl' : law.map R.q = fairBit.prod (pairFanLaw Φ) := a5
  have sf : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
  have sf2 : SFinite (pairFanLaw Φ) := by unfold pairFanLaw; infer_instance
  have typ : ∀ᵐ y ∂law, P1376.Typical Φ (R.q y).2 := by
    have h1 : ∀ᵐ q ∂(law.map R.q), P1376.Typical Φ q.2 := by
      rw [hl']
      exact Measure.quasiMeasurePreserving_snd.ae (P1376.typical_ae h)
    exact ae_of_ae_map hq.aemeasurable h1
  have hsl : Tendsto R.scale atTop atTop := hPl.comp hs.tendsto_atTop
  have hc : ∀ᵐ y ∂law, R.Conv Φ y := by
    filter_upwards [a6, typ] with y ⟨b1, _, b2, b3⟩ h2
    exact P661.conv_of h0 hsl ⟨b2, fun ε hε => (b3 ε hε).1, fun ε hε => (b3 ε hε).2⟩ b1 fun s => (h2.pair s).1
  have hfin : ∀ P : ℝ, Measurable fun x : PalmSample => finitePrimary x P (pairAreaUnit P) := fun P =>
    Measurable.of_eval fun a => P505.finitePrimary_measurable P (pairAreaUnit P) a
  have hN : ∀ A, AEMeasurable (R.node Φ A) R.law := P661.node_aemeasurable (fun j => (hfin _).comp (a2 j).1) hc
  refine ⟨s, hs, Y, i5, R.data Φ, rfl, a1, a2, P661.tree_measurable hN, ?_⟩
  filter_upwards [hc, P661.tree_version hN, typ, a6] with y h1 h2 h3 ⟨b1, _⟩
  refine ⟨fun A => ?_, fun A => ?_⟩
  · change Tendsto _ atTop (𝓝 (R.tree Φ y A))
    rw [h2 A]
    exact h1 A
  · have e0 : ((R.data Φ).limit y).perimeter [] = (R.q y).2.1 := by
      rw [perimeter_start]
      change P1311.start (R.tree Φ y []) = _
      rw [h2]
      change P661.limPath _ _ 0 0 + P661.limPath _ _ 0 1 = _
      rw [P661.limPath_start]
      change (R.q y).2.1 * Φ.size ((R.q y).2.2 false) [] * S07.perimeter (Φ.path ((R.q y).2.2 false) []) 0 = _
      rw [(h3.pair false).1.one]
      change (R.q y).2.1 * 1 * 1 = _
      ring
    have e1 : ((R.data Φ).limit y).tree A = R.node Φ A y := h2 A
    unfold val
    rw [e0, e1]
    exact fan_good h3 b1 _ _ _ _

/-- **Every node of the limit tree of the maps with n edges is good.** -/
theorem exact_good (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω] {n : ℕ → ℕ}
    {p : PrimaryData Ω} (hp : IsUnitPrimaryExtraction n p) : ∀ᵐ ω ∂p.law, ∀ A, Good (val (p.limit ω) A) := by
  obtain ⟨hn, hscale, hf, hD, -, -, -, -, hlab, -⟩ := hp
  have hB : Tendsto (fun n : ℕ => unitScale n) atTop atTop :=
    tendsto_atTop_mono (fun n => le_max_right _ _) (P70.B_tendsto.comp (tendsto_add_atTop_nat 1))
  have hP : Tendsto p.scale atTop atTop := by rw [hscale]; exact hB.comp hn
  have hP0 : ∀ j, 0 < p.scale j := fun j => by
    rw [hscale]; exact lt_of_lt_of_le two_pos (le_max_left _ _)
  obtain ⟨t, ht, Y, _, y, ys, yp, yf, ym, yg⟩ := free_exists h1 h3 p.scale hP0 hP
  have pp : IsProbabilityMeasure p.law := hD.1
  have mt : Measurable fun ω => (p.limit ω).tree := hD.2.1
  have hyP : Tendsto y.scale atTop atTop := by rw [ys]; exact hP.comp ht.tendsto_atTop
  have hw : ∀ᵐ ω ∂p.law, ∀ j, palmWeight (p.scale j) (p.finite j ω) ≠ 0 := ae_all_iff.2 fun j => by
    have := exact_weight (n j) (p.scale j)
    rw [← (hf j).2] at this
    exact ae_of_ae_map (hf j).1.aemeasurable this
  have hw' : ∀ᵐ ω ∂y.law, ∀ j, palmWeight (y.scale j) (y.finite j ω) ≠ 0 := ae_all_iff.2 fun j => by
    have := free_weight (y.scale j)
    rw [← (yf j).2] at this
    exact ae_of_ae_map (yf j).1.aemeasurable this
  have hpos : ∀ᵐ ω ∂p.law, 0 < (p.limit ω).perimeter [] := hD.2.2.1.mono fun ω h => h.2.1
  obtain ⟨b1, b2⟩ := P661.borel_node
  have key : ∀ (A : S12.Address) (m : ℕ), ∀ᵐ ω ∂p.law, ω ∈ {ω | ((m : ℝ) + 2)⁻¹ < (p.limit ω).perimeter [] ∧ (p.limit ω).perimeter [] < (m : ℝ) + 2} →
      val (p.limit ω) A ∈ {e | Good e} := by
    intro A m
    have hm : (1 : ℝ) < (m : ℝ) + 2 := by have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith
    obtain ⟨K, hK, hbound⟩ := exact_bound hm
    obtain ⟨s, a, rfl⟩ : ∃ s a, sideAddress s a = A := ⟨_, _, P661.sideAddress_sideOf A⟩
    have mr : Measurable fun ω => (p.limit ω).perimeter [] := measurable_fst.comp (val_measurable mt [])
    have mo := obs_measurable P660.ring_law s a
    refine limit_null (μ := p.law) (ν := y.law) (K := K)
      (f := fun j ω => readPart (p.scale (t j)) (obs P660.ring_law s a (p.finite (t j) ω)))
      (g := fun j ω => readPart (y.scale j) (obs P660.ring_law s a (y.finite j ω)))
      (u := fun ω => val (p.limit ω) (sideAddress s a)) (v := fun ω => val (y.limit ω) (sideAddress s a))
      (Wj := fun j => {ω | Window ((m : ℝ) + 2) (p.scale (t j)) s (readCode (p.finite (t j) ω))})
      (fun j => ((Measurable.of_discrete (f := readPart (p.scale (t j)))).comp mo).comp (hf _).1) (fun j => ((Measurable.of_discrete (f := readPart (y.scale j))).comp mo).comp (yf _).1)
      (val_measurable mt _).aemeasurable (val_measurable ym _).aemeasurable
      (fun j => (readCode_measurable.comp (hf _).1) (MeasurableSet.of_discrete (s := {c | Window ((m : ℝ) + 2) (p.scale (t j)) s c})))
      hK ?_ ?_ ?_ ((measurableSet_lt measurable_const mr).inter (measurableSet_lt mr measurable_const)) ?_ (good_null _) ?_
    · filter_upwards [hw, hlab, hpos] with ω q1 q2 q3
      exact (read_tendsto hP q1 (fun a => (q2 a).2.2.2) q3 s a).2.comp ht.tendsto_atTop
    · filter_upwards [hw', yg] with ω q1 q2
      exact (read_tendsto hyP q1 q2.1 (q2.2 []).root s a).2
    · filter_upwards [hw, hlab, hpos] with ω q1 q2 q3 q4
      have q5 := ((read_tendsto hP q1 (fun a => (q2 a).2.2.2) q3 s a).1 (!s)).comp ht.tendsto_atTop
      filter_upwards [q5.eventually (lt_mem_nhds q4.1), q5.eventually (gt_mem_nhds q4.2)] with j r1 r2
      exact ⟨r1.le, r2.le⟩
    · filter_upwards [(hn.comp ht.tendsto_atTop).eventually hbound] with j hj V hV
      have e1 : y.scale j = unitScale (n (t j)) := by rw [ys, hscale]; rfl
      have e2 : p.scale (t j) = unitScale (n (t j)) := by rw [hscale]; rfl
      simp only [Function.comp_apply] at hj
      have hj' := hj s a (readPart (unitScale (n (t j))) ⁻¹' V)
      have m1 : MeasurableSet {x | obs P660.ring_law s a x ∈ readPart (unitScale (n (t j))) ⁻¹' V} := mo (MeasurableSet.of_discrete)
      have m2 : MeasurableSet {x | Window ((m : ℝ) + 2) (unitScale (n (t j))) s (readCode x) ∧
          obs P660.ring_law s a x ∈ readPart (unitScale (n (t j))) ⁻¹' V} :=
        (readCode_measurable (MeasurableSet.of_discrete (s := {c | Window ((m : ℝ) + 2) (unitScale (n (t j))) s c}))).inter m1
      have l1 := (hf (t j)).2
      have l2 := (yf j).2
      rw [e2] at l1
      rw [e1] at l2
      rw [← l1, ← l2, Measure.map_apply (hf (t j)).1 m2, Measure.map_apply (yf j).1 m1] at hj'
      rw [e1, e2]
      exact hj'
    · filter_upwards [yg] with ω q using q.2 _
  filter_upwards [ae_all_iff.2 fun A => ae_all_iff.2 fun m => key A m, hpos] with ω h h4 A
  obtain ⟨m, hm⟩ := exists_nat_gt (max ((p.limit ω).perimeter []) ((p.limit ω).perimeter [])⁻¹)
  refine h A m ⟨?_, ?_⟩
  · refine inv_lt_of_inv_lt₀ h4 ?_
    linarith [le_max_right ((p.limit ω).perimeter []) ((p.limit ω).perimeter [])⁻¹]
  · linarith [le_max_left ((p.limit ω).perimeter []) ((p.limit ω).perimeter [])⁻¹]

end CriticalFK.P1160
#print axioms CriticalFK.P1160.exact_good
