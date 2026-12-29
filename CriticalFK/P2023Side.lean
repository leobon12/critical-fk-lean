import CriticalFK.P2023Rich
import CriticalFK.P1691Limit
import CriticalFK.P1771Level

/-! P2023: a Borel property of one side of a tree which holds for almost every fan holds for both sides of almost every limit tree (the proofs of
`P1691Free`, `P1691Limit` for a general property V). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2023
open I01 S48 P659 P1159 P1160 P1691

/-- The sides of almost every pair of fans lie in V. -/
def PairIn (V : Set SideTree) : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (T : TreeSpace Ω) (Z : Type) [MeasurableSpace Z]
  [StandardBorelSpace Z] (Φ : FanSpace T Z), IsFan Φ → Φ.start = none → ∀ᵐ q ∂pairFanLaw Φ, 0 < q.1 → ∀ s, fanSide Φ q.1 (q.2 s) ∈ V

variable {V : Set SideTree}

/-- Free pairs along a subsequence of given scales, with fine limits. -/
theorem free_in (hQ : PairIn V) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (P : ℕ → ℝ) (hP : ∀ j, 0 < P j)
    (hPl : Tendsto P atTop atTop) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ (Y : Type) (_ : MeasurableSpace Y) (p : PrimaryData Y), p.scale = P ∘ s ∧
      IsProbabilityMeasure p.law ∧ (∀ j, Measurable (p.finite j) ∧ p.law.map (p.finite j) = pairLaw (p.scale j)) ∧
      Measurable (fun y => (p.limit y).tree) ∧ ∀ᵐ y ∂p.law, Runs p y ∧ ∀ s, side (p.limit y).tree s ∈ V := by
  replace h3 := P660.Placement_of h3
  obtain ⟨Ω, i1, i2, T, hT, hF⟩ := h1
  obtain ⟨Z, i3, i4, Φ, h0, h⟩ := P652.FanExists_of Ω T hT hF none (by simp)
  obtain ⟨s, hs, Y, i5, i6, law, x, q, β, e, H, a1, a2, a3, a4, a5, a6⟩ := h3 Ω Z T Φ h h0 P hP hPl
  let R : P661.Raw Z Y := ⟨law, P ∘ s, x, fun y => (β y, q y), e, H⟩
  have hq : Measurable R.q := a4.prodMk a3
  have hl' : law.map R.q = fairBit.prod (pairFanLaw Φ) := a5
  have hΦ := h.2.2.2.1
  have sf : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
  have sf2 : SFinite (pairFanLaw Φ) := by unfold pairFanLaw; infer_instance
  have typ : ∀ᵐ y ∂law, P1376.Typical Φ (R.q y).2 ∧ (0 < (R.q y).2.1 → ∀ s, fanSide Φ (R.q y).2.1 ((R.q y).2.2 s) ∈ V) := by
    have h1 : ∀ᵐ q ∂(law.map R.q), P1376.Typical Φ q.2 ∧ (0 < q.2.1 → ∀ s, fanSide Φ q.2.1 (q.2.2 s) ∈ V) := by
      rw [hl']
      exact Measure.quasiMeasurePreserving_snd.ae ((P1376.typical_ae h).and (hQ Ω T Z Φ h h0))
    exact ae_of_ae_map hq.aemeasurable h1
  have hsl : Tendsto R.scale atTop atTop := hPl.comp hs.tendsto_atTop
  have hc : ∀ᵐ y ∂law, R.Conv Φ y := by
    filter_upwards [a6, typ] with y ⟨b1, _, b2, b3⟩ h2
    exact P661.conv_of h0 hsl ⟨b2, fun ε hε => (b3 ε hε).1, fun ε hε => (b3 ε hε).2⟩ b1 fun s => (h2.1.pair s).1
  have hfin : ∀ P : ℝ, Measurable fun x : PalmSample => finitePrimary x P (pairAreaUnit P) := fun P =>
    Measurable.of_eval fun a => P505.finitePrimary_measurable P (pairAreaUnit P) a
  have hN : ∀ A, AEMeasurable (R.node Φ A) R.law := P661.node_aemeasurable (fun j => (hfin _).comp (a2 j).1) hc
  have hw' : ∀ᵐ ω ∂law, ∀ j, palmWeight (R.scale j) (x j ω) ≠ 0 := ae_all_iff.2 fun j => by
    have := free_weight (R.scale j)
    have e : law.map (x j) = pairLaw (R.scale j) := (a2 j).2
    rw [← e] at this
    exact ae_of_ae_map (a2 j).1.aemeasurable this
  refine ⟨s, hs, Y, i5, R.data Φ, rfl, a1, a2, P661.tree_measurable hN, ?_⟩
  filter_upwards [hc, P661.tree_version hN, typ, a6, hw'] with y h1 h2 ⟨h3, h3'⟩ ⟨b1, _⟩ hw
  refine ⟨⟨hsl, hw, fun A => ?_, treeGood_of fun A => ?_⟩, ?_⟩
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
    exact fanHas_nice _ _ _ _ _ h3 b1 _ _ _ _
  · have e : side (R.tree Φ y) = fun s => fanSide Φ (R.q y).2.1 ((R.q y).2.2 s) := by
      funext s a
      unfold side
      rw [h2]
      have e2 : P661.sideOf (sideAddress s a) = (s, a) := by cases s <;> cases a <;> rfl
      change slimNode (P661.treeLim Φ (R.q y) (sideAddress s a)) = _
      unfold P661.treeLim
      rw [e2]
      unfold slimNode fanSide P661.nodeLim
      dsimp only
      rw [P661.limPath_start]
      rfl
    change ∀ s, side (R.tree Φ y) s ∈ V
    rw [e]
    exact h3' b1

/-- Trees of the maps with random size. -/
theorem raw_in (hQ : PairIn V) (mV : MeasurableSet V) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω]
    {p : PrimaryData Ω} (hpm : IsMarkedPrimaryExtraction p) : ∀ᵐ ω ∂p.law, ∀ s, side (p.limit ω).tree s ∈ V := by
  have hp := hpm.1
  obtain ⟨t, ht, Y, _, y, ys, yp, yf, ym, yg⟩ := free_in hQ h1 h3 p.scale (fun j => (hp.2.1 j).1) hp.1
  obtain ⟨b1, b2⟩ := P1311.borel_input
  have pP : IsProbabilityMeasure p.law := hp.2.2.1.1
  have mp : Measurable fun ω => (p.limit ω).tree := hp.2.2.1.2.1
  have hfin : ∀ P : ℝ, Measurable fun x : PalmSample => finitePrimary x P (pairAreaUnit P) := fun P =>
    Measurable.of_eval fun a => P505.finitePrimary_measurable P (pairAreaUnit P) a
  have es : ∀ j, y.scale j = p.scale (t j) := fun j => by rw [ys]; rfl
  have hlaw : p.law.map (fun ω => (p.limit ω).tree) = y.law.map (fun ω => (y.limit ω).tree) := by
    refine P1311.same_limit (f := fun j => p.finite (t j)) (g := y.finite) (F := fun j x => finitePrimary x (p.scale (t j)) (pairAreaUnit (p.scale (t j))))
      (fun j => (hp.2.1 _).2.1) (fun j => (yf j).1) (fun j => (hp.2.1 _).2.2.trans (by rw [(yf j).2, es])) (fun j => hfin _)
      mp.aemeasurable ym.aemeasurable ?_ ?_
    · filter_upwards [P872.labels_of_marked hpm] with ω hω
      exact tendsto_pi_nhds.2 fun a => (hω a).2.2.2.comp ht.tendsto_atTop
    · filter_upwards [yg] with ω h1
      refine tendsto_pi_nhds.2 fun a => (h1.1.node a).congr fun j => ?_
      rw [es]
  have mT : MeasurableSet {t : S12.PrimaryInput | ∀ s, side t s ∈ V} := by
    simp only [ofPred_forall]
    exact .iInter fun s => side_measurable s mV
  have h4 : ∀ᵐ t ∂y.law.map (fun ω => (y.limit ω).tree), t ∈ {t : S12.PrimaryInput | ∀ s, side t s ∈ V} :=
    (ae_map_iff ym.aemeasurable mT).2 (yg.mono fun ω h => h.2)
  rw [← hlaw] at h4
  exact ae_of_ae_map mp.aemeasurable h4

variable {Ω : Type} [MeasurableSpace Ω] {n : ℕ → ℕ} {p : PrimaryData Ω}

/-- Each side of a tree of the maps with n edges lies in V. -/
theorem exact_in (hQ : PairIn V) (mV : MeasurableSet V) (k1 : CriticalFK.S48.TreeExists) (k2 : CriticalFK.S48.FanTheorem) (hp : IsUnitPrimaryExtraction n p) (s : Bool) :
    ∀ᵐ ω ∂p.law, side (p.limit ω).tree s ∈ V := by
  have hr := exact_runs k1 k2 hp
  have hP := exact_scale hp
  obtain ⟨hn, hscale, hf, hD, -⟩ := hp
  have hP0 : ∀ j, 0 < p.scale j := fun j => by
    rw [hscale]; exact lt_of_lt_of_le two_pos (le_max_left _ _)
  obtain ⟨t, ht, Y, _, y, ys, yp, yf, ym, yg⟩ := free_in hQ k1 k2 p.scale hP0 hP
  have pp : IsProbabilityMeasure p.law := hD.1
  have mu := side_meas hD.2.1 s
  have key : ∀ m : ℕ, ∀ᵐ ω ∂p.law, ω ∈ {ω | ((m : ℝ) + 2)⁻¹ < (p.limit ω).perimeter [] ∧ (p.limit ω).perimeter [] < (m : ℝ) + 2} →
      side (p.limit ω).tree s ∈ V := by
    intro m
    have hm : (1 : ℝ) < (m : ℝ) + 2 := by have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith
    obtain ⟨K, hK, hbound⟩ := one_side hm
    have mr : Measurable fun ω => (p.limit ω).perimeter [] := measurable_fst.comp (val_measurable hD.2.1 [])
    have mF : ∀ P : ℝ, Measurable fun x : PalmSample => capSlim P (pairAreaUnit P) (sideInput s (view x)) := fun P =>
      (capSlim_measurable P (pairAreaUnit P)).comp ((sideInput_measurable s).comp view_measurable)
    have mW : ∀ (P : ℝ), MeasurableSet {x : PalmSample | view x ∈ InWindow ((m:ℝ)+2) P s} := fun P => view_measurable (inWindow_measurable _ _ _)
    refine limit_null (μ := p.law) (ν := y.law) (K := K)
      (f := fun j ω => capSlim (p.scale (t j)) (pairAreaUnit (p.scale (t j))) (seenAt p ω s (t j)))
      (g := fun j ω => capSlim (y.scale j) (pairAreaUnit (y.scale j)) (seenAt y ω s j))
      (u := fun ω => side (p.limit ω).tree s) (v := fun ω => side (y.limit ω).tree s)
      (Wj := fun j => {ω | view (p.finite (t j) ω) ∈ InWindow ((m : ℝ) + 2) (p.scale (t j)) s})
      (fun j => (mF _).comp (hf _).1) (fun j => (mF _).comp (yf _).1) mu.aemeasurable (side_meas ym s).aemeasurable
      (fun j => (hf _).1 (mW _)) hK ?_ ?_ ?_ ((measurableSet_lt measurable_const mr).inter (measurableSet_lt mr measurable_const)) ?_
      mV.nullMeasurableSet ?_
    · filter_upwards [hr] with ω h using (side_tendsto h s).comp ht.tendsto_atTop
    · filter_upwards [yg] with ω h using side_tendsto h.1 s
    · filter_upwards [hr] with ω h q4
      have q5 := ((read_tendsto h.scale h.weight h.node (root_pos h) s []).1 (!s)).comp ht.tendsto_atTop
      filter_upwards [q5.eventually (lt_mem_nhds q4.1), q5.eventually (gt_mem_nhds q4.2)] with j r1 r2
      exact ⟨r1.le, r2.le⟩
    · filter_upwards [(hn.comp ht.tendsto_atTop).eventually hbound] with j hj V hV
      have e1 : y.scale j = unitScale (n (t j)) := by rw [ys, hscale]; rfl
      have e2 : p.scale (t j) = unitScale (n (t j)) := by rw [hscale]; rfl
      simp only [Function.comp_apply] at hj
      have mA := capSlim_measurable (unitScale (n (t j))) (pairAreaUnit (unitScale (n (t j)))) hV
      have hj' := hj s _ mA
      have l1 := (hf (t j)).2
      have l2 := (yf j).2
      rw [e2] at l1
      rw [e1] at l2
      have ma : MeasurableSet {x | view x ∈ InWindow ((m : ℝ) + 2) (unitScale (n (t j))) s ∩ Seen s (capSlim (unitScale (n (t j))) (pairAreaUnit (unitScale (n (t j)))) ⁻¹' V)} :=
        view_measurable ((inWindow_measurable _ _ _).inter (seen_measurable s mA))
      have mb : MeasurableSet {x | view x ∈ Seen s (capSlim (unitScale (n (t j))) (pairAreaUnit (unitScale (n (t j)))) ⁻¹' V)} := view_measurable (seen_measurable s mA)
      rw [← l1, ← l2, Measure.map_apply (hf (t j)).1 ma,
        Measure.map_apply (yf j).1 mb] at hj'
      rw [e1, e2]
      exact hj'
    · filter_upwards [yg] with ω q using q.2 s
  filter_upwards [ae_all_iff.2 key, hr] with ω h h4
  obtain ⟨m, hm⟩ := win (root_pos h4)
  exact h m hm


theorem pair_rich : PairIn {τ | Rich τ} := by
  intro Ω _ _ T Z _ _ Φ h h0
  have hs : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
  have hp := h.2.2.2.1
  have h2 : ∀ᵐ q ∂pairFanLaw Φ, ∀ s, ∀ r : ℝ, 0 < r → Rich (fanSide Φ r (q.2 s)) := ae_all_iff.2 fun s => Measure.quasiMeasurePreserving_snd.ae
    ((Measure.quasiMeasurePreserving_eval (μ := fun _ : Bool => Φ.law) s).ae (fan_rich h h0))
  filter_upwards [h2] with q g1 hr s using g1 s _ hr

/-- **Almost every limit tree is rich.** -/
theorem rich_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind}
    {p : PrimaryData Ω} (hp : P599.IsMarked κ p) : ∀ᵐ ω ∂p.law, ∀ s, Rich (side (p.limit ω).tree s) := by
  cases κ with
  | free => exact raw_in pair_rich measurableSet_rich h1 h3 hp
  | unit n => exact ae_all_iff.2 (exact_in pair_rich measurableSet_rich h1 h3 hp.1)

end CriticalFK.P2023
