import CriticalFK.P1691Run

/-! P1691: the limit tree of a free pair is read from two independent fans. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1691
open I01 S48 P659 P1159 P1160

/-- One fan with root length r, as the side of a tree. -/
def fanSide {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} (Φ : FanSpace T Z) (r : ℝ) (z : Z) : SideTree := fun a =>
  (true, (if Φ.Fresh z a then Φ.marks z a 0 else 0), ENNReal.ofReal ((r * Φ.size z a) ^ 2 * (T.disk (Φ.node z a)).totalArea),
    r * Φ.size z a * S07.perimeter (Φ.path z a) 0, fun j => (P661.slotOf Φ z a j).getD 1)

/-- Two independent fans of the same root length are fine. -/
def PairBoth : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (T : TreeSpace Ω) (Z : Type) [MeasurableSpace Z] [StandardBorelSpace Z]
  (Φ : FanSpace T Z), IsFan Φ → Φ.start = none → ∀ᵐ q ∂pairFanLaw Φ, 0 < q.1 → Both fun s => fanSide Φ q.1 (q.2 s)

/-- Free pairs along a subsequence of given scales, with fine limits. -/
theorem free_both (hQ : PairBoth) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (P : ℕ → ℝ) (hP : ∀ j, 0 < P j)
    (hPl : Tendsto P atTop atTop) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ (Y : Type) (_ : MeasurableSpace Y) (p : PrimaryData Y), p.scale = P ∘ s ∧
      IsProbabilityMeasure p.law ∧ (∀ j, Measurable (p.finite j) ∧ p.law.map (p.finite j) = pairLaw (p.scale j)) ∧
      Measurable (fun y => (p.limit y).tree) ∧ ∀ᵐ y ∂p.law, Runs p y ∧ Both (side (p.limit y).tree) := by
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
  have typ : ∀ᵐ y ∂law, P1376.Typical Φ (R.q y).2 ∧ (0 < (R.q y).2.1 → Both fun s => fanSide Φ (R.q y).2.1 ((R.q y).2.2 s)) := by
    have h1 : ∀ᵐ q ∂(law.map R.q), P1376.Typical Φ q.2 ∧ (0 < q.2.1 → Both fun s => fanSide Φ q.2.1 (q.2.2 s)) := by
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
    change Both (side (R.tree Φ y))
    rw [e]
    exact h3' b1

/-- Trees of the maps with random size are fine. -/
theorem raw_both (hQ : PairBoth) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω]
    {p : PrimaryData Ω} (hpm : IsMarkedPrimaryExtraction p) : ∀ᵐ ω ∂p.law, Both (side (p.limit ω).tree) := by
  have hp := hpm.1
  obtain ⟨t, ht, Y, _, y, ys, yp, yf, ym, yg⟩ := free_both hQ h1 h3 p.scale (fun j => (hp.2.1 j).1) hp.1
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
  have h4 : ∀ᵐ t ∂y.law.map (fun ω => (y.limit ω).tree), t ∈ goodTrees :=
    (ae_map_iff ym.aemeasurable measurableSet_goodTrees).2 (yg.mono fun ω h => h.2)
  rw [← hlaw] at h4
  exact ae_of_ae_map mp.aemeasurable h4

end CriticalFK.P1691
