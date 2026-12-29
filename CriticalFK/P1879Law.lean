import CriticalFK.P1691Free
import CriticalFK.P1879Fan

/-! P1879, limit part 2: what holds for almost every fan and is a measurable property of a tree holds for both sides of the limit tree of
a marked extraction. (The proof of `P1691.free_both`, `P1691.raw_both`, for any such property.) Then the clause of part 1 for limit trees. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1879
open I01 S48 P659 P1159 P1160 P1691

/-- Both sides have the property. -/
def Two (Q : SideTree → Prop) (σ : Bool → SideTree) : Prop := ∀ s, Q (σ s)

/-- Two independent fans of the same root length have the property. -/
def PairTwo (Q : SideTree → Prop) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (T : TreeSpace Ω) (Z : Type) [MeasurableSpace Z] [StandardBorelSpace Z]
    (Φ : FanSpace T Z), IsFan Φ → Φ.start = none → ∀ᵐ q ∂pairFanLaw Φ, 0 < q.1 → Two Q fun s => fanSide Φ q.1 (q.2 s)

theorem measurableSet_two {Q : SideTree → Prop} (mQ : MeasurableSet {τ | Q τ}) : MeasurableSet {t : S12.PrimaryInput | Two Q (side t)} := by
  have e : {t : S12.PrimaryInput | Two Q (side t)} = ⋂ s, (fun t => side t s) ⁻¹' {τ | Q τ} := by ext t; simp [Two]
  rw [e]
  exact .iInter fun s => mQ.preimage (side_measurable s)

theorem pairTwo {Q : SideTree → Prop} (hQ : ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (T : TreeSpace Ω) (Z : Type) [MeasurableSpace Z]
    [StandardBorelSpace Z] (Φ : FanSpace T Z), IsFan Φ → Φ.start = none → ∀ᵐ z ∂Φ.law, ∀ r, 0 < r → Q (fanSide Φ r z)) : PairTwo Q := by
  intro Ω _ _ T Z _ _ Φ h h0
  have hp := h.2.2.2.1
  have hs : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
  have key : ∀ᵐ q ∂Measure.pi (fun _ : Bool => Φ.law), ∀ s, ∀ r, 0 < r → Q (fanSide Φ r (q s)) := ae_all_iff.2 fun s =>
    (Measure.quasiMeasurePreserving_eval (μ := fun _ : Bool => Φ.law) s).ae (hQ Ω T Z Φ h h0)
  exact Measure.quasiMeasurePreserving_snd.ae (key.mono fun q h => h) |>.mono fun q h hq s => h s q.1 hq

/-- Free pairs along a subsequence of given scales, with fine limits. -/
theorem free_two {Q : SideTree → Prop} (hQ : PairTwo Q) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (P : ℕ → ℝ) (hP : ∀ j, 0 < P j)
    (hPl : Tendsto P atTop atTop) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ (Y : Type) (_ : MeasurableSpace Y) (p : PrimaryData Y), p.scale = P ∘ s ∧
      IsProbabilityMeasure p.law ∧ (∀ j, Measurable (p.finite j) ∧ p.law.map (p.finite j) = pairLaw (p.scale j)) ∧
      Measurable (fun y => (p.limit y).tree) ∧ ∀ᵐ y ∂p.law, Runs p y ∧ Two Q (side (p.limit y).tree) := by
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
  have typ : ∀ᵐ y ∂law, P1376.Typical Φ (R.q y).2 ∧ (0 < (R.q y).2.1 → Two Q fun s => fanSide Φ (R.q y).2.1 ((R.q y).2.2 s)) := by
    have h1 : ∀ᵐ q ∂(law.map R.q), P1376.Typical Φ q.2 ∧ (0 < q.2.1 → Two Q fun s => fanSide Φ q.2.1 (q.2.2 s)) := by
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
    change Two Q (side (R.tree Φ y))
    rw [e]
    exact h3' b1

/-- The property holds for both sides of the limit tree of the maps with random size. -/
theorem raw_two {Q : SideTree → Prop} (mQ : MeasurableSet {τ | Q τ}) (hQ : PairTwo Q) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω]
    {p : PrimaryData Ω} (hpm : IsMarkedPrimaryExtraction p) : ∀ᵐ ω ∂p.law, Two Q (side (p.limit ω).tree) := by
  have hp := hpm.1
  obtain ⟨t, ht, Y, _, y, ys, yp, yf, ym, yg⟩ := free_two hQ h1 h3 p.scale (fun j => (hp.2.1 j).1) hp.1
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
  have h4 : ∀ᵐ t ∂y.law.map (fun ω => (y.limit ω).tree), t ∈ {t : S12.PrimaryInput | Two Q (side t)} :=
    (ae_map_iff ym.aemeasurable (measurableSet_two mQ)).2 (yg.mono fun ω h => h.2)
  rw [← hlaw] at h4
  exact ae_of_ae_map mp.aemeasurable h4

/-- Labels, neighbours and density at one side of a limit tree. -/
structure Neat (τ : SideTree) : Prop where
  labels : SideLabels τ
  sharp : Sharp τ
  thick : Thick τ

theorem m_ent (b : List ℕ) (i : ℕ) : Measurable fun τ : SideTree => ent τ b i :=
  ((m_lab b i).sub (measurable_pi_apply b : Measurable fun τ : SideTree => τ b).snd.fst).fract

theorem m_born (b a : List ℕ) : Measurable fun τ : SideTree => Born τ b a := by
  have e : (fun τ : SideTree => Born τ b a) = fun τ => (b <+: a) ∧ ¬ Goes τ b ∧ ∀ b', b <+: b' → b' <+: a → b' ≠ b → Goes τ b' := by
    funext τ; exact propext ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [e]
  exact measurable_const.and ((m_goes b).not.and (.forall fun b' => measurable_const.imp (measurable_const.imp (measurable_const.imp (m_goes b')))))

theorem measurableSet_neat : MeasurableSet {τ | Neat τ} := by
  have e : {τ | Neat τ} = {τ | SideLabels τ} ∩ ({τ | Sharp τ} ∩ {τ | Thick τ}) := by
    ext τ; exact ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [e]
  have lt : ∀ {f g : SideTree → ℝ}, Measurable f → Measurable g → Measurable fun τ => f τ < g τ := fun hf hg => (measurableSet_lt hf hg).mem
  refine measurableSet_sideLabels.inter (.inter (measurableSet_setOfPred.2 ?_) (measurableSet_setOfPred.2 ?_))
  · refine .forall fun a => .forall fun b => (m_born b a).imp (.forall fun j => .exists fun i => .exists fun i' => ?_)
    refine (lt measurable_const (m_ent b i)).and ((lt (m_ent b i) (m_ent b j)).and ((lt (m_ent b j) (m_ent b i')).and (.or ?_ ?_)))
    · exact (m_here a i).and ((m_here a j).and (m_here a i'))
    · exact (m_here a i).not.and ((m_here a j).not.and ((m_here a i').not.and (.exists fun m => (m_here a m).and
        ((lt (m_ent b m) (m_ent b i)).or (lt (m_ent b i') (m_ent b m))))))
  · exact .forall fun b => (m_goes b).not.imp (.forall fun q => .forall fun r => measurable_const.imp (measurable_const.imp (measurable_const.imp
      (.exists fun m => (lt measurable_const (m_ent b m)).and (lt (m_ent b m) measurable_const)))))

/-- **Limit trees are neat.** -/
theorem neat_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω]
    {p : PrimaryData Ω} (hp : IsMarkedPrimaryExtraction p) : ∀ᵐ ω ∂p.law, ∀ s, Neat (side (p.limit ω).tree s) :=
  raw_two measurableSet_neat (pairTwo fun Ω _ _ T Z _ _ Φ h h0 => by
    filter_upwards [tame_ae h, P661.marks_dense h] with z g1 g2 r _
    obtain ⟨a1, a2⟩ := fan_sharp g1 h0 g2 r
    exact ⟨g1.labels h0, a1, a2⟩) h1 h3 hp

end CriticalFK.P1879
