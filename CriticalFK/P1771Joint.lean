import CriticalFK.P1691Limit
import CriticalFK.P1624Defs

/-! P1771: labels and path of one node of the limit tree, read together. An almost sure measurable property of the nodes of the fans
holds for all nodes of the limit trees (the proofs are those of `P1691Limit`, `P1879Law`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1771
open I01 S48 P659 P1159 P1160 P1691

/-- Source, area, perimeter, labels; path. -/
abbrev Both2 := Slim × S12.SidePath

def seen (q : Unit ⊕ S12.PrimaryNode) : Both2 := (slim q, P1624.nodePath q)

theorem nodePath_continuous : Continuous P1624.nodePath := by
  have e : P1624.nodePath = Sum.elim (fun _ => stepWordPath 0 []) (fun v : S12.PrimaryNode => v.2.2.2.2.2.2.1) := by
    funext q; cases q <;> rfl
  rw [e]
  exact continuous_const.sumElim (by fun_prop)

theorem seen_continuous : Continuous seen := slim_continuous.prodMk nodePath_continuous

/-- The path at an address of the fan of a disk. -/
def capPath (P : ℝ) (a : List ℕ) (x : FanInput) : S12.SidePath :=
  (capLook x a).elim (stepWordPath 0 []) fun l => pathOf P l.1 l.2.1

def readBoth (P : ℝ) (a : List ℕ) (x : FanInput) : Both2 := (capSlim P (pairAreaUnit P) x a, capPath P a x)

open scoped CriticalFK.P912 in
theorem capPath_measurable (P : ℝ) (a : List ℕ) : Measurable (capPath P a) := by
  refine measurable_from_prod_countable_right fun D => ?_
  unfold capPath capLook
  dsimp only
  cases hJ : joinedDisk D.2 with
  | none => exact measurable_const
  | some J =>
    change Measurable fun u : Seeds => ((fanFrom J u none a).map (lookOf (seeded J u))).elim (stepWordPath 0 []) fun l => pathOf P l.1 l.2.1
    refine P912.measurable_varying (B := S12.SidePath)
      (f := fun u (o : Option (P912.JCl J)) => (o.map (lookOf (seeded J u))).elim (stepWordPath 0 []) fun l => pathOf P l.1 l.2.1) (fun o => ?_)
      (P912.fanFrom_measurable J none a)
    cases o with
    | none => exact measurable_const
    | some c => exact record_measurable J 0 c fun r => pathOf P r.2.2.1 r.2.2.2.1

theorem readBoth_measurable (P : ℝ) (a : List ℕ) : Measurable (readBoth P a) :=
  ((measurable_pi_apply a).comp (capSlim_measurable P _)).prodMk (capPath_measurable P a)

variable {Ω : Type} [MeasurableSpace Ω] {n : ℕ → ℕ} {p : PrimaryData Ω}

/-- **The joint reading converges.** -/
theorem both_tendsto {ω : Ω} (h : Runs p ω) (s : Bool) (a : List ℕ) :
    Tendsto (fun j => readBoth (p.scale j) a (seenAt p ω s j)) atTop (𝓝 (seen ((p.limit ω).tree (sideAddress s a)))) := by
  refine ((tendsto_pi_nhds.1 (side_tendsto h s)) a).prodMk_nhds ?_
  refine ((nodePath_continuous.tendsto _).comp (h.node (sideAddress s a))).congr' ?_
  filter_upwards [seen_ev h s a] with j ⟨_, c, hc, _, hl, _⟩
  unfold capPath
  rw [hl, Option.elim_some]
  simp only [Function.comp, finitePrimary, hc, lookOf]
  rw [pathOf_caller]; rfl

/-- The nodes of almost every pair of fans have the property. -/
def PairNodes (Q : Both2 → Prop) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (T : TreeSpace Ω) (Z : Type) [MeasurableSpace Z] [StandardBorelSpace Z]
    (Φ : FanSpace T Z), IsFan Φ → Φ.start = none → ∀ᵐ q ∂pairFanLaw Φ, 0 < q.1 → ∀ (s : Bool) (a : List ℕ) (n : ℕ) (d : Bool),
      Q (seen (.inr (P661.nodeLim Φ n q.1 d (q.2 s) a)))

/-- Free pairs along a subsequence of given scales. -/
theorem free_nodes {Q : Both2 → Prop} (hQ : PairNodes Q) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (P : ℕ → ℝ) (hP : ∀ j, 0 < P j)
    (hPl : Tendsto P atTop atTop) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ (Y : Type) (_ : MeasurableSpace Y) (p : PrimaryData Y), p.scale = P ∘ s ∧
      IsProbabilityMeasure p.law ∧ (∀ j, Measurable (p.finite j) ∧ p.law.map (p.finite j) = pairLaw (p.scale j)) ∧
      Measurable (fun y => (p.limit y).tree) ∧ ∀ᵐ y ∂p.law, Runs p y ∧ ∀ A, Q (seen ((p.limit y).tree A)) := by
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
  have typ : ∀ᵐ y ∂law, P1376.Typical Φ (R.q y).2 ∧ (0 < (R.q y).2.1 → ∀ (s : Bool) (a : List ℕ) (n : ℕ) (d : Bool),
      Q (seen (.inr (P661.nodeLim Φ n (R.q y).2.1 d ((R.q y).2.2 s) a)))) := by
    have h1 : ∀ᵐ q ∂(law.map R.q), P1376.Typical Φ q.2 ∧ (0 < q.2.1 → ∀ (s : Bool) (a : List ℕ) (n : ℕ) (d : Bool),
        Q (seen (.inr (P661.nodeLim Φ n q.2.1 d (q.2.2 s) a)))) := by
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
  refine ⟨⟨hsl, hw, fun A => ?_, treeGood_of fun A => ?_⟩, fun A => ?_⟩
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
  · have e1 : ((R.data Φ).limit y).tree A = R.node Φ A y := h2 A
    rw [e1]
    exact h3' b1 _ _ _ _

/-- Trees of the maps with n edges. -/
theorem exact_nodes {Q : Both2 → Prop} (hQ : PairNodes Q) (mQ : MeasurableSet {e | Q e}) (k1 : CriticalFK.S48.TreeExists) (k2 : CriticalFK.S48.FanTheorem)
    (hp : IsUnitPrimaryExtraction n p) : ∀ᵐ ω ∂p.law, ∀ A, Q (seen ((p.limit ω).tree A)) := by
  have hr := exact_runs k1 k2 hp
  have hP := exact_scale hp
  obtain ⟨hn, hscale, hf, hD, -⟩ := hp
  have hP0 : ∀ j, 0 < p.scale j := fun j => by
    rw [hscale]; exact lt_of_lt_of_le two_pos (le_max_left _ _)
  obtain ⟨t, ht, Y, _, y, ys, yp, yf, ym, yg⟩ := free_nodes hQ k1 k2 p.scale hP0 hP
  obtain ⟨b1, b2⟩ := P661.borel_node
  have pp : IsProbabilityMeasure p.law := hD.1
  have ms : ∀ A, Measurable fun t : S12.PrimaryInput => seen (t A) := fun A => seen_continuous.measurable.comp (measurable_pi_apply A)
  have key : ∀ (A : S12.Address) (m : ℕ), ∀ᵐ ω ∂p.law, ω ∈ {ω | ((m : ℝ) + 2)⁻¹ < (p.limit ω).perimeter [] ∧ (p.limit ω).perimeter [] < (m : ℝ) + 2} →
      seen ((p.limit ω).tree A) ∈ {e | Q e} := by
    intro A m
    have hm : (1 : ℝ) < (m : ℝ) + 2 := by have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith
    obtain ⟨K, hK, hbound⟩ := one_side hm
    obtain ⟨s, a, rfl⟩ : ∃ s a, sideAddress s a = A := ⟨_, _, P661.sideAddress_sideOf A⟩
    have mr : Measurable fun ω => (p.limit ω).perimeter [] := measurable_fst.comp (val_measurable hD.2.1 [])
    have mF : ∀ P : ℝ, Measurable fun x : PalmSample => readBoth P a (sideInput s (view x)) := fun P =>
      (readBoth_measurable P a).comp ((sideInput_measurable s).comp view_measurable)
    have mW : ∀ (P : ℝ), MeasurableSet {x : PalmSample | view x ∈ InWindow ((m:ℝ)+2) P s} := fun P => view_measurable (inWindow_measurable _ _ _)
    refine limit_null (μ := p.law) (ν := y.law) (K := K)
      (f := fun j ω => readBoth (p.scale (t j)) a (seenAt p ω s (t j)))
      (g := fun j ω => readBoth (y.scale j) a (seenAt y ω s j))
      (u := fun ω => seen ((p.limit ω).tree (sideAddress s a))) (v := fun ω => seen ((y.limit ω).tree (sideAddress s a)))
      (Wj := fun j => {ω | view (p.finite (t j) ω) ∈ InWindow ((m : ℝ) + 2) (p.scale (t j)) s})
      (fun j => (mF _).comp (hf _).1) (fun j => (mF _).comp (yf _).1) ((ms _).comp hD.2.1).aemeasurable ((ms _).comp ym).aemeasurable
      (fun j => (hf _).1 (mW _)) hK ?_ ?_ ?_ ((measurableSet_lt measurable_const mr).inter (measurableSet_lt mr measurable_const)) ?_
      mQ.nullMeasurableSet ?_
    · filter_upwards [hr] with ω h using (both_tendsto h s a).comp ht.tendsto_atTop
    · filter_upwards [yg] with ω h using both_tendsto h.1 s a
    · filter_upwards [hr] with ω h q4
      have q5 := ((read_tendsto h.scale h.weight h.node (root_pos h) s []).1 (!s)).comp ht.tendsto_atTop
      filter_upwards [q5.eventually (lt_mem_nhds q4.1), q5.eventually (gt_mem_nhds q4.2)] with j r1 r2
      exact ⟨r1.le, r2.le⟩
    · filter_upwards [(hn.comp ht.tendsto_atTop).eventually hbound] with j hj V hV
      have e1 : y.scale j = unitScale (n (t j)) := by rw [ys, hscale]; rfl
      have e2 : p.scale (t j) = unitScale (n (t j)) := by rw [hscale]; rfl
      simp only [Function.comp_apply] at hj
      have mA := readBoth_measurable (unitScale (n (t j))) a hV
      have hj' := hj s _ mA
      have l1 := (hf (t j)).2
      have l2 := (yf j).2
      rw [e2] at l1
      rw [e1] at l2
      have ma : MeasurableSet {x | view x ∈ InWindow ((m : ℝ) + 2) (unitScale (n (t j))) s ∩ Seen s (readBoth (unitScale (n (t j))) a ⁻¹' V)} :=
        view_measurable ((inWindow_measurable _ _ _).inter (seen_measurable s mA))
      have mb : MeasurableSet {x | view x ∈ Seen s (readBoth (unitScale (n (t j))) a ⁻¹' V)} := view_measurable (seen_measurable s mA)
      rw [← l1, ← l2, Measure.map_apply (hf (t j)).1 ma, Measure.map_apply (yf j).1 mb] at hj'
      rw [e1, e2]
      exact hj'
    · filter_upwards [yg] with ω q using q.2 _
  filter_upwards [ae_all_iff.2 fun A => ae_all_iff.2 fun m => key A m, hr] with ω h h4 A
  obtain ⟨m, hm⟩ := win (root_pos h4)
  exact h A m hm

/-- Trees of the maps of random size. -/
theorem raw_nodes {Q : Both2 → Prop} (hQ : PairNodes Q) (mQ : MeasurableSet {e | Q e}) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem)
    (hpm : IsMarkedPrimaryExtraction p) : ∀ᵐ ω ∂p.law, ∀ A, Q (seen ((p.limit ω).tree A)) := by
  have hp := hpm.1
  obtain ⟨t, ht, Y, _, y, ys, yp, yf, ym, yg⟩ := free_nodes hQ h1 h3 p.scale (fun j => (hp.2.1 j).1) hp.1
  obtain ⟨b1, b2⟩ := P1311.borel_input
  obtain ⟨b3, b4⟩ := P661.borel_node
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
  refine ae_all_iff.2 fun A => ?_
  have mA : MeasurableSet {t : S12.PrimaryInput | Q (seen (t A))} := (seen_continuous.measurable.comp (measurable_pi_apply A)) mQ
  have h4 : ∀ᵐ t ∂y.law.map (fun ω => (y.limit ω).tree), t ∈ {t : S12.PrimaryInput | Q (seen (t A))} :=
    (ae_map_iff ym.aemeasurable mA).2 (yg.mono fun ω h => h.2 A)
  rw [← hlaw] at h4
  exact ae_of_ae_map mp.aemeasurable h4

end CriticalFK.P1771
