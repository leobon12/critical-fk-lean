import CriticalFK.P1679Abs
import CriticalFK.P1679Bound
import CriticalFK.P1645Plan

/-! P1679: **`P1645.Gap6`**: source and path at an address of the limit, given everything above it, for both kinds of extraction. -/
noncomputable section
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1679
open S48 I01 S03 P659 P1160 P1645

theorem sideOf_sideAddress (s : Bool) (a : List ℕ) : P661.sideOf (sideAddress s a) = (s, a) := by
  cases s <;> cases a <;> rfl

/-- Free pairs along a subsequence of given scales, with the pair of fans behind them. -/
theorem free_exists (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (P : ℕ → ℝ) (hP : ∀ j, 0 < P j)
    (hPl : Tendsto P atTop atTop) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ (Y : Type) (_ : MeasurableSpace Y) (p : PrimaryData Y), p.scale = P ∘ s ∧
      IsProbabilityMeasure p.law ∧ (∀ j, Measurable (p.finite j) ∧ p.law.map (p.finite j) = pairLaw (p.scale j)) ∧
      ∃ (Ω Z : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Z) (T : TreeSpace Ω) (Φ : FanSpace T Z), IsFan Φ ∧ Φ.start = none ∧
      ∃ q : Y → ℝ × (Bool → Z), Measurable q ∧ p.law.map q = pairFanLaw Φ ∧
      ∀ᵐ y ∂p.law, P964.Conv p y ∧ ∀ s, (∀ b, Φ.path ((q y).2 s) b ∈ P660.RankSet) ∧ ∀ a,
        pathAt (p.limit y) (sideAddress s a) = P661.limPath (Φ.path ((q y).2 s) a) ((q y).1 * Φ.size ((q y).2 s) a) ∧
        (p.limit y).sources (Encodable.encode (sideAddress s a)) = Φ.marks ((q y).2 s) a 0 ∧
        S07.perimeter (Φ.path ((q y).2 s) a) 0 = 1 := by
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
  have fb : IsProbabilityMeasure fairBit := fairBit_probability
  have hlq : law.map q = pairFanLaw Φ := by
    have h2 := congrArg (Measure.map Prod.snd) hl'
    rw [Measure.map_map measurable_snd hq, Measure.map_snd_prod, measure_univ, one_smul] at h2
    exact h2
  have nice : ∀ᵐ q ∂pairFanLaw Φ, ∀ s b, Φ.path (q.2 s) b ∈ P660.RankSet := ae_all_iff.2 fun s => Measure.quasiMeasurePreserving_snd.ae
    ((Measure.quasiMeasurePreserving_eval (μ := fun _ : Bool => Φ.law) s).ae ((P912.paths_ae h).mono fun z hz b => (hz b).2))
  have typ : ∀ᵐ y ∂law, P1376.Typical Φ (q y) ∧ ∀ s b, Φ.path ((q y).2 s) b ∈ P660.RankSet := by
    have h1 := (P1376.typical_ae h).and nice
    rw [← hlq] at h1
    exact ae_of_ae_map a3.aemeasurable h1
  have hsl : Tendsto R.scale atTop atTop := hPl.comp hs.tendsto_atTop
  have hpl : ∀ᵐ y ∂law, 0 < (R.q y).2.1 ∧ P661.Placed Φ R y := by
    filter_upwards [a6] with y ⟨b1, _, b2, b3⟩
    exact ⟨b1, b2, fun ε hε => (b3 ε hε).1, fun ε hε => (b3 ε hε).2⟩
  have hc : ∀ᵐ y ∂law, R.Conv Φ y := by
    filter_upwards [hpl, typ] with y b h2 using P661.conv_of h0 hsl b.2 b.1 fun s => (h2.1.pair s).1
  have hfin : ∀ P : ℝ, Measurable fun x : PalmSample => finitePrimary x P (pairAreaUnit P) := fun P =>
    Measurable.of_eval fun a => P505.finitePrimary_measurable P (pairAreaUnit P) a
  have hN : ∀ A, AEMeasurable (R.node Φ A) R.law := P661.node_aemeasurable (fun j => (hfin _).comp (a2 j).1) hc
  have hw : ∀ᵐ y ∂law, ∀ j, palmWeight (R.scale j) (R.x j y) ≠ 0 := ae_all_iff.2 fun j => by
    have := free_weight (R.scale j)
    rw [← show law.map (x j) = pairLaw (R.scale j) from (a2 j).2] at this
    exact ae_of_ae_map (a2 j).1.aemeasurable this
  refine ⟨s, hs, Y, i5, R.data Φ, rfl, a1, a2, Ω, Z, i1, i3, T, Φ, h, h0, q, a3, hlq, ?_⟩
  filter_upwards [hc, P661.tree_version hN, typ, hpl, hw] with y h1 h2 h3 ⟨b1, b2⟩ h4
  have ga : P661.GoodAt Φ R y := ⟨h2, fun s => (h3.1.pair s).1, b1⟩
  have e1 : ∀ A, ((R.data Φ).limit y).tree A = R.node Φ A y := h2
  refine ⟨⟨h4, fun A => (P661.labels_of h0 b2 ga h1 A).1, fun A => (P661.labels_of h0 b2 ga h1 A).2.2.2, fun A => ?_⟩,
    fun s => ⟨h3.2 s, fun a => ⟨?_, ?_, (h3.1.pair s).1.one a⟩⟩⟩
  · have e0 : ((R.data Φ).limit y).perimeter [] = (R.q y).2.1 := by
      rw [perimeter_start]
      change P1311.start (R.tree Φ y []) = _
      rw [h2]
      change P661.limPath _ _ 0 0 + P661.limPath _ _ 0 1 = _
      rw [P661.limPath_start]
      change (R.q y).2.1 * Φ.size ((R.q y).2.2 false) [] * S07.perimeter (Φ.path ((R.q y).2.2 false) []) 0 = _
      rw [(h3.1.pair false).1.one]
      change (R.q y).2.1 * 1 * 1 = _
      ring
    unfold val
    rw [e0, e1]
    exact fan_good h3.1 b1 _ _ _ _
  · unfold pathAt
    rw [e1]
    change P661.limPath (Φ.path ((q y).2 (P661.sideOf (sideAddress s a)).1) (P661.sideOf (sideAddress s a)).2) _ = _
    rw [sideOf_sideAddress]
  · rw [show ((R.data Φ).limit y).sources (Encodable.encode (sideAddress s a)) = _ from R.sources_encode Φ y _, sideOf_sideAddress]

/-- The addresses which are read for `a`: all prefixes. -/
def pre (a : List ℕ) : Fin (a.length + 1) → List ℕ := fun i => a.take i

/-- Everything of `ChainLaw` from the values at the prefixes. -/
def arrange {n : ℕ} (e : Vals (n + 1)) : (Up n × ℝ) × S12.SidePath :=
  (((fun i => (e i.castSucc).1, fun i => (e i.castSucc).2, P1153.tot (e (Fin.last n)).1 0), (e (Fin.last n)).2), (e (Fin.last n)).1)

theorem arrange_measurable (n : ℕ) : Measurable (arrange (n := n)) := by
  have h : ∀ i, Measurable fun e : Vals (n + 1) => e i := fun i => measurable_pi_apply i
  exact (((measurable_pi_iff.2 fun i => (h _).fst).prodMk ((measurable_pi_iff.2 fun i => (h _).snd).prodMk
    ((P1311.tot_measurable 0).comp (h _).fst))).prodMk (h _).snd).prodMk (h _).fst

theorem perimeter_path (L : PrimaryLimit) (A : S12.Address) : L.perimeter A = P1153.tot (pathAt L A) 0 := by
  unfold PrimaryLimit.perimeter PrimaryLimit.node pathAt
  cases L.tree A with
  | inl u =>
    change (0 : ℝ) = (GMCTilings.stepPath 1 fun _ => (0 : EuclideanSpace ℝ (Fin 2))) 0 0 + (GMCTilings.stepPath 1 fun _ => (0 : EuclideanSpace ℝ (Fin 2))) 0 1
    have e : (GMCTilings.stepPath 1 fun _ => (0 : EuclideanSpace ℝ (Fin 2))) 0 = 0 := by
      unfold GMCTilings.stepPath
      rw [dite_eq_left one_pos]
      rfl
    rw [e]
    simp
  | inr v => rfl

theorem arrange_lims (L : PrimaryLimit) (s : Bool) (a : List ℕ) : arrange (lims L s (pre a)) =
    ((above L s a, L.sources (Encodable.encode (sideAddress s a))), pathAt L (sideAddress s a)) := by
  have e : pre a (Fin.last a.length) = a := List.take_length
  unfold arrange above lims
  simp only [e, perimeter_path]
  rfl

/-- **Null sets pass from the pair of fans to the limit of an extraction.** -/
theorem lims_ac {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {p : PrimaryData Ω} {y : PrimaryData Y} (X : P964.Ext p) (hB : Bound p)
    {t : ℕ → ℕ} (ht : StrictMono t) (ys : y.scale = p.scale ∘ t) (yp : IsProbabilityMeasure y.law)
    (yf : ∀ j, Measurable (y.finite j) ∧ y.law.map (y.finite j) = pairLaw (y.scale j)) (yc : ∀ᵐ ω ∂y.law, P964.Conv y ω)
    (s : Bool) {N : ℕ} (as : Fin N → List ℕ) :
    AEMeasurable (fun ω => lims (p.limit ω) s as) p.law ∧ AEMeasurable (fun ω => lims (y.limit ω) s as) y.law ∧
    p.law.map (fun ω => lims (p.limit ω) s as) ≪ y.law.map (fun ω => lims (y.limit ω) s as) := by
  have pp := X.prob
  have hyP : Tendsto y.scale atTop atTop := by rw [ys]; exact X.scale.comp ht.tendsto_atTop
  have mr : Measurable fun ω => (p.limit ω).perimeter [] := measurable_fst.comp (val_measurable X.tree [])
  have mo := obs_measurable s as
  have c1 : ∀ᵐ ω ∂p.law, Tendsto (fun j => num (p.scale (t j)) (obs s as (p.finite (t j) ω))) atTop (𝓝 (lims (p.limit ω) s as)) :=
    X.conv.mono fun ω h => (num_tendsto X.scale h s as).comp ht.tendsto_atTop
  have c2 : ∀ᵐ ω ∂y.law, Tendsto (fun j => num (y.scale j) (obs s as (y.finite j ω))) atTop (𝓝 (lims (y.limit ω) s as)) :=
    yc.mono fun ω h => num_tendsto hyP h s as
  have mf : ∀ j, Measurable fun ω => num (p.scale (t j)) (obs s as (p.finite (t j) ω)) := fun j => (num_measurable _).comp (mo.comp (X.finite _))
  have mg : ∀ j, Measurable fun ω => num (y.scale j) (obs s as (y.finite j ω)) := fun j => (num_measurable _).comp (mo.comp (yf j).1)
  have mu := aemeasurable_of_tendsto_metrizable_ae atTop (fun j => (mf j).aemeasurable) c1
  have mv := aemeasurable_of_tendsto_metrizable_ae atTop (fun j => (mg j).aemeasurable) c2
  refine ⟨mu, mv, Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_⟩
  rw [Measure.map_apply_of_aemeasurable mv hS] at h0
  have key : ∀ m : ℕ, ∀ᵐ ω ∂p.law, ω ∈ {ω | ((m : ℝ) + 2)⁻¹ < (p.limit ω).perimeter [] ∧ (p.limit ω).perimeter [] < (m : ℝ) + 2} →
      lims (p.limit ω) s as ∈ Sᶜ := by
    intro m
    have hm : (1 : ℝ) < (m : ℝ) + 2 := by have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith
    obtain ⟨K, hK, hbound⟩ := hB _ hm
    refine limit_null (μ := p.law) (ν := y.law) (K := K) (f := fun j ω => num (p.scale (t j)) (obs s as (p.finite (t j) ω)))
      (g := fun j ω => num (y.scale j) (obs s as (y.finite j ω)))
      (u := fun ω => lims (p.limit ω) s as) (v := fun ω => lims (y.limit ω) s as)
      (Wj := fun j => {ω | Window ((m : ℝ) + 2) (p.scale (t j)) s (readCode (p.finite (t j) ω))})
      mf mg mu mv
      (fun j => (readCode_measurable.comp (X.finite _)) (MeasurableSet.of_discrete (s := {c | Window ((m : ℝ) + 2) (p.scale (t j)) s c})))
      hK c1 c2 ?_ ((measurableSet_lt measurable_const mr).inter (measurableSet_lt mr measurable_const)) ?_ hS.compl.nullMeasurableSet
      (measure_eq_zero_iff_ae_notMem.1 h0)
    · filter_upwards [X.conv] with ω q q4
      have q5 := ((read_tendsto X.scale q.weight q.node (q.good []).root s []).1 (!s)).comp ht.tendsto_atTop
      filter_upwards [q5.eventually (lt_mem_nhds q4.1), q5.eventually (gt_mem_nhds q4.2)] with j r1 r2
      exact ⟨r1.le, r2.le⟩
    · filter_upwards [ht.tendsto_atTop.eventually hbound] with j hj V hV
      have hV' := num_measurable (N := N) (p.scale (t j)) hV
      have hj' := hj s N as _ hV'
      have m1 : MeasurableSet {x | obs s as x ∈ num (p.scale (t j)) ⁻¹' V} := mo hV'
      have m2 : MeasurableSet {x | Window ((m : ℝ) + 2) (p.scale (t j)) s (readCode x) ∧ obs s as x ∈ num (p.scale (t j)) ⁻¹' V} :=
        (readCode_measurable (MeasurableSet.of_discrete (s := {c | Window ((m : ℝ) + 2) (p.scale (t j)) s c}))).inter m1
      have es : y.scale j = p.scale (t j) := by rw [ys]; rfl
      have l2 := (yf j).2
      rw [es] at l2
      rw [← l2, Measure.map_apply (X.finite _) m2, Measure.map_apply (yf j).1 m1] at hj'
      rw [es]
      exact hj'
  rw [Measure.map_apply_of_aemeasurable mu hS]
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [ae_all_iff.2 key, X.conv] with ω h hc
  have h4 := (hc.good []).root
  change 0 < (p.limit ω).perimeter [] at h4
  obtain ⟨m, hm⟩ := exists_nat_gt (max ((p.limit ω).perimeter []) ((p.limit ω).perimeter [])⁻¹)
  refine h m ⟨?_, ?_⟩
  · refine inv_lt_of_inv_lt₀ h4 ?_
    linarith [le_max_right ((p.limit ω).perimeter []) ((p.limit ω).perimeter [])⁻¹]
  · linarith [le_max_left ((p.limit ω).perimeter []) ((p.limit ω).perimeter [])⁻¹]

/-- `ChainLaw` from the chain of one fan. -/
theorem chain_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hC : FanChain) : ChainLaw := by
  intro Ω _ p hp hm s a
  obtain ⟨X, hB⟩ := ext_of h1 h3 hp hm
  obtain ⟨t, ht, Y, _, y, ys, yp, yf, Ω', Z, _, _, T, Φ, h, h0, q, mq, lq, hy⟩ := free_exists h1 h3 p.scale X.pos X.scale
  have pp := X.prob
  have hΦ := h.2.2.2.1
  obtain ⟨mu, mv, ac⟩ := lims_ac X hB ht ys yp yf (hy.mono fun _ h => h.1) s (pre a)
  have sf : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
  obtain ⟨ms, ⟨μ₁, f1, c1⟩, μ₂, f2, c2⟩ := scaled_chain hC h h0 a mixedLength
  have mA := arrange_measurable a.length
  -- the law of the pair of fans
  have ly : (y.law.map fun ω => lims (y.limit ω) s (pre a)).map arrange = (mixedLength.prod Φ.law).map (scaled Φ a) := by
    have e1 : (mixedLength.prod Φ.law) = y.law.map fun ω => ((q ω).1, (q ω).2 s) := by
      have m1 : Measurable (Prod.map id fun f : Bool → Z => f s : ℝ × (Bool → Z) → ℝ × Z) := measurable_id.prodMap (measurable_pi_apply s)
      have e2 : (fun ω => ((q ω).1, (q ω).2 s)) = (Prod.map id fun f : Bool → Z => f s) ∘ q := rfl
      rw [e2, ← Measure.map_map m1 mq, lq, pairFanLaw, ← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply s), Measure.map_id,
        (measurePreserving_eval (fun _ : Bool => Φ.law) s).map_eq]
    have m2 : Measurable fun ω => ((q ω).1, (q ω).2 s) := mq.fst.prodMk ((measurable_pi_apply s).comp mq.snd)
    rw [e1, AEMeasurable.map_map_of_aemeasurable mA.aemeasurable mv, Measure.map_map ms m2]
    refine Measure.map_congr ?_
    filter_upwards [hy] with ω ⟨_, hω⟩
    obtain ⟨hr, hω⟩ := hω s
    have hz := sz_eq Φ ((q ω).2 s) a hr
    have h5 := hz a.length le_rfl
    rw [List.take_length] at h5
    simp only [Function.comp_apply]
    rw [arrange_lims]
    refine Prod.ext (Prod.ext (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) ?_)) (hω a).2.1) ?_
    · change pathAt _ _ = P661.limPath (Φ.path _ _) (_ * sz a i fun i => Φ.path _ (a.take i))
      rw [hz i i.2.le]; exact (hω _).1
    · exact (hω _).2.1
    · change PrimaryLimit.perimeter _ _ = (q ω).1 * sz a a.length fun i => Φ.path _ (a.take i)
      rw [perimeter_path, (hω a).1, h5]
      change P661.limPath _ _ 0 0 + P661.limPath _ _ 0 1 = _
      rw [P661.limPath_start, (hω a).2.2, mul_one]
    · change pathAt _ _ = P661.limPath (Φ.path _ _) (_ * sz a a.length fun i => Φ.path _ (a.take i))
      rw [h5]; exact (hω a).1
  -- the law of the limit
  set F : Ω → (Up a.length × ℝ) × S12.SidePath := fun ω =>
    ((above (p.limit ω) s a, (p.limit ω).sources (Encodable.encode (sideAddress s a))), pathAt (p.limit ω) (sideAddress s a)) with hF
  have eF : F = arrange ∘ fun ω => lims (p.limit ω) s (pre a) := funext fun ω => (arrange_lims _ s a).symm
  have mF : AEMeasurable F p.law := by rw [eF]; exact mA.comp_aemeasurable mu
  have aF : p.law.map F ≪ (mixedLength.prod Φ.law).map (scaled Φ a) := by
    rw [eF, ← AEMeasurable.map_map_of_aemeasurable mA.aemeasurable mu, ← ly]
    exact ac.map mA
  have l1 : (p.law.map F).map Prod.fst = p.law.map fun ω => (F ω).1 := AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable mF
  have l2 : (p.law.map fun ω => (F ω).1).map Prod.fst = p.law.map fun ω => (F ω).1.1 :=
    AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable mF.fst
  have s1 : SFinite (S07.uniformSplitLaw 1) := by
    have := P488.split_prob h.1
    infer_instance
  have s2 : SFinite seedLaw := by unfold seedLaw; infer_instance
  refine ⟨mF.fst.fst, mF.fst.snd, mF.snd, ?_, ?_⟩
  · have a1 : (p.law.map fun ω => (F ω).1) ≪ μ₁.prod seedLaw := by
      rw [← l1]
      refine (aF.map measurable_fst).trans ?_
      rw [Measure.map_map measurable_fst ms]
      exact c1
    have a2 := ac_marginal_prod a1
    rw [l2] at a2
    exact a2
  · have a2 := ac_marginal (read_measurable a.length) (aF.trans c2)
    rw [l1] at a2
    exact a2

/-- **`P1645.Gap6`.** The existence of the tree and the fan theorem are the named statements `S48.TreeExists`, `S48.FanTheorem`. -/
theorem Gap6_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P1645.Gap6 := chain_of h1 h3

end CriticalFK.P1679
#print axioms CriticalFK.P1679.Gap6_of
