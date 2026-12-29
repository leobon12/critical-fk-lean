import CriticalFK.K23Slice
import CriticalFK.P2243Even
import CriticalFK.P2243Mean
import CriticalFK.P2243One
import CriticalFK.P2243Modes

/-! K23: for fixed marks the NEW tapes (`P2243.shownSeeds`) and the tapes of the entries are independent, exactly, of raw key, header and fillings of the entries on the good charts.
All heads 0, …, r have the same mass there (`P2243.headEven_of`), and the mean over the heads of the laws of the shifted tapes is the law of the tapes (`P2243.mean_of`). -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.K23
open I01 P1404 P562 P564 P1191 P2118 P2243

attribute [-instance] CriticalFK.P165.instMeasurableSpaceOptionNat_criticalFK

variable {c : FiniteChartCode} {I : Finset ℕ} {P : ℝ}

/-- **Raw key, header and fillings are blind for `Swap`.** -/
theorem heard_blind (hc : c.Separable) {x y : PalmSample} {m : MosaicMarks} (hs : Swap x y) (hg : Good c P x m) :
    Good c P y m ∧ heard c I P (y,m) = heard c I P (x,m) := by
  obtain ⟨g1, g2⟩ := blind_of c hc P m x y hs hg
  refine ⟨g1, Prod.ext g2 (Prod.ext (header_of hc hs hg) (funext fun i => ?_))⟩
  have key : ∀ z : PalmSample, codeFilling (entryCode c P i (z,m)) = ((nuisanceEntry c z P m i).map (·.disk.filling)).getD ⟨0,S03.pointDisk⟩ := by
    intro z
    change (((nuisanceEntry c z P m i).map (·.disk)).map (·.filling)).getD _ = _
    rw [Option.map_map]; rfl
  change codeFilling (entryCode c P i (y,m)) = codeFilling (entryCode c P i (x,m))
  rw [key, key, (modes_of hc hs hg).2]

theorem entryLaw_prob (I : Finset ℕ) : IsProbabilityMeasure (entryTapesLaw I) := by
  have : IsProbabilityMeasure seedsLaw := P1302.seedsLaw_prob
  exact entryTapesLaw_probability I

/-- `P2243.Mean` with the tapes of the entries beside it. -/
theorem mean_all (b : Fin c.blocks) (L r : ℕ) {S : Set ((Fin c.blocks → BlockSeeds) × (I → Seeds))} (hS : MeasurableSet S) :
    ∑ a ∈ Finset.range (r + 1), allLaw c I {w | (moved b L a r w.1, w.2) ∈ S} = ((r + 1 : ℕ) : ℝ≥0∞) * allLaw c I S := by
  have := blockTapesLaw_probability c
  have := entryLaw_prob I
  have hm : ∀ a, MeasurableSet {w : (Fin c.blocks → BlockSeeds) × (I → Seeds) | (moved b L a r w.1, w.2) ∈ S} := fun a =>
    (((moved_measurable b L a r).comp measurable_fst).prodMk measurable_snd) hS
  have h1 : ∀ a, allLaw c I {w | (moved b L a r w.1, w.2) ∈ S} = ∫⁻ e, blockTapesLaw c {w | moved b L a r w ∈ {w | (w, e) ∈ S}} ∂entryTapesLaw I := fun a =>
    Measure.prod_apply_symm (hm a)
  have m1 : ∀ a, Measurable fun e : I → Seeds => blockTapesLaw c {w | moved b L a r w ∈ {w | (w, e) ∈ S}} := fun a => measurable_measure_prodMk_right (hm a)
  have h2 : allLaw c I S = ∫⁻ e, blockTapesLaw c {w | (w, e) ∈ S} ∂entryTapesLaw I := Measure.prod_apply_symm hS
  have m2 : Measurable fun e : I → Seeds => blockTapesLaw c {w | (w, e) ∈ S} := measurable_measure_prodMk_right hS
  rw [Finset.sum_congr rfl fun a _ => h1 a, ← lintegral_finsetSum _ fun a _ => m1 a, h2, ← lintegral_const_mul _ m2]
  exact lintegral_congr fun e => mean_of _ b L r _ ((measurable_id.prodMk measurable_const) hS)

/-- For one raw key. -/
theorem shown_key (hcb : ChartCutBorel) (hc : c.Separable) (hP : 0 < P) (m : MosaicMarks) (k : RawChartKey c) {K : Set (Heard c I)} (hK : MeasurableSet K) (hk : ∀ y ∈ K, y.1 = k)
    {S : Set ((Fin c.blocks → BlockSeeds) × (I → Seeds))} (hS : MeasurableSet S) :
    pairLaw P {x | (Good c P x m ∧ heard c I P (x,m) ∈ K) ∧ (shownTapes c P (x,m), entryTapes c I P (x,m)) ∈ S} =
      pairLaw P {x | Good c P x m ∧ heard c I P (x,m) ∈ K} * allLaw c I S := by
  by_cases hb : ∃ b n, headSlot c b = some n
  swap
  · push Not at hb
    have e : ∀ x, shownTapes c P (x,m) = plainTapes c P (x,m) := fun x => funext fun b =>
      shown_none (by cases h : headSlot c b with | none => rfl | some n => exact absurd h (hb b n))
    simp only [e]
    have h := plain_head hcb hc hP m hK MeasurableSet.univ (fun _ _ _ => trivial) hS
    simp only [mem_univ, and_true] at h
    exact h
  obtain ⟨b, n, hn⟩ := hb
  set L := (blockDisks (k.1 b)).length with hL
  set r := firstRun (k.1 b) n with hr
  set G : Set PalmSample := {x | Good c P x m ∧ heard c I P (x,m) ∈ K} with hG
  have hj : Measurable fun x : PalmSample => (x,m) := measurable_id.prodMk measurable_const
  have mG : MeasurableSet G := (measurableSet_setOfPred.2 ((good_measurable c P).comp hj)).inter (((heard_measurable hcb).comp hj) hK)
  have atom : ∀ x ∈ G, actualBlockAtom c b x P m = k.1 b := fun x hx => congrFun (congrArg Prod.fst (show rawChartKey c x P m = k from hk _ hx.2)) b
  have ring : ∀ x ∈ G, ringRun x = r ∧ panelHead x ≤ r := by
    intro x hx
    obtain ⟨-, g2, g3⟩ := oneBlock_of c hc x P m hx.1.2.2 hx.1.1 b n hn
    rw [atom x hx] at g2
    refine ⟨g2.symm, ?_⟩
    have hk : 0 < (P659.readCode x).1.1 := by rw [(P1596.central_runs P505.ring_law x hx.1.2.2).2]; exact g3
    rw [panel_head x hx.1.2.2, hr, g2]
    exact P1596.head_le _ hk
  have shown : ∀ x ∈ G, shownTapes c P (x,m) = moved b L (panelHead x) r (plainTapes c P (x,m)) := by
    intro x hx
    funext b' i q
    unfold shownTapes moved plainTapes
    dsimp only
    cases h : headSlot c b' with
    | none =>
      rw [shown_none h, ite_eq_right]
      rintro ⟨rfl, -⟩
      rw [hn] at h; cases h
    | some n' =>
      obtain rfl := (oneBlock_of c hc x P m hx.1.2.2 hx.1.1 b n hn).1 b' n' h
      obtain rfl : n' = n := Option.some.inj (h.symm.trans hn)
      rw [shown_some h, atom x hx]
      simp only [true_and]
      rfl
  have even : ∀ a ≤ r, pairLaw P (G ∩ {x | panelHead x = a}) = pairLaw P (G ∩ {x | panelHead x = 0}) := by
    intro a ha
    have hb : ∀ x y, Swap x y → x ∈ G → y ∈ G := fun x y h hx => by
      obtain ⟨g1, g2⟩ := heard_blind (I := I) hc h hx.1
      exact ⟨g1, by rw [g2]; exact hx.2⟩
    have e : ∀ a, G ∩ {x | panelHead x = a} = G ∩ {x | ringRun x = r ∧ panelHead x = a} := fun a => by
      ext x; exact ⟨fun h => ⟨h.1, (ring x h.1).1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    rw [e, e]
    exact headEven_of P hP G mG hb r a 0 ha (Nat.zero_le _)
  have mH : ∀ a, MeasurableSet (G ∩ {x | panelHead x = a}) := fun a => mG.inter (head_measurable (measurableSet_singleton a))
  have cut : ∀ T : Set PalmSample, pairLaw P (G ∩ T) = ∑ a ∈ Finset.range (r + 1), pairLaw P ((G ∩ {x | panelHead x = a}) ∩ T) := by
    intro T
    have h := cut_sum (pairLaw P) (G ∩ T) (A := fun a : Fin (r + 1) => G ∩ {x | panelHead x = a.val}) (fun a => mH a)
      (fun a a' h => Set.disjoint_left.2 fun x hx hx' => h (Fin.ext (hx.2.symm.trans hx'.2)))
      fun x hx => mem_iUnion.2 ⟨⟨panelHead x, Nat.lt_succ_of_le (ring x hx.1).2⟩, hx.1, rfl⟩
    rw [h, tsum_fintype, Finset.sum_range]
    refine Finset.sum_congr rfl fun a _ => congrArg (pairLaw P) ?_
    ext x
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.1, h.2⟩⟩
  have part : ∀ a ∈ Finset.range (r + 1), pairLaw P ((G ∩ {x | panelHead x = a}) ∩ {x | (shownTapes c P (x,m), entryTapes c I P (x,m)) ∈ S}) =
      pairLaw P (G ∩ {x | panelHead x = 0}) * allLaw c I {w | (moved b L a r w.1, w.2) ∈ S} := by
    intro a ha
    rw [← even a (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))]
    refine Eq.trans (congrArg (pairLaw P) ?_) (plain_head hcb hc hP m hK (H := {x | panelHead x = a}) (head_measurable (measurableSet_singleton a)) (fun _ _ h => h)
      ((((moved_measurable b L a r).comp measurable_fst).prodMk measurable_snd) hS))
    ext x
    refine and_congr_right fun hx => ?_
    simp only [mem_ofPred_eq]
    rw [shown x hx.1, show panelHead x = a from hx.2]
  have total : pairLaw P G = ((r + 1 : ℕ) : ℝ≥0∞) * pairLaw P (G ∩ {x | panelHead x = 0}) := by
    have h := cut univ
    simp only [inter_univ] at h
    rw [h, Finset.sum_congr rfl fun a ha => even a (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  change pairLaw P (G ∩ {x | (shownTapes c P (x,m), entryTapes c I P (x,m)) ∈ S}) = pairLaw P G * allLaw c I S
  rw [cut, Finset.sum_congr rfl part, ← Finset.mul_sum, mean_all b L r hS, total]
  ring

/-- **For fixed marks**: what is heard and the new tapes are independent on the good charts. -/
theorem shown_all (hcb : ChartCutBorel) (hc : c.Separable) (hP : 0 < P) (m : MosaicMarks) {K : Set (Heard c I)} (hK : MeasurableSet K)
    {S : Set ((Fin c.blocks → BlockSeeds) × (I → Seeds))} (hS : MeasurableSet S) :
    pairLaw P {x | (Good c P x m ∧ heard c I P (x,m) ∈ K) ∧ (shownTapes c P (x,m), entryTapes c I P (x,m)) ∈ S} =
      pairLaw P {x | Good c P x m ∧ heard c I P (x,m) ∈ K} * allLaw c I S := by
  have : MeasurableSingletonClass (BlockAtoms c) := Pi.instMeasurableSingletonClass
  have : MeasurableSingletonClass (RawChartKey c) := Prod.instMeasurableSingletonClass
  have hj : Measurable fun x : PalmSample => (x,m) := measurable_id.prodMk measurable_const
  have hk := (rawChartKey_measurable c P).comp hj
  have cut : ∀ T : Set PalmSample, pairLaw P {x | (Good c P x m ∧ heard c I P (x,m) ∈ K) ∧ x ∈ T} =
      ∑' k : RawChartKey c, pairLaw P {x | (Good c P x m ∧ heard c I P (x,m) ∈ K ∩ {y | y.1 = k}) ∧ x ∈ T} := by
    intro T
    rw [cut_sum (pairLaw P) _ (A := fun k : RawChartKey c => {x | rawChartKey c x P m = k}) (fun k => hk (measurableSet_singleton k))
      (fun k k' h => Set.disjoint_left.2 fun x hx hx' => h (Eq.trans (Eq.symm hx) hx')) fun x hx => mem_iUnion.2 ⟨_, rfl⟩]
    refine tsum_congr fun k => congrArg (pairLaw P) ?_
    ext x
    exact ⟨fun h => ⟨⟨h.2.1.1, h.2.1.2, h.1⟩, h.2.2⟩, fun h => ⟨h.1.2.2, ⟨h.1.1, h.1.2.1⟩, h.2⟩⟩
  have e := cut univ
  simp only [mem_univ, and_true] at e
  rw [e, ← ENNReal.tsum_mul_right]
  refine (cut {x | (shownTapes c P (x,m), entryTapes c I P (x,m)) ∈ S}).trans (tsum_congr fun k => ?_)
  exact shown_key hcb hc hP m k (hK.inter (measurable_fst (measurableSet_singleton k))) (fun y hy => hy.2) hS

end CriticalFK.K23
#print axioms CriticalFK.K23.shown_all
