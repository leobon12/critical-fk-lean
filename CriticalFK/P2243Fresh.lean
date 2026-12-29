import CriticalFK.P2243Law
import CriticalFK.P2243Plain

/-! P2243, Way B: `P1404.slice` for the new tapes (`ShownSlice`) from `Blind`, `HeadEven`, `Mean`, `OneBlock`. For one raw key k with run r the events "head = a" (a = 0, …, r) have equal
masses, on each of them the old tapes are independent, and the new tapes are the old ones with one coordinate shifted by a. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P2243
open I01 P562 P564 P1404

variable {c : FiniteChartCode}

theorem head_measurable : Measurable panelHead :=
  P1302.caller_reader [] fun _ M t _ => panelHead (P564.tapeAt M t (ST1.cornerMarks _,0))

/-- Any set is cut by a countable measurable partition. -/
theorem cut_sum {α ι : Type*} [MeasurableSpace α] [Countable ι] (μ : Measure α) (T : Set α) {A : ι → Set α} (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) (hT : T ⊆ ⋃ i, A i) : μ T = ∑' i, μ (A i ∩ T) := by
  have h : μ.restrict T (⋃ i, A i) = ∑' i, μ.restrict T (A i) := measure_iUnion hd hA
  rw [Measure.restrict_apply (.iUnion hA), inter_eq_self_of_subset_right hT] at h
  rw [h]
  exact tsum_congr fun i => Measure.restrict_apply (hA i)

/-- For one raw key. -/
theorem shown_key (h1 : Blind) (h2 : HeadEven) (h3 : Mean) (h4 : OneBlock) (hc : c.Separable) (hs : Stable c) {P : ℝ} (hP : 0 < P) (m : MosaicMarks) (k : RawChartKey c)
    {S : Set (Fin c.blocks → BlockSeeds)} (hS : MeasurableSet S) :
    pairLaw P {x | (Good c P x m ∧ rawChartKey c x P m ∈ ({k} : Set _)) ∧ shownTapes c P (x,m) ∈ S} =
      pairLaw P {x | Good c P x m ∧ rawChartKey c x P m ∈ ({k} : Set _)} * (Measure.pi fun _ : Fin c.blocks => blockSeedsLaw) S := by
  have : MeasurableSingletonClass (BlockAtoms c) := Pi.instMeasurableSingletonClass
  have : MeasurableSingletonClass (RawChartKey c) := Prod.instMeasurableSingletonClass
  by_cases hb : ∃ b n, headSlot c b = some n
  swap
  · push Not at hb
    have e : ∀ x, shownTapes c P (x,m) = plainTapes c P (x,m) := fun x => funext fun b =>
      shown_none (by cases h : headSlot c b with | none => rfl | some n => exact absurd h (hb b n))
    simp only [e]
    have h := plain_slice hc hs hP m {k} MeasurableSet.univ (fun _ _ _ => trivial) hS
    simp only [mem_univ, and_true] at h
    exact h
  obtain ⟨b, n, hn⟩ := hb
  set L := (blockDisks (k.1 b)).length with hL
  set r := firstRun (k.1 b) n with hr
  set G : Set PalmSample := {x | Good c P x m ∧ rawChartKey c x P m ∈ ({k} : Set _)} with hG
  have hj : Measurable fun x : PalmSample => (x,m) := measurable_id.prodMk measurable_const
  have mG : MeasurableSet G := (measurableSet_setOfPred.2 ((good_measurable c P).comp hj)).inter
    (((rawChartKey_measurable c P).comp hj) (measurableSet_singleton k))
  have atom : ∀ x ∈ G, actualBlockAtom c b x P m = k.1 b := fun x hx => congrFun (congrArg Prod.fst (show rawChartKey c x P m = k from hx.2)) b
  have ring : ∀ x ∈ G, ringRun x = r ∧ panelHead x ≤ r := by
    intro x hx
    obtain ⟨-, g2, g3⟩ := h4 c hc x P m hx.1.2.2 hx.1.1 b n hn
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
      obtain rfl := (h4 c hc x P m hx.1.2.2 hx.1.1 b n hn).1 b' n' h
      obtain rfl : n' = n := Option.some.inj (h.symm.trans hn)
      rw [shown_some h, atom x hx]
      simp only [true_and]
      rfl
  -- all heads have the same mass
  have even : ∀ a ≤ r, pairLaw P (G ∩ {x | panelHead x = a}) = pairLaw P (G ∩ {x | panelHead x = 0}) := by
    intro a ha
    have hb : ∀ x y, Swap x y → x ∈ G → y ∈ G := fun x y h hx => by
      obtain ⟨g1, g2⟩ := h1 c hc P m x y h hx.1
      exact ⟨g1, (show rawChartKey c y P m = k from g2.trans hx.2)⟩
    have e : ∀ a, G ∩ {x | panelHead x = a} = G ∩ {x | ringRun x = r ∧ panelHead x = a} := fun a => by
      ext x; exact ⟨fun h => ⟨h.1, (ring x h.1).1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    rw [e, e]
    exact h2 P hP G mG hb r a 0 ha (Nat.zero_le _)
  have mH : ∀ a, MeasurableSet (G ∩ {x | panelHead x = a}) := fun a => mG.inter (head_measurable (measurableSet_singleton a))
  have split : ∀ T : Set PalmSample, pairLaw P (G ∩ T) = ∑ a ∈ Finset.range (r + 1), pairLaw P ((G ∩ {x | panelHead x = a}) ∩ T) := by
    intro T
    have h := cut_sum (pairLaw P) (G ∩ T) (A := fun a : Fin (r + 1) => G ∩ {x | panelHead x = a.val}) (fun a => mH a)
      (fun a a' h => Set.disjoint_left.2 fun x hx hx' => h (Fin.ext (hx.2.symm.trans hx'.2)))
      fun x hx => mem_iUnion.2 ⟨⟨panelHead x, Nat.lt_succ_of_le (ring x hx.1).2⟩, hx.1, rfl⟩
    rw [h, tsum_fintype, Finset.sum_range]
    refine Finset.sum_congr rfl fun a _ => congrArg (pairLaw P) ?_
    ext x
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.1, h.2⟩⟩
  have hsh : ∀ a, Measurable (moved b L a r : (Fin c.blocks → BlockSeeds) → _) := by
    intro a
    refine measurable_pi_iff.2 fun b' => measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun q => ?_
    have h0 : Measurable fun w : Fin c.blocks → BlockSeeds => w b' i q := (measurable_pi_apply q).comp ((measurable_pi_apply i).comp (measurable_pi_apply b'))
    unfold moved
    split_ifs
    · exact (show Measurable (shift a r) by unfold shift; fun_prop).comp h0
    · exact h0
  set ν := Measure.pi fun _ : Fin c.blocks => blockSeedsLaw
  have part : ∀ a ∈ Finset.range (r + 1), pairLaw P ((G ∩ {x | panelHead x = a}) ∩ {x | shownTapes c P (x,m) ∈ S}) =
      pairLaw P (G ∩ {x | panelHead x = 0}) * ν {w | moved b L a r w ∈ S} := by
    intro a ha
    rw [← even a (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))]
    refine Eq.trans (congrArg (pairLaw P) ?_) (plain_slice hc hs hP m {k} (H := {x | panelHead x = a}) (head_measurable (measurableSet_singleton a)) (fun _ _ h => h) (hsh a hS))
    ext x
    refine and_congr_right fun hx => ?_
    simp only [mem_ofPred_eq]
    rw [shown x hx.1, show panelHead x = a from hx.2]
  have total : pairLaw P G = ((r + 1 : ℕ) : ℝ≥0∞) * pairLaw P (G ∩ {x | panelHead x = 0}) := by
    have h := split univ
    simp only [inter_univ] at h
    rw [h, Finset.sum_congr rfl fun a ha => even a (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  change pairLaw P (G ∩ {x | shownTapes c P (x,m) ∈ S}) = pairLaw P G * ν S
  rw [split, Finset.sum_congr rfl part, ← Finset.mul_sum, h3 _ b L r S hS, total]
  ring

/-- **Raw key and new tapes are independent on the good charts.** -/
theorem shown_slice (h1 : Blind) (h2 : HeadEven) (h3 : Mean) (h4 : OneBlock) : ShownSlice := by
  intro c hc hs P hP m K S hS
  have : MeasurableSingletonClass (BlockAtoms c) := Pi.instMeasurableSingletonClass
  have : MeasurableSingletonClass (RawChartKey c) := Prod.instMeasurableSingletonClass
  have hj : Measurable fun x : PalmSample => (x,m) := measurable_id.prodMk measurable_const
  have hk := (rawChartKey_measurable c P).comp hj
  have cut : ∀ T : Set PalmSample, pairLaw P {x | (Good c P x m ∧ rawChartKey c x P m ∈ K) ∧ x ∈ T} =
      ∑' k : K, pairLaw P {x | (Good c P x m ∧ rawChartKey c x P m ∈ ({k.1} : Set _)) ∧ x ∈ T} := by
    intro T
    rw [cut_sum (pairLaw P) _ (A := fun k : K => {x | rawChartKey c x P m = k.1}) (fun k => hk (measurableSet_singleton k.1))
      (fun k k' h => Set.disjoint_left.2 fun x hx hx' => h (Subtype.ext (Eq.trans (Eq.symm hx) hx'))) fun x hx => mem_iUnion.2 ⟨⟨_, hx.1.2⟩, rfl⟩]
    refine tsum_congr fun k => congrArg (pairLaw P) ?_
    ext x
    exact ⟨fun h => ⟨⟨h.2.1.1, h.1⟩, h.2.2⟩, fun h => ⟨h.1.2, ⟨h.1.1, by have e : rawChartKey c x P m = k.1 := h.1.2; rw [e]; exact k.2⟩, h.2⟩⟩
  have e := cut univ
  simp only [mem_univ, and_true] at e
  rw [e, ← ENNReal.tsum_mul_right]
  refine (cut {x | shownTapes c P (x,m) ∈ S}).trans (tsum_congr fun k => ?_)
  exact shown_key h1 h2 h3 h4 hc hs hP m k.1 hS

end CriticalFK.P2243
