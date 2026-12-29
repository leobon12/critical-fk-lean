import CriticalFK.P1158Volume
import CriticalFK.P1157

/-! P1158: the repaired holes and the outside reading are Borel (method of P1157). -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1158
open I01 P564 P594

section
open scoped CriticalFK.P505

theorem detachedList_measurable {k : ℕ} (y : ST1.Sample (ST4.size k)) (c : FanCaller (ST1.representative y.1)) :
    Measurable (β := List (FanCaller (ST1.representative y.1)))
      (fun u : Seeds => (callerTrace (k := k) (y,u) c).map (detachedCaller (k := k) (y,u) c)) := by
  have hmap (l : List (PeelEvent (ST1.representative y.1))) :
      Measurable (β := List (FanCaller (ST1.representative y.1)))
        (fun u : Seeds => l.map (detachedCaller (k := k) (y,u) c)) := by
    induction l with
    | nil => exact measurable_const
    | cons a l ih =>
      exact (measurable_of_countable (fun q => q.1 :: q.2)).comp
        ((P505.detachedCaller_measurable y c a).prodMk ih)
  exact P505.measurable_varying hmap (P505.callerTrace_measurable y c)

theorem cut_seed {k : ℕ} (y : ST1.Sample (ST4.size k)) (t : ST1.Flag (ST4.size k)) (a : S12.Address) :
    Measurable fun u : Seeds => Cut ⟨k,(y,u),t⟩ a := by
  let G : List (FanCaller (ST1.representative y.1)) × Option (FanCaller (ST1.representative y.1)) → Prop :=
    fun q => ∃ d, q.2 = some d ∧ d ∈ q.1
  let F : Seeds → Option (FanCaller (ST1.representative y.1)) → List (FanCaller (ST1.representative y.1)) :=
    fun u o => match o with
      | none => []
      | some g => (callerTrace (k := k) (y,u) g).map (detachedCaller (k := k) (y,u) g)
  have hF : Measurable fun u => F u (P505.finiteTape y t a.dropLast u) := by
    refine P505.measurable_varying (f := F) (fun o => ?_) (P505.finiteCaller_measurable y t a.dropLast)
    cases o with
    | none => exact measurable_const
    | some g => exact detachedList_measurable y g
  have h := (measurable_of_countable G).comp (hF.prodMk (P505.finiteCaller_measurable y t a))
  convert h using 1
  funext u
  refine propext ⟨?_, ?_⟩
  · rintro ⟨d, g, hd, hg, e, he, rfl⟩
    refine ⟨_, hd, ?_⟩
    change _ ∈ F u (finiteCaller ⟨k,(y,u),t⟩ a.dropLast)
    rw [hg]
    exact List.mem_map.2 ⟨e, he, rfl⟩
  · rintro ⟨d, hd, h⟩
    change _ ∈ F u (finiteCaller ⟨k,(y,u),t⟩ a.dropLast) at h
    cases hg : finiteCaller ⟨k,(y,u),t⟩ a.dropLast with
    | none => rw [hg] at h; cases h
    | some g =>
      rw [hg] at h
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
      exact ⟨_, g, hd, hg, e, he, rfl⟩

end

theorem cut_marks {k : ℕ} (M : ST1.F (ST4.size k)) (m l : ST1.MarkTriple (ST1.representative M).1.val) (u : Seeds)
    (t : ST1.Flag (ST4.size k)) (a : S12.Address) :
    Cut ⟨k,(⟨M,m⟩,u),t⟩ a ↔ Cut ⟨k,(⟨M,l⟩,u),t⟩ a := by
  unfold Cut
  rw [P505.finiteCaller_marks m l u t a, P505.finiteCaller_marks m l u t a.dropLast]
  refine exists_congr fun d => exists_congr fun g => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [P505.callerTrace_marks m l u g]
  exact Iff.rfl

theorem cut_measurable (a : S12.Address) : Measurable fun x : PalmSample => Cut x a := by
  apply P191.measurable_sigma_out
  intro k
  apply measurable_from_prod_countable_left
  intro t
  have hf : Measurable fun q : ST1.F (ST4.size k) × Seeds =>
      Cut (tapeAt q.1 t (ST1.cornerMarks _,q.2)) a :=
    measurable_from_prod_countable_right fun M => cut_seed ⟨M,ST1.cornerMarks _⟩ t a
  have hc : Measurable fun y : ST1.Sample (ST4.size k) => y.1 :=
    P191.measurable_sigma_out _ fun _ => measurable_const
  convert hf.comp ((hc.comp measurable_fst).prodMk measurable_snd) using 1
  funext x
  exact propext (cut_marks x.1.1 x.1.2 (ST1.cornerMarks _) x.2 t a)

/-- Side number N belongs to the set S. -/
def HasSide {k : ℕ} (M : ST1.F (ST4.size k)) (S : Set (S03.TutteSide (ST1.representative M))) (N : ℕ) : Prop :=
  ∃ a ∈ S, sideNumber a = N

theorem subset_sides {k : ℕ} {M : ST1.F (ST4.size k)} {S T : Set (S03.TutteSide (ST1.representative M))} :
    S ⊆ T ↔ ∀ N, HasSide M S N → HasSide M T N := by
  refine ⟨fun h N ⟨a, ha, he⟩ => ⟨a, h ha, he⟩, fun h a ha => ?_⟩
  obtain ⟨b, hb, he⟩ := h _ ⟨a, ha, rfl⟩
  exact P656.sideNumber_injective he ▸ hb

theorem isHole_iff (c : FiniteChartCode) (P : ℝ) (l : S12.Address) (w : PalmSample × MosaicMarks) :
    IsHole c P l w ↔ Cut w.1 l ∧ (finiteCaller w.1 l).isSome ∧
      (∀ q ∈ mosaicRequests c.key.requests, ∀ d, finiteCaller w.1 l = some d →
        ∀ e, mosaicCaller w.1 q.address = some e → ¬ range e.disk.dart ⊆ range d.disk.dart) ∧
      ∃ i : ℕ, (∀ g ∈ c.groups, i ∉ g) ∧
        (∃ p, (finiteMosaicPieces w.1 P c.key.requests w.2)[i]? = some p) ∧
        ∀ N : ℕ, (∃ d, finiteCaller w.1 l = some d ∧ HasSide w.1.2.1.1.1 (range d.disk.dart) N) →
          ∃ p, (finiteMosaicPieces w.1 P c.key.requests w.2)[i]? = some p ∧
            HasSide w.1.2.1.1.1 p.ownedDarts N := by
  constructor
  · rintro ⟨h0, d, hd, h1, i, p, hp, hg, h2⟩
    refine ⟨h0, by rw [hd]; rfl, fun q hq d' hd' e he => ?_, i, hg, ⟨p, hp⟩, ?_⟩
    · obtain rfl : d = d' := Option.some.inj (hd.symm.trans hd')
      exact h1 q hq e he
    · rintro N ⟨d', hd', hN⟩
      obtain rfl : d = d' := Option.some.inj (hd.symm.trans hd')
      exact ⟨p, hp, subset_sides.1 h2 N hN⟩
  · rintro ⟨h0, hs, h1, i, hg, ⟨p, hp⟩, h2⟩
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hs
    refine ⟨h0, d, hd, fun q hq => h1 q hq d hd, i, p, hp, hg, subset_sides.2 fun N hN => ?_⟩
    obtain ⟨p', hp', h3⟩ := h2 N ⟨d, hd, hN⟩
    obtain rfl : p = p' := Option.some.inj (hp.symm.trans hp')
    exact h3

theorem ownedSide_measurable (c : FiniteChartCode) (P : ℝ) (i N : ℕ) :
    Measurable fun w : PalmSample × MosaicMarks =>
      ∃ p, (finiteMosaicPieces w.1 P c.key.requests w.2)[i]? = some p ∧
        HasSide w.1.2.1.1.1 p.ownedDarts N := by
  refine P1302.pieces_reader c P (fun x l => ∃ p, l[i]? = some p ∧
    HasSide x.2.1.1.1 p.ownedDarts N) fun M t u v l => propext ?_
  simp only [List.getElem?_map, Option.map_eq_some_iff]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, h⟩
    rw [P1115.owned_conv] at h
    exact ⟨p, hp, h⟩
  · rintro ⟨p, hp, h⟩
    refine ⟨conv u v p, ⟨p, hp, rfl⟩, ?_⟩
    rw [P1115.owned_conv]
    exact h

theorem piece_measurable (c : FiniteChartCode) (P : ℝ) (i : ℕ) :
    Measurable fun w : PalmSample × MosaicMarks =>
      ∃ p, (finiteMosaicPieces w.1 P c.key.requests w.2)[i]? = some p := by
  refine P1302.pieces_reader c P (fun x l => ∃ p, l[i]? = some p) fun M t u v l => propext ?_
  simp only [List.getElem?_map, Option.map_eq_some_iff]
  exact ⟨fun ⟨_, p, hp, _⟩ => ⟨p, hp⟩, fun ⟨p, hp⟩ => ⟨_, p, hp, rfl⟩⟩

theorem isHole_measurable (c : FiniteChartCode) (P : ℝ) (l : S12.Address) :
    Measurable fun w : PalmSample × MosaicMarks => IsHole c P l w := by
  simp only [isHole_iff]
  have h0 : Measurable fun x : PalmSample => ((finiteCaller x l).isSome : Prop) :=
    P1157.two_callers l [] fun _ _ o _ => (o.isSome : Prop)
  have h1 : ∀ q : MosaicRequest, Measurable fun x : PalmSample => ∀ d, finiteCaller x l = some d →
      ∀ e, mosaicCaller x q.address = some e → ¬ range e.disk.dart ⊆ range d.disk.dart := fun q =>
    P1157.two_callers l q.address fun _ _ o o' => ∀ d, o = some d → ∀ e, o' = some e →
      ¬ range e.disk.dart ⊆ range d.disk.dart
  have h2 : ∀ N : ℕ, Measurable fun x : PalmSample =>
      ∃ d, finiteCaller x l = some d ∧ HasSide x.2.1.1.1 (range d.disk.dart) N := fun N =>
    P1157.two_callers l [] fun _ M o _ => ∃ d, o = some d ∧ HasSide M (range d.disk.dart) N
  exact ((cut_measurable l).comp measurable_fst).and ((h0.comp measurable_fst).and
    ((Measurable.forall fun q => measurable_const.imp ((h1 q).comp measurable_fst)).and
      (Measurable.exists fun i => measurable_const.and ((piece_measurable c P i).and
        (Measurable.forall fun N => ((h2 N).comp measurable_fst).imp (ownedSide_measurable c P i N))))))

theorem holeEvent_measurable (c : FiniteChartCode) (bound : ℕ) (P : ℝ) (l : S12.Address) :
    MeasurableSet (holeEvent c bound P l) :=
  (measurableSet_setOfPred.2 (((P1115.bounded_measurable c bound).comp measurable_snd).and
    (P1115.realized_measurable c P))).inter (measurableSet_setOfPred.2 (isHole_measurable c P l))

theorem outRead_measurable (hread : CriticalFK.I01.BlockReadoutBorel) (hcut : CriticalFK.I01.ChartCutBorel)
    (c : FiniteChartCode) (P : ℝ) (r : ∀ b, LocalReading c b) (hr : ∀ b, Measurable (r b))
    (l : S12.Address) : Measurable (outRead c P r l) := by
  have hj : Measurable fun w : PalmSample × MosaicMarks =>
      ((finitePrimary w.1 P (pairAreaUnit P),fun b => actualBlockPair c b w.1 P w.2 (r b),
        finiteChartCut c w.1 P w.2) : BlockJoint c) :=
    ((P1157.tree_measurable P).comp measurable_fst).prodMk
      ((measurable_pi_iff.2 fun b => hread.2 c b P (r b) (hr b)).prodMk (hcut c P))
  have hl : Measurable (rawLocal c P r) := (continuous_localOf c).measurable.comp hj
  refine (((P1157.outTree_measurable P l).comp measurable_fst).prodMk hl).prodMk
    ((measurable_pi_iff.2 fun a => ?_).prodMk
      (((P1157.diskPerimeter_measurable l).comp measurable_fst).prodMk
        ((P1157.sphereSize_measurable.sub (P1157.diskSize_measurable l)).comp measurable_fst)))
  by_cases h : l <+: a
  · simp only [h, ite_true]
    exact measurable_const
  · simp only [h, ite_false]
    exact ((measurable_of_countable (fun p : Prop => decide p)).comp
      (isHole_measurable c P a)).prodMk ((P1157.diskPerimeter_measurable a).comp measurable_fst)

end CriticalFK.P1158
