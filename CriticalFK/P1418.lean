import CriticalFK.P1418Node
import CriticalFK.P1172Plan

/-! P1418: the chosen moduli of a limit fan are a.e. measurable (`P1172.Gap1`). -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1418
open S48 S07 P1172

theorem clock_ae : ∀ᵐ v ∂uniformSplitLaw 1, IntrinsicClock v := by
  have h : uniformSplitLaw 1 {v | IntrinsicClock v}ᶜ = 0 := by
    have hk : Measurable fun u : ℝ => cornerLaw (1 * u, 1 * (1 - u)) :=
      (P165.measurable_cornerLaw P149.L5_1_of).comp (by fun_prop)
    rw [uniformSplitLaw, Measure.bind_apply P754.measurableSet_clock.compl hk.aemeasurable]
    refine (setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_).trans lintegral_zero
    have hz : (1 * u, 1 * (1 - u)) ∈ F04.positiveQuadrant := by
      constructor
      · simpa using hu.1
      · simpa using hu.2
    exact mem_ae_iff.1 ((P151.corner_readouts hz).mono fun v hv => hv.1)
  exact mem_ae_iff.2 h

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

theorem clock_tree (hT : IsDiskTree T) : ∀ᵐ ω ∂T.law, IntrinsicClock (T.path ω) := by
  have h := clock_ae
  rw [← (P488.path_law hT).map_eq] at h
  exact ae_of_ae_map hT.2.2.1.aemeasurable h

/-- The closure maps are jointly measurable. -/
theorem measurable_map2 (hT : IsDiskTree T) (j : ℕ) : Measurable fun p : Ω × ℂ => T.map p.1 j p.2 := by
  have h1 : Measurable fun p : ClosedDisk × Ω => T.shut p.2 j p.1 :=
    measurable_uncurry_of_continuous_of_measurable (u := fun z ω => T.shut ω j z) (fun ω => (T.shut ω j).continuous) (hT.2.2.2.2.1 j)
  have hs : MeasurableSet {p : Ω × ℂ | p.2 ∈ closedBall (0 : ℂ) 1} := measurable_snd measurableSet_closedBall
  exact Measurable.dite (s := {p : Ω × ℂ | p.2 ∈ closedBall (0 : ℂ) 1})
    (f := fun p => T.shut p.1.1 j ⟨p.1.2, p.2⟩) (g := fun _ => 0)
    (h1.comp ((measurable_subtype_coe.snd.subtype_mk (h := fun p => p.2)).prodMk measurable_subtype_coe.fst)) measurable_const hs

theorem measurable_spot (hT : IsDiskTree T) (j : ℕ) (u : ℝ) : Measurable (spot T j u) :=
  (measurable_map2 hT j).comp (measurable_id.prodMk (P660.measurable_label2.comp ((hT.2.1.comp (hT.2.2.2.1 j)).prodMk measurable_const)))

theorem measurableSet_read (hT : IsDiskTree T) (η s : ℝ) : MeasurableSet {ω | Read T η s ω} := by
  have hp := hT.2.2.1
  have a1 (j : ℕ) : Measurable fun ω => (jumpEnumeration (T.path ω) j).isSome = true :=
    measurableSet_setOfPred.1 (hp (P908.measurableSet_some j))
  have a2 (j : ℕ) : Measurable fun ω => jumpSize (T.path ω) j := (P156.measurable_jumpSize j).comp hp
  have a3 (j : ℕ) : Measurable fun ω => ((P660.jumpAt (T.path ω) j).1 : ℝ) := ((P660.measurable_jumpAt j).comp hp).fst.coe_nnreal_real
  have a4 : Measurable fun ω => (T.path ω).1.toReal := hp.fst.ennreal_toReal
  have a5 (j p : ℕ) : Measurable fun ω => T.shut ω j (pt p) := hT.2.2.2.2.1 j _
  have le {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) : Measurable fun ω => f ω ≤ g ω :=
    measurableSet_setOfPred.1 (measurableSet_le hf hg)
  refine measurableSet_setOfPred.2 (.and ?_ (.and ?_ ?_))
  · exact .forall fun j => (a1 j).imp (((le (a2 j) measurable_const).or (le (a4.sub (a3 j)) measurable_const)).imp
      (.forall fun p => .forall fun q => le ((a5 j p).dist (a5 j q)) measurable_const))
  · exact .forall fun i => .forall fun j => (a1 i).imp ((a1 j).imp ((le (by simpa [Real.norm_eq_abs] using ((a3 i).sub (a3 j)).norm) measurable_const).imp
      (le ((measurable_spot hT i 0).dist (measurable_spot hT j 0)) measurable_const)))
  · exact .forall fun j => (a1 j).imp (.forall fun u => .forall fun v => (le ((a2 j).const_mul _) measurable_const).imp
      (le ((measurable_spot hT j u).dist (measurable_spot hT j v)) measurable_const))

/-- The first number of a sequence of events. -/
theorem measurable_first {X : Type*} [MeasurableSpace X] {p : X → ℕ → Prop} (hp : ∀ j, MeasurableSet {x | p x j}) :
    Measurable fun x => sInf {i | p x i} := by
  have : (fun x => sInf {i | p x i}) = fun x => (if h : ∃ j, p x j then some (Nat.find h) else none).getD 0 := by
    funext x
    by_cases h : ∃ j, p x j
    · rw [dite_eq_left h]; exact Nat.sInf_def h
    · have h0 : {i | p x i} = ∅ := eq_empty_iff_forall_notMem.2 fun i hi => h ⟨i, hi⟩
      rw [dite_eq_right h, h0]; exact Nat.sInf_empty
  rw [this]
  have h0 : @Measurable _ _ IGBlueprint.optionSigma _ fun o : Option ℕ => o.getD 0 := by
    let _ : MeasurableSpace (Option ℕ) := IGBlueprint.optionSigma
    exact measurable_of_countable _
  exact h0.comp (P564.firstNat_measurable p hp)

theorem aemeasurable_nodeS (hT : IsDiskTree T) (m : ℕ) : AEMeasurable (fun ω => nodeS T ω m) T.law := by
  refine ⟨fun ω => 1 / ((sInf {i : ℕ | Read T (rad m) (1 / ((i : ℝ) + 1)) ω} : ℕ) + 1), ?_, ?_⟩
  · have h1 : Measurable fun ω => ((sInf {i : ℕ | Read T (rad m) (1 / ((i : ℝ) + 1)) ω} : ℕ) : ℝ) :=
      (measurable_of_countable _).comp (measurable_first fun i => measurableSet_read hT _ _)
    exact measurable_const.div (h1.add_const 1)
  · filter_upwards [hT.2.2.2.2.2.2.2, clock_tree hT] with ω h1 h2
    unfold nodeS
    simp only [read_iff h1 h2 (rad_pos m).le]

theorem carry_iff (ω : Ω) (j m m' : ℕ) : Carry T ω j m m' ↔
    ∀ p q, dist (pt p) (pt q) < 1 / ((m' : ℝ) + 1) → dist (T.shut ω j (pt p)) (T.shut ω j (pt q)) ≤ 4 * rad m := by
  constructor
  · intro h p q hd
    have := h (pt p) (pt p).2 (pt q) (pt q).2 hd
    rwa [map_eq, map_eq] at this
  · intro h u hu v hv hd
    rw [show T.map ω j u = T.shut ω j ⟨u, hu⟩ from dite_eq_left hu, show T.map ω j v = T.shut ω j ⟨v, hv⟩ from dite_eq_left hv]
    by_contra hcon
    have ho : IsOpen {p : ClosedDisk × ClosedDisk | dist p.1 p.2 < 1 / ((m' : ℝ) + 1) ∧ 4 * rad m < dist (T.shut ω j p.1) (T.shut ω j p.2)} :=
      IsOpen.and (isOpen_lt (f := fun p : ClosedDisk × ClosedDisk => dist p.1 p.2) (by fun_prop) continuous_const)
        (isOpen_lt (g := fun p : ClosedDisk × ClosedDisk => dist (T.shut ω j p.1) (T.shut ω j p.2)) continuous_const (by fun_prop))
    obtain ⟨_, ⟨h1, h2⟩, p, rfl⟩ := pt_dense.inter_open_nonempty _ ho ⟨(⟨u, hu⟩, ⟨v, hv⟩), hd, not_le.1 hcon⟩
    exact absurd (h p.1 p.2 h1) (not_le.2 h2)

theorem measurable_carry (hT : IsDiskTree T) (j m : ℕ) : Measurable fun ω => carry T ω j m := by
  refine measurable_first fun m' => ?_
  simp only [carry_iff]
  have : {ω | ∀ p q, dist (pt p) (pt q) < 1 / ((m' : ℝ) + 1) → dist (T.shut ω j (pt p)) (T.shut ω j (pt q)) ≤ 4 * rad m} =
      ⋂ p, ⋂ q, ⋂ _ : dist (pt p) (pt q) < 1 / ((m' : ℝ) + 1), {ω | dist (T.shut ω j (pt p)) (T.shut ω j (pt q)) ≤ 4 * rad m} := by
    ext ω; simp
  rw [this]
  exact .iInter fun p => .iInter fun q => .iInter fun _ =>
    measurableSet_le ((hT.2.2.2.2.1 j _).dist (hT.2.2.2.2.1 j _)) measurable_const

/-- Composition with an index in a countable set. -/
theorem aemeasurable_pick {X : Type*} [MeasurableSpace X] {μ : Measure X} {K : X → ℕ} {f : ℕ → X → ℝ} (hK : AEMeasurable K μ)
    (hf : ∀ n, AEMeasurable (f n) μ) : AEMeasurable (fun x => f (K x) x) μ := by
  have hg : Measurable fun q : ℕ × X => (hf q.1).mk (f q.1) q.2 := measurable_from_prod_countable_right fun n => (hf n).measurable_mk
  refine ⟨fun x => (hf (hK.mk K x)).mk (f (hK.mk K x)) x, hg.comp (hK.measurable_mk.prodMk measurable_id), ?_⟩
  filter_upwards [hK.ae_eq_mk, ae_all_iff.2 fun n => (hf n).ae_eq_mk] with x h1 h2
  rw [← h1]; exact h2 _

theorem aemeasurable_mod {Φ : FanSpace T Z} (h : IsFan Φ) (b : List ℕ) : ∀ a m, AEMeasurable (fun z => mod Φ z a b m) Φ.law := by
  have hT := h.1
  induction b with
  | nil => exact fun a m => (aemeasurable_nodeS hT m).comp_quasiMeasurePreserving ⟨h.2.2.2.2.1 a, P660.node_law h a⟩
  | cons i b ih =>
    intro a m
    refine aemeasurable_pick (f := fun n z => mod Φ z (a ++ [i]) b n) (K := fun z => carry T (Φ.node z a) (bySize (Φ.path z a) i) m) ?_ (ih _)
    have hc : Measurable fun q : ℕ × Ω => carry T q.2 q.1 m := measurable_from_prod_countable_right fun j => measurable_carry hT j m
    have hn := h.2.2.2.2.1 a
    have hp : Measurable fun z => Φ.path z a := hT.2.2.1.comp hn
    have hr : Measurable fun z => P908.rankM (Φ.path z a) i := (P908.measurable_rankM i).comp hp
    have hg : Measurable fun z => carry T (Φ.node z a) (P908.rankM (Φ.path z a) i) m :=
      Measurable.comp (g := fun q : ℕ × Ω => carry T q.2 q.1 m) (f := fun z => (P908.rankM (Φ.path z a) i, Φ.node z a)) hc (hr.prodMk hn)
    refine ⟨_, hg, ?_⟩
    filter_upwards [P908.paths_ae h] with z hz
    rw [P908.bySize_eq (hz a).2]

/-- **The chosen moduli are measurable.** -/
theorem Gap1_of : CriticalFK.P1172.Gap1 := by
  intro Ω Z _ _ _ _ T Φ hΦ a n
  exact aemeasurable_mod hΦ a [] n

end CriticalFK.P1418
#print axioms CriticalFK.P1418.Gap1_of
