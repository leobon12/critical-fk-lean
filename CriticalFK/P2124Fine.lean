import CriticalFK.P2124Gap
import CriticalFK.P2124Law
import CriticalFK.P2123Good
import CriticalFK.P2123Near
import CriticalFK.P1665Kids
import CriticalFK.H22Borel

/-! P2124: what almost every sample shows of all large bridges of one caller, with a gap of order P. -/
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2124
open S03 S08 S48 I01 P656 P1153 P1879 P564
open P2123 (Far Fat heir node_far)
attribute [-instance] P165.instMeasurableSpaceOptionNat_criticalFK

/-- All bridges of size at least η are firm: a fresh disk is δ slots away from the old slots, the other disks keep a wide window, whose ends
are far from the label o. -/
def FirmAt {k : ℕ+} {M : ST1.Decorated k} (δ η : ℝ) (d : FanCaller M) (o : Option ℕ) (tr : List (PeelEvent M)) : Prop :=
  ∀ (n : ℕ) e, tr[n]? = some e → ∀ (s : F14.Side) (i : ℕ), e.step = .bridge s i → η ≤ i →
    (d.eligible.filter (· ∈ e.child.boundary) = [] → Slack δ d.eligible e s) ∧
    (d.eligible.filter (· ∈ e.child.boundary) ≠ [] → (∃ t, o = some t ∧ Far δ (heir d e.child) t) ∧ Fat δ (heir d e.child))

theorem FirmAt.mono {k : ℕ+} {M : ST1.Decorated k} {δ δ' η : ℝ} {d : FanCaller M} {o : Option ℕ} {tr : List (PeelEvent M)} (h : FirmAt δ η d o tr)
    (hd : δ' ≤ δ) : FirmAt δ' η d o tr := fun n e he s i hs hi => by
  obtain ⟨h1, h2⟩ := h n e he s i hs hi
  refine ⟨fun h => (h1 h).mono hd, fun h => ?_⟩
  obtain ⟨⟨t, h3, h4⟩, h5⟩ := h2 h
  exact ⟨⟨t, h3, h4.mono hd⟩, h5.mono hd⟩

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}

/-- The good samples for the caller a, the label k and bridges of size at least P/(N+1). -/
def Firm (p : PrimaryData Ω) (a : S12.Address) (k N : ℕ) (r j : ℕ) : Set (Ω × MosaicMarks) :=
  {z | ∀ d, mosaicCaller (p.finite j z.1) a = some d →
    FirmAt (|p.scale j| / ((r : ℝ) + 1)) (|p.scale j| / ((N : ℝ) + 1)) d (d.targetAt (p.finite j z.1).2.1 k) (mosaicTrace (p.finite j z.1) a)}

theorem firm_mono (a : S12.Address) (k N : ℕ) (r r' j : ℕ) (h : r ≤ r') : Firm p a k N r j ⊆ Firm p a k N r' j := fun _ hz d hd =>
  (hz d hd).mono (scale_le (abs_nonneg (p.scale j)) h)

theorem detached_bridge {x : PalmSample} {d : FanCaller (ST1.representative x.2.1.1.1)} {e : PeelEvent _} {s : F14.Side} {i : ℕ} (hs : e.step = .bridge s i) :
    detachedCaller x.2.1 d e = if d.eligible.filter (· ∈ e.child.boundary) = [] then freshCaller x.2.1 e.child false else heir d e.child := by
  unfold detachedCaller heir
  rw [hs]

/-- One primary caller. -/
theorem node_firm {ω : Ω} (H : Calm p ω) (hcl : ∀ A v, (p.limit ω).tree A = .inr v → Clean v) (A : S12.Address) (k N : ℕ) :
    ∃ r : ℕ, ∀ᶠ j in atTop, ∀ d, finiteCaller (p.finite j ω) A = some d →
      FirmAt (p.scale j / ((r : ℝ) + 1)) (p.scale j / ((N : ℝ) + 1)) d (d.targetAt (p.finite j ω).2.1 k) (callerTrace (p.finite j ω).2.1 d) := by
  have hη : 0 < 1 / ((N : ℝ) + 1) := by positivity
  obtain ⟨v, hv, -⟩ := P964.present H.typ.conv.good A
  obtain ⟨r₁, h1⟩ := node_slack H (hcl A) hη
  obtain ⟨B, h2⟩ := P1665.kids_bounded H.good hv hη
  obtain ⟨r₂, h3⟩ := common (ι := Fin (B + 1)) (Q := fun i n j => ∀ d, finiteCaller (p.finite j ω) (P873.child A i) = some d →
      (∃ t, d.targetAt (p.finite j ω).2.1 k = some t ∧ Far (p.scale j / ((n : ℝ) + 1)) d t) ∧ Fat (p.scale j / ((n : ℝ) + 1)) d)
    (fun i n n' j h0 h1 h2 d hd => by
      obtain ⟨⟨t, a1, a2⟩, a3⟩ := h2 d hd
      have := scale_le h0.le h1
      exact ⟨⟨t, a1, a2.mono this⟩, a3.mono this⟩) H.good.scale fun i => node_far H (P873.child A i) k
  refine ⟨max r₁ r₂, ?_⟩
  filter_upwards [h1, h2, h3, H.good.scale.eventually_gt_atTop 0] with j h1 h2 h3 hP d hd n e he s i hs hi
  have hi' : 1 / ((N : ℝ) + 1) * p.scale j ≤ i := by rw [one_div, inv_mul_eq_div]; exact hi
  have hD := detached_bridge (d := d) hs
  constructor
  · intro hf
    rw [ite_eq_left hf] at hD
    exact (h1 d hd n e he s i hs hi' (by rw [hD]; rfl)).mono (scale_le hP.le (le_max_left _ _))
  · intro hf
    rw [ite_eq_right hf] at hD
    have hmem : detachedCaller (p.finite j ω).2.1 d e ∈ callerChildren (p.finite j ω).2.1 d :=
      List.mem_mergeSort.2 (List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_getElem? he)))
    have hsize : (detachedCaller (p.finite j ω).2.1 d e).disk.filling.1 = i := by
      rw [P505.detachedCaller_disk]
      exact ((P1153.child_length (List.mem_of_getElem? he)).1 s i hs).symm
    obtain ⟨i', h4, h5⟩ := h2 d _ hd hmem (by rw [hsize]; exact hi')
    rw [hD] at h5
    obtain ⟨⟨t, a1, a2⟩, a3⟩ := h3 ⟨i', Nat.lt_succ_of_le h4⟩ _ h5
    have := scale_le hP.le (le_max_right r₁ r₂)
    exact ⟨⟨t, a1, a2.mono this⟩, a3.mono this⟩

theorem firm_ev {ω : Ω} (H : Calm p ω) (g : P1189.Tame p ω) (hcl : ∀ A v, (p.limit ω).tree A = .inr v → Clean v) (a : S12.Address) (k N : ℕ)
    (m : MosaicMarks) : ∃ r, ∀ᶠ j in atTop, (ω, m) ∈ Firm p a k N r j := by
  obtain ⟨S, hS⟩ := g.follow a
  obtain ⟨r, hr⟩ := common (ι := S) (Q := fun A n j => ∀ d, finiteCaller (p.finite j ω) A.1 = some d →
      FirmAt (p.scale j / ((n : ℝ) + 1)) (p.scale j / ((N : ℝ) + 1)) d (d.targetAt (p.finite j ω).2.1 k) (callerTrace (p.finite j ω).2.1 d))
    (fun A n n' j h0 h1 h2 d hd => (h2 d hd).mono (scale_le h0.le h1)) H.good.scale fun A => node_firm H hcl A.1 k N
  refine ⟨r, ?_⟩
  filter_upwards [hS, hr, H.good.scale.eventually_gt_atTop 0] with j h1 h2 h3 d hd
  obtain ⟨A, hA, h4⟩ := h1 d hd
  rw [abs_of_pos h3, show mosaicTrace (p.finite j ω) a = callerTrace (p.finite j ω).2.1 d by simp [mosaicTrace, hd]]
  exact h2 ⟨A, hA⟩ d h4

/-! ### Measurability -/

/-- A reader of the map, one caller, one of its labels and its trace is Borel. -/
theorem firm_reader (a : S12.Address) (k : ℕ)
    (g : (n : ℕ) → (M : ST1.F (ST4.size n)) → Option (FanCaller (ST1.representative M)) → Option ℕ → List (PeelEvent (ST1.representative M)) → Prop) :
    Measurable fun x : PalmSample => g x.1 x.2.1.1.1 (mosaicCaller x a) ((mosaicCaller x a).bind (·.targetAt x.2.1 k)) (mosaicTrace x a) := by
  apply P191.measurable_sigma_out
  intro n
  apply measurable_from_prod_countable_left
  intro t
  let tgt : ST1.F (ST4.size n) × Seeds → Option ℕ := fun q =>
    (mosaicCaller (tapeAt q.1 t (ST1.cornerMarks _, q.2)) a).bind (·.targetAt (k := n) (tapeAt q.1 t (ST1.cornerMarks _, q.2)).2.1 k)
  have ht : ∀ M, Measurable fun u : Seeds => tgt (M, u) := fun M =>
    measurable_varying (B := Option ℕ) (f := fun (u : Seeds) (o : Option (Cl (corner M))) => o.bind (·.targetAt (k := n) (corner M, u) k))
      (fun o => by
        cases o with
        | none => exact measurable_const
        | some d => exact targetAt_measurable (corner M) d k) (mosaicCaller_measurable (corner M) t a)
  have hf : Measurable fun q : ST1.F (ST4.size n) × Seeds =>
      g n q.1 (mosaicCaller (tapeAt q.1 t (ST1.cornerMarks _,q.2)) a) (tgt q) (mosaicTrace (tapeAt q.1 t (ST1.cornerMarks _,q.2)) a) :=
    measurable_from_prod_countable_right fun M =>
      (measurable_of_countable fun q : Option (Cl (corner M)) × Option ℕ × List (Ev (corner M)) => g n M q.1 q.2.1 q.2.2).comp
        ((mosaicCaller_measurable (corner M) t a).prodMk ((ht M).prodMk (H22.trace_tape (M := M) (t := t) a)))
  have hc : Measurable fun y : ST1.Sample (ST4.size n) => y.1 := P191.measurable_sigma_out _ fun _ => measurable_const
  convert hf.comp ((hc.comp measurable_fst).prodMk measurable_snd) using 1
  funext x
  have h := mosaicCaller_marks (M := x.1.1) (t := t) (x.1.2, x.2) (ST1.cornerMarks _, x.2) rfl a
  have h1 := congrArg (fun o : Option (FanCaller (ST1.representative x.1.1)) => o.bind (·.targetAt (k := n) x k)) h
  have h2 : mosaicTrace (tapeAt x.1.1 t (x.1.2,x.2)) a = mosaicTrace (tapeAt x.1.1 t (ST1.cornerMarks _,x.2)) a := by
    change ((mosaicCaller (tapeAt x.1.1 t (x.1.2,x.2)) a).map _).getD [] = ((mosaicCaller (tapeAt x.1.1 t (ST1.cornerMarks _,x.2)) a).map _).getD []
    rw [h]
    cases mosaicCaller (tapeAt x.1.1 t (ST1.cornerMarks _,x.2)) a with
    | none => rfl
    | some c => exact callerTrace_marks (x.1.2,x.2) (ST1.cornerMarks _,x.2) rfl c
  exact congr (congrArg₂ (g n x.1.1) h h1) h2

theorem firm_measurable (hp : ∀ j, Measurable (p.finite j)) (a : S12.Address) (k N r j : ℕ) : MeasurableSet (Firm p a k N r j) := by
  have m1 := firm_reader a k fun n M o t tr => ∀ d, o = some d → FirmAt (|p.scale j| / ((r : ℝ) + 1)) (|p.scale j| / ((N : ℝ) + 1)) d t tr
  have e : Firm p a k N r j = (fun z : Ω × MosaicMarks => p.finite j z.1) ⁻¹' {x | ∀ d, mosaicCaller x a = some d →
      FirmAt (|p.scale j| / ((r : ℝ) + 1)) (|p.scale j| / ((N : ℝ) + 1)) d ((mosaicCaller x a).bind (·.targetAt x.2.1 k)) (mosaicTrace x a)} := by
    ext z
    simp only [Firm, mem_ofPred_eq, mem_preimage]
    refine forall_congr' fun d => forall_congr' fun hd => ?_
    rw [hd]; rfl
  rw [e]
  exact ((hp j).comp measurable_fst) (measurableSet_setOfPred.2 m1)

/-- **Almost every sample of a chart is firm.** -/
theorem firm_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hp : IsMarkedPrimaryExtraction p) (c : FiniteChartCode) (bound : ℕ) :
    ∀ᵐ z ∂limitChartMeasure p c bound, ∀ a k N, ∃ r, ∀ᶠ j in atTop, z ∈ Firm p a k N r j := by
  have hcalm : ∀ᵐ ω ∂p.law, (((∀ s, Neat (lim p ω s)) ∧ P1291.Upright p ω) ∧ P1189.Tame p ω) ∧ ∀ A v, (p.limit ω).tree A = .inr v → Clean v :=
    (((neat_ae h1 h3 hp).and ((P1291.limit_nodes h1 h3 hp).mono fun _ h => h.1)).and (P1189.tame_ae hp)).and (clean_ae h1 h3 hp)
  have sM : SFinite mosaicMarkLaw := by
    have pS : IsProbabilityMeasure seedsLaw := P657.seeds_probability
    unfold mosaicMarkLaw; infer_instance
  filter_upwards [P1785.fine_ae h1 h3 hp c bound, ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae hcalm)] with z g ⟨⟨⟨hN, hU⟩, hT⟩, hC⟩ a k N
  exact firm_ev ⟨g.typ, hN, hU, g.good⟩ hT hC a k N z.2

end CriticalFK.P2124
