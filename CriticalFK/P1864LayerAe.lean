import CriticalFK.P1864Layer
import CriticalFK.P227ChartLayerAe
import CriticalFK.P1853Seen
import CriticalFK.P1853Node
import CriticalFK.K13Borel
import CriticalFK.P1628

/-! P1864: **for every caller which a tour can visit the full layer of the disk is the full layer of its node, read in the chart, with labels**
(`fulls_ae`; `P227.layers_ae` for the explorations of K13). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P1864
open S10 S11 P223 P227

/-! ### A measurable form -/

/-- The labels agree at the rational points. -/
def LabIn (q : QuantumChart) (D : Window) (A B : Layer) : Prop :=
  ∀ i, rationalPoint i ∈ IGBlueprint.D → q.embed (rationalPoint i) ≠ pole →
    layerMean dWin A (rationalPoint i) = layerMean D B (q.coord (rationalPoint i))

theorem mem_offPole {q : QuantumChart} {z : ℂ} : z ∈ points (offPole q) ↔ z ∈ IGBlueprint.D ∧ q.embed z ≠ pole := by
  rw [points_offPole, poles_closed]; rfl

/-- The mean is locally constant off the trace. -/
theorem mean_local {V : Window} {A : Layer} {z : ℂ} (hz : z ∈ points V) (ht : z ∉ A.trace) :
    ∀ᶠ w in 𝓝 z, layerMean V A w = layerMean V A z := by
  obtain ⟨n, hn⟩ := P202.exists_cell (V := V) (A := A) ⟨hz, ht⟩
  filter_upwards [(cell V A n).isOpen.mem_nhds hn] with w hw
  rw [P202.layerMean_of_mem hn, P202.layerMean_of_mem hw]

theorem fullIn_of {q : QuantumChart} {D : Window} (h : Fits q D) {A B : Layer} (h1 : LayerIn q A B) (h2 : LabIn q D A B) : FullIn q D A B := by
  intro z hz
  refine ⟨h1 z hz, ?_⟩
  by_cases ht : z ∈ A.trace
  · rw [mean_zero ht, mean_zero ((h1 z hz).1 ht)]
  have hcD := (P231.coord_into h).maps hz
  have hcc : ContinuousAt q.coord z := ((P231.coord_into h).diff.differentiableAt ((offPole q).isOpen.mem_nhds hz)).continuousAt
  have e1 := mean_local (V := dWin) (A := A) (z := z) (by rw [P212.pD]; exact (mem_offPole.1 hz).1) ht
  have e2 := hcc.eventually (mean_local (V := D) (A := B) hcD fun h0 => ht ((h1 z hz).2 h0))
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 ((e1.and e2).and ((offPole q).isOpen.eventually_mem hz))
  obtain ⟨i, hi⟩ := P201.rat_dense (z := z) hε
  obtain ⟨⟨a1, a2⟩, a3⟩ := hb (y := rationalPoint i) hi
  have a4 := mem_offPole.1 a3
  rw [← a1, ← a2]; exact h2 i a4.1 a4.2

theorem meas_full (hs : P214.FamMeas) {Ω : Type} [MeasurableSpace Ω] {U : Window} {V : Ω → Window} {d : Ω → ℝ} {h : Ω → Fld U} (hV : Measurable V)
    (hd : Measurable d) (hh : Measurable h) (hle : ∀ ω, V ω ≤ U) : Measurable fun ω => fullLayer (V ω) (d ω) (restrictField (V ω) (h ω)) := by
  have hp : Measurable fun ω => (V ω, d ω * heightGap, 2 * heightGap, 2 * heightGap, h ω) :=
    hV.prodMk ((hd.mul_const heightGap).prodMk (measurable_const.prodMk (measurable_const.prodMk hh)))
  have hm := (hs U).comp hp
  have e : ((fun x : Window × ℝ × ℝ × ℝ × Fld U =>
      if x.1 ≤ U then twoValuedFamily x.1 x.2.1 x.2.2.1 x.2.2.2.1 (restrictField x.1 x.2.2.2.2)
      else emptyLayer) ∘ fun ω => (V ω, d ω * heightGap, 2 * heightGap, 2 * heightGap, h ω)) =
      fun ω => fullLayer (V ω) (d ω) (restrictField (V ω) (h ω)) := by
    funext ω
    exact ite_eq_left (hle ω)
  rwa [e] at hm

theorem meas_labIn {Ω : Type} [MeasurableSpace Ω] {q : Ω → QuantumChart} (hq : Measurable q) {D : Ω → Window} (hD : Measurable D) {A B : Ω → Layer}
    (hA : Measurable A) (hB : Measurable B) : MeasurableSet {ω | LabIn (q ω) (D ω) (A ω) (B ω)} := by
  simp only [LabIn, ofPred_forall]
  refine .iInter fun i => .iInter fun _ => ?_
  have me : Measurable fun ω => (q ω).embed (rationalPoint i) := measurable_embed'.comp (hq.prodMk measurable_const)
  have mc : Measurable fun ω => (q ω).coord (rationalPoint i) := IGBlueprint.Lib.N34_4.OfChordMeas.measurable_value.comp me
  have h1 : MeasurableSet {ω | (q ω).embed (rationalPoint i) ≠ pole} := (me (measurableSet_singleton pole)).compl
  exact P212.meas_imp h1 (measurableSet_eq_fun (P201.meas_lm measurable_const hA measurable_const) (P201.meas_lm hD hB mc))

/-! ### All callers -/

open K13 P1832 P1853

variable {Λ : Measure Input} [IsProbabilityMeasure Λ] {q : Kernel Input Data}

abbrev depth' : DepthReader := K13.depth

theorem met_kind {σ : Slice} {n : ℕ} (h : Met σ n) (b : ComparisonBase) : (slotCaller K13.depth b 0 n).kind ≠ 1 := fun e =>
  h.2 ((kind_const n _ b).trans e)

/-- **All callers which can be visited are tame.** -/
theorem tame_met (hC : S02.CLE4SphereLaw) (h6 : P6_1) (hΛ : OnSphere Λ) (hq : IsExploration q Λ) :
    ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n, Met r.2.1 n → Tame (quantum r.2.1 n) (caller r.2.1 n).node.domain := by
  have hb := h6.1
  have hh := h6.2.1
  have a1 := field_ae hC h6 (ae_goodJ P201.U6_1a_new hb hh) hΛ hq
  have a2 := field_ae hC h6 (callers_ae P201.U6_1a_new hb hh regNP_meas regNP_null) hΛ hq
  filter_upwards [a1, a2, hq.shown] with r a1 a2 a3 n hn
  have hv := a3.charts n hn
  have hf : Fits (quantum r.2.1 n) (caller r.2.1 n).node.domain := ⟨hv.1, hv.2.1⟩
  refine ⟨hf, fun z hz => rim_ne hf (a2 _ _ _ hn.1.1) hz, fun _ => ?_⟩
  obtain ⟨w, O, hO, hw, hd⟩ := caller_side a1 hn.1.1
  refine ⟨w, fun h => ?_⟩
  rw [← closure_image] at h
  obtain ⟨x, ⟨hx, hx0⟩, hx2⟩ := mem_closure_iff.1 h (O \ {pole}) (hO.sdiff isClosed_singleton)
    ⟨hw, fun h => OnePoint.coe_ne_infty w h⟩
  rcases embed_sub hf hx2 with h3 | h3
  · exact disjoint_left.1 hd hx h3
  · exact hx0 h3

/-- The full layer of the disk of the caller n. -/
def diskLayer (r : Tour) (n : ℕ) : Layer := fullLayer dWin (caller r.2.1 n).node.mean (unitScalar K13.depth (baseOf r.2) 0 n)
/-- The full layer of the node of the caller n. -/
def nodeLayer (r : Tour) (n : ℕ) : Layer := fullLayer (caller r.2.1 n).node.domain (caller r.2.1 n).node.mean (caller r.2.1 n).node.field

/-- **The full layers of the callers, read in the charts.** -/
theorem fulls_ae (hC : S02.CLE4SphereLaw) (h6 : P6_1) (hΛ : OnSphere Λ) (hq : IsExploration q Λ) :
    ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n, Met r.2.1 n → FullIn (quantum r.2.1 n) (caller r.2.1 n).node.domain (diskLayer r n) (nodeLayer r n) := by
  have h1 : U6_1a := P201.U6_1a_new
  have hb := h6.1
  have hh := h6.2.1
  have hf := P1628.U6_1f_measurability_of hb
  have hg := heightGap_pos
  have := hq.markov
  have := base_standard
  have hs := P214.famMeas_of h1
  obtain ⟨L, hL, hLg⟩ := exists_liftFamily hb hh hf
  refine ae_all_iff.2 fun n => ?_
  by_cases hk : ∀ b, (slotCaller K13.depth b 0 n).kind ≠ 1
  swap
  · push Not at hk
    obtain ⟨b, hb⟩ := hk
    exact ae_of_all _ fun r hn => absurd hb (met_kind hn b)
  let d : DepthReader := K13.depth
  let f : Input × Data → ComparisonBase := fun r => baseOf r.2
  have mb : Measurable f := alone_measurable.comp measurable_snd
  set P := (Λ ⊗ₘ q).map f with hPdef
  have hPp : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff mb.aemeasurable).2 inferInstance
  have hQ : CallerBirthMarginal d P 0 n := birth_of (birth_tour hq n) hk
  have hG0 : ∀ᵐ r ∂(Λ ⊗ₘ q), GoodB L (f r) :=
    (field_ae hC h6 ((ae_goodJ h1 hb hh).and hLg) hΛ hq).mono fun r hr => ⟨fun _ => hr.1, fun _ => hr.2⟩
  have hG : ∀ᵐ b ∂P, GoodB L b := P192.ae_map_push mb hG0
  have hT : ∀ᵐ b ∂P, Present d b 0 n → Tame (b.quantum 0 n) (slotCaller d b 0 n).node.domain :=
    P192.ae_map_push mb ((tame_met hC h6 hΛ hq).mono fun r hr hp => hr n ⟨hp, hk _⟩)
  have hpres : ∀ᵐ b ∂P.restrict {b | Present d b 0 n}, Present d b 0 n := by
    have hm := meas_prs (d := d) h1.1.2 hh hL (0, n)
    have e : {b | Present d b 0 n} =ᵐ[P] {b | Prs d L b (0, n)} := by
      filter_upwards [hG] with b hb
      exact propext (present_iff hb (0, n))
    exact ae_restrict_mem₀ (hm.nullMeasurableSet.congr e.symm)
  let i : ℕ × ℕ := (0, n)
  have mD : Measurable fun b => (rd d L b i).node.domain := meas_dom h1.1.2 hh hL i
  have mm : Measurable fun b => (rd d L b i).node.mean := meas_mean h1.1.2 hh hL i
  let Hf : ComparisonBase → PlaneField := fun b => L (callerIndex n).1 (b.scalar 0)
  have mH : Measurable Hf := (hL _).comp (measurable_scalar 0)
  let N : ComparisonBase → Layer := fun b => fullLayer (rd d L b i).node.domain (rd d L b i).node.mean
    (restrictField (rd d L b i).node.domain (Hf b))
  have mN : Measurable N := meas_full hs mD mm mH fun _ => le_top
  let A₀ : ℝ × Fld dWin → Layer := fun x => fullLayer dWin (x.1 / heightGap) x.2
  have mA : Measurable A₀ := by
    have := meas_full hs (Ω := ℝ × Fld dWin) (V := fun _ => dWin) (d := fun x => x.1 / heightGap) (h := fun x => x.2)
      measurable_const (measurable_fst.div_const _) measurable_snd (fun _ => le_rfl)
    simpa only [P214.restrictField_self'] using this
  let A : ℝ → Fld dWin → Set ComparisonBase := fun c k => {b | (To (b.quantum 0 n) (A₀ (c, k)) (N b) ∧ From (b.quantum 0 n) (A₀ (c, k)) (N b)) ∧
    LabIn (b.quantum 0 n) (rd d L b i).node.domain (A₀ (c, k)) (N b)}
  have mq := P227.measurable_quantum 0 n
  have hA : MeasurableSet {p : (ℝ × Fld dWin) × ComparisonBase | p.2 ∈ A p.1.1 p.1.2} :=
    ((meas_to (mq.comp measurable_snd) (mA.comp measurable_fst) (mN.comp measurable_snd)).inter
      (meas_from (mq.comp measurable_snd) (mA.comp measurable_fst) (mN.comp measurable_snd))).inter
      (meas_labIn (mq.comp measurable_snd) (mD.comp measurable_snd) (mA.comp measurable_fst) (mN.comp measurable_snd))
  let R : ComparisonBase → Prop := fun b => GoodB L b ∧ Tame (b.quantum 0 n) (slotCaller d b 0 n).node.domain ∧
    (b.quantum 0 n).Pulls 0 (slotCaller d b 0 n).node.field (unitScalar d b 0 n)
  have hR : ∀ᵐ b ∂P, Present d b 0 n → R b := by
    filter_upwards [hG, hT, ae_imp_of_ae_restrict (P231.ae_reading hQ)] with b b1 b2 b3 hp
    exact ⟨b1, b2 hp, (b3 hp).1⟩
  have hfield : ∀ b, GoodB L b → Present d b 0 n → slotCaller d b 0 n = rd d L b i ∧
      (slotCaller d b 0 n).node.field = restrictField (slotCaller d b 0 n).node.domain (Hf b) := fun b hg hp => by
    have e := slot_eq hg ((present_iff hg i).1 hp).1
    have e' : slotCaller d b 0 n = rd d L b i := e
    refine ⟨e', ?_⟩
    rw [e']
    exact (goodNode_model (d := d) h1.1.2 hh hL (b.roots 0) (callerIndex n).1 _ (callerIndex n).2.2).2.2.2.2 (b.scalar 0)
  have key := caller_ae hQ hpres hR hA fun c x => by
    by_cases hx : ∃ D, Tame x D
    · obtain ⟨D, hD⟩ := hx
      have h3 := chart_full h1 hD (c / heightGap)
      rw [div_mul_cancel₀ _ hg.ne'] at h3
      filter_upwards [h3] with k hk b hRb hp hq hc hu
      obtain ⟨r1, r2, r3⟩ := hRb
      obtain ⟨e1, e2⟩ := hfield b r1 hp
      have hDD : (slotCaller d b 0 n).node.domain = D := by
        refine TopologicalSpace.Opens.ext (Set.ext fun z => ?_)
        rw [hq] at r2
        exact (r2.fits.mem_iff (z := z)).symm.trans hD.fits.mem_iff
      have hm : (slotCaller d b 0 n).node.mean = c / heightGap := by
        rw [← hc]; exact (mul_div_cancel_right₀ _ hg.ne').symm
      have hl : FullIn (b.quantum 0 n) (slotCaller d b 0 n).node.domain (A₀ (c, k)) (N b) := by
        have e3 : N b = fullLayer (slotCaller d b 0 n).node.domain (slotCaller d b 0 n).node.mean (slotCaller d b 0 n).node.field := by
          rw [e2, e1]
        rw [e3, hm]
        rw [hu, hq] at r3
        rw [hq]
        revert r3
        generalize (slotCaller d b 0 n).node.field = T
        revert T
        rw [hDD]
        exact fun T hT z hz => hk T hT z hz
      refine ⟨to_from fun z hz => (hl z hz).1, fun j hj1 hj2 => ?_⟩
      rw [← e1]
      exact (hl _ (mem_offPole.2 ⟨hj1, hj2⟩)).2
    · refine ae_of_all _ fun k b hRb hp hq hc hu => absurd ⟨(slotCaller d b 0 n).node.domain, ?_⟩ hx
      rw [← hq]; exact hRb.2.1
  filter_upwards [ae_of_ae_map mb.aemeasurable key, hG0, tame_met hC h6 hΛ hq] with r b1 b2 b3 hn
  have hp : Present d (f r) 0 n := hn.1
  obtain ⟨e1, e2⟩ := hfield (f r) b2 hp
  have h4 := b1 hp
  have h5 := layerIn_of (b3 n hn).fits h4.1.1 h4.1.2
  have hm : (callerMetadata d (f r) 0 n).2 / heightGap = (slotCaller d (f r) 0 n).node.mean := mul_div_cancel_right₀ _ hg.ne'
  have e3 : N (f r) = nodeLayer r n := by
    show _ = fullLayer (slotCaller d (f r) 0 n).node.domain (slotCaller d (f r) 0 n).node.mean (slotCaller d (f r) 0 n).node.field
    rw [e2, e1]
  have e4 : A₀ ((callerMetadata d (f r) 0 n).2, unitScalar d (f r) 0 n) = diskLayer r n := by
    show fullLayer dWin ((callerMetadata d (f r) 0 n).2 / heightGap) _ = _
    rw [hm]; rfl
  have h6 := h4.2
  rw [e3, e4] at h5 h6
  rw [← e1] at h6
  exact fullIn_of (b3 n hn).fits h5 h6

end CriticalFK.P1864
