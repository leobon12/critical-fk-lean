import CriticalFK.P2072Disk
import CriticalFK.P1901

/-! P2072: what holds for almost every tour, for the nodes of all callers which a tour can visit. The half-layer of the disk is the half-layer of the node,
read in the chart (`halfs_ae`, the proof of `P1864.fulls_ae`), it is connected to the rim (`halfConn_ae`), and all layers which are drawn in a node lie in
its full layer (`inn_ae`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P2072
open S10 S11 P223 P227 P1864
open K13 P1832 P1853 P1901

variable {Λ : Measure Input} [IsProbabilityMeasure Λ] {q : Kernel Input Data}

/-- The half-layer of the disk of the caller n. -/
def diskHalf (r : Tour) (n : ℕ) : Layer := halfLayer dWin (caller r.2.1 n).node.mean (unitScalar K13.depth (baseOf r.2) 0 n)
/-- The half-layer of the node of the caller n. -/
def nodeHalf (r : Tour) (n : ℕ) : Layer := halfLayer (caller r.2.1 n).node.domain (caller r.2.1 n).node.mean (caller r.2.1 n).node.field

/-- **The half-layers of the callers, read in the charts.** -/
theorem halfs_ae (hC : S02.CLE4SphereLaw) (h6 : P6_1) (hΛ : OnSphere Λ) (hq : IsExploration q Λ) :
    ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n, Met r.2.1 n → LayerIn (quantum r.2.1 n) (diskHalf r n) (nodeHalf r n) := by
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
  let N : ComparisonBase → Layer := fun b => halfLayer (rd d L b i).node.domain (rd d L b i).node.mean
    (restrictField (rd d L b i).node.domain (Hf b))
  have mN : Measurable N := P214.meas_layer hs mD mm mH fun _ => le_top
  let A₀ : ℝ × Fld dWin → Layer := fun x => halfLayer dWin (x.1 / heightGap) x.2
  have mA : Measurable A₀ := by
    have := P214.meas_layer hs (Ω := ℝ × Fld dWin) (V := fun _ => dWin) (d := fun x => x.1 / heightGap) (h := fun x => x.2)
      measurable_const (measurable_fst.div_const _) measurable_snd (fun _ => le_rfl)
    simpa only [P214.restrictField_self'] using this
  let A : ℝ → Fld dWin → Set ComparisonBase := fun c k => {b | To (b.quantum 0 n) (A₀ (c, k)) (N b) ∧ From (b.quantum 0 n) (A₀ (c, k)) (N b)}
  have mq := P227.measurable_quantum 0 n
  have hA : MeasurableSet {p : (ℝ × Fld dWin) × ComparisonBase | p.2 ∈ A p.1.1 p.1.2} :=
    (meas_to (mq.comp measurable_snd) (mA.comp measurable_fst) (mN.comp measurable_snd)).inter
      (meas_from (mq.comp measurable_snd) (mA.comp measurable_fst) (mN.comp measurable_snd))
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
      have h3 := chart_layer h1 hD (c / heightGap)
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
      have hl : LayerIn (b.quantum 0 n) (A₀ (c, k)) (N b) := by
        have e3 : N b = halfLayer (slotCaller d b 0 n).node.domain (slotCaller d b 0 n).node.mean (slotCaller d b 0 n).node.field := by
          rw [e2, e1]
        rw [e3, hm]
        rw [hu, hq] at r3
        rw [hq]
        revert r3
        generalize (slotCaller d b 0 n).node.field = T
        revert T
        rw [hDD]
        exact fun T hT z hz => hk T hT z hz
      exact to_from hl
    · refine ae_of_all _ fun k b hRb hp hq hc hu => absurd ⟨(slotCaller d b 0 n).node.domain, ?_⟩ hx
      rw [← hq]; exact hRb.2.1
  filter_upwards [ae_of_ae_map mb.aemeasurable key, hG0, tame_met hC h6 hΛ hq] with r b1 b2 b3 hn
  have hp : Present d (f r) 0 n := hn.1
  obtain ⟨e1, e2⟩ := hfield (f r) b2 hp
  have h4 := b1 hp
  have h5 := layerIn_of (b3 n hn).fits h4.1 h4.2
  have hm : (callerMetadata d (f r) 0 n).2 / heightGap = (slotCaller d (f r) 0 n).node.mean := mul_div_cancel_right₀ _ hg.ne'
  have e3 : N (f r) = nodeHalf r n := by
    show _ = halfLayer (slotCaller d (f r) 0 n).node.domain (slotCaller d (f r) 0 n).node.mean (slotCaller d (f r) 0 n).node.field
    rw [e2, e1]
  have e4 : A₀ ((callerMetadata d (f r) 0 n).2, unitScalar d (f r) 0 n) = diskHalf r n := by
    show halfLayer dWin ((callerMetadata d (f r) 0 n).2 / heightGap) _ = _
    rw [hm]; rfl
  rw [e3, e4] at h5
  exact h5

/-- The half-layers of the disks are connected to the rim. -/
theorem halfConn_ae (hC : S02.CLE4SphereLaw) (h6 : P6_1) (hΛ : OnSphere Λ) (hq : IsExploration q Λ) :
    ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n, Met r.2.1 n → IsConnected ((diskHalf r n).trace ∪ (points dWin)ᶜ) := by
  have hg := heightGap_pos
  have hQ : P1862.OnFresh fun _ c h => IsConnected ((halfLayer dWin c h).trace ∪ (points dWin)ᶜ) := fun P hP c => by
    have := hP.1
    have hT : TwoValuedMap dWin (c * heightGap) heightGap heightGap (halfLayer dWin c) :=
      P201.U6_1a_new.1.1 dWin P212.dir_disk (c * heightGap) _ _ hg hg (by linarith)
    exact Measure.quasiMeasurePreserving_snd.ae ((P212.map_spec hT).1.mono fun T h => h.2.2.1)
  filter_upwards [P1862.transfer P158.l44 hQ Λ q inferInstance hΛ hq, mean_int_ae hC h6 hΛ hq] with r a b n hn
  obtain ⟨z, hz⟩ := b n hn
  exact a n hn z hz

/-- A tame domain belongs to the class of P223. -/
theorem nice_tame {x : QuantumChart} {D : Window} (h : Tame x D) : NiceW D := by
  refine ⟨tame_dirichlet h, fun c => ?_⟩
  rcases (tame_field h).1 with h | ⟨w, F, hF, h0, rfl⟩
  · exact inn_jordan P201.U6_1a_new h c
  · exact inn_image P201.U6_1a_new hF h0 c

theorem meas_goodW : MeasurableSet {y : Window × ℝ × PlaneField | GoodW y.1 (y.2.1 * heightGap) (restrictField y.1 y.2.2)} := by
  have mf : Measurable fun y : Window × ℝ × PlaneField => ((y.1, y.2.1 * heightGap, y.2.2) : Window × ℝ × PlaneField) :=
    measurable_fst.prodMk ((measurable_snd.fst.mul_const heightGap).prodMk measurable_snd.snd)
  have h := mf (measurable_good P201.U6_1a_new ⊤)
  have e : {y : Window × ℝ × PlaneField | GoodW y.1 (y.2.1 * heightGap) (restrictField y.1 y.2.2)} =
      (fun y : Window × ℝ × PlaneField => ((y.1, y.2.1 * heightGap, y.2.2) : Window × ℝ × PlaneField)) ⁻¹'
        {y : Window × ℝ × PlaneField | y.1 ≤ ⊤ ∧ GoodW y.1 y.2.1 (restrictField y.1 y.2.2)} :=
    Set.ext fun y => ⟨fun h => ⟨le_top, h⟩, fun h => h.2⟩
  rw [e]; exact h

theorem inn_node {D : Window} {m : ℝ} {T T' : Fld D} (h : GoodW D (m * heightGap) T') (e : T = T') (hm : ∃ z : ℤ, m = z) : Inn D m T := by
  obtain ⟨z, rfl⟩ := hm
  subst e
  exact (h z rfl).1

/-- The class of P223, for the restriction of a field of the plane. -/
def GoodP (D : Window) (m : ℝ) (g : PlaneField) : Prop := GoodW D (m * heightGap) (restrictField D g)

theorem meas_goodP : MeasurableSet {y : Window × ℝ × PlaneField | GoodP y.1 y.2.1 y.2.2} := meas_goodW

theorem goodP_tame (x : QuantumChart) (D : Window) (hD : Tame x D) (m : ℝ) :
    ∀ᵐ T ∂gffLaw D (fun _ => m * heightGap), ∀ g : PlaneField, restrictField D g = T → GoodP D m g :=
  (good_ae P201.U6_1a_new D (nice_tame hD) (m * heightGap)).mono fun T h g e => by
    subst e; exact h

theorem goodP_inn {D : Window} {m : ℝ} {T : Fld D} {g : PlaneField} (h : GoodP D m g) (e : T = restrictField D g) (hm : ∃ z : ℤ, m = z) :
    Inn D m T := inn_node h e hm

/-- The layers drawn in a node lie in its full layer. -/
def InnNode (N : HalfNode) : Prop := Inn N.domain N.mean N.field

theorem innNode_of {N : HalfNode} {g : PlaneField} (h : GoodP N.domain N.mean g) (e : N.field = restrictField N.domain g)
    (hm : ∃ z : ℤ, N.mean = z) : InnNode N := goodP_inn h e hm

/-- **The layers drawn in a node lie in its full layer.** -/
theorem inn_ae (hC : S02.CLE4SphereLaw) (h6 : P6_1) (hΛ : OnSphere Λ) (hq : IsExploration q Λ) :
    ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n, Met r.2.1 n → InnNode (caller r.2.1 n).node := by
  have hs := slots_ae (G := GoodP) meas_goodP goodP_tame hC h6 hΛ hq
  have hf := facts_ae hC h6 hΛ hq
  have hm := mean_int_ae hC h6 hΛ hq
  refine (hs.and (hf.and hm)).mono fun r h n hn => ?_
  obtain ⟨t, a', V, hV, -⟩ := h.2.1.own n hn
  exact innNode_of (h.1 n hn V hV.wall).1 (h.1 n hn V hV.wall).2 (h.2.2 n hn)

end CriticalFK.P2072
#print axioms CriticalFK.P2072.halfs_ae
#print axioms CriticalFK.P2072.halfConn_ae
#print axioms CriticalFK.P2072.inn_ae
