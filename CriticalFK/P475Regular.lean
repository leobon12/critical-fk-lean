import CriticalFK.P475Charts
import CriticalFK.P231Node
import CriticalFK.P231DiskTest
import CriticalFK.P88Cov
import CriticalFK.P110Mark
import CriticalFK.P149BoundaryLaw
import CriticalFK.P99Limit
import CriticalFK.P157Field
import CriticalFK.P291Inv

/-! P475, part 3: **regular rooted disks.** `OK d` is a condition on the field alone (for every chart), and on the root. It is carried by
every automorphism of the disk, it implies the regularity `P231.RootOK` of the finished comparison of two charts, and it holds almost surely
for the critical disk of any length. No hypotheses. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S04 P291
open P88 (moved act autM autI)
open MoT.Anc6 (ofStrip)
open S05 (unitField pulledDisk)

theorem limit_two : S04.L4_4_limit := P99.L4_4_limit_of P149.local_chaos P149.untilted_limit P149.vanishing_tilt

/-! ## The condition on the field -/

structure OKf (k : HField) : Prop where
  surf : Surf k
  len : ∃ s, 0 < s ∧ CircleLength (Bd k) s

theorem CircleLength.map {ν : Measure ℂ} {s : ℝ} (h : CircleLength ν s) (g : DiskAut) : CircleLength (ν.map (autMap g)) s := by
  have h1 := (P228.circleGood_of_length h).map_aut g
  refine ⟨h1.1, ?_, h1.2.1, h1.2.2⟩
  rw [Measure.map_apply (P88.measurable_autMap g) MeasurableSet.univ, preimage_univ]; exact h.2.1

theorem Bd_circle (k : HField) : Bd k S04.boundaryCircleᶜ = 0 := by
  unfold Bd
  rw [Measure.map_apply P88.measurable_circleMap P91.measurableSet_circle.compl]
  refine measure_mono_null (fun x hx => ?_) measure_empty
  exact hx (P91.cayley_mem x)

theorem Bd_moved {k : HField} (H : Surf k) (θ : DiskAut) : Bd (moved 2 θ k) = (Bd k).map (autMap (autI θ)) := by
  rw [H.bd θ, Measure.map_map (P88.measurable_autMap _) (P88.measurable_autMap θ)]
  symm
  refine (Measure.map_congr ?_).trans Measure.map_id
  have h2 : ∀ᵐ z ∂(Bd (moved 2 θ k)), z ∈ S04.boundaryCircle := by rw [ae_iff]; exact Bd_circle _
  exact h2.mono fun z hz => P88.autI_autMap θ (le_of_eq (show ‖z‖ = 1 from hz))

theorem OKf.moved {k : HField} (H : OKf k) (θ : DiskAut) : OKf (P88.moved 2 θ k) := by
  obtain ⟨s, hs, h⟩ := H.len
  exact ⟨H.surf.moved θ, s, hs, by rw [Bd_moved H.surf]; exact CircleLength.map h _⟩

theorem okf_moved {k : HField} {θ : DiskAut} : OKf (P88.moved 2 θ k) ↔ OKf k :=
  ⟨fun H => by have := H.moved (autI θ); rwa [P104.moved_one] at this, fun H => H.moved θ⟩

/-- The recorded boundary measure of a field which is read in the strip. -/
theorem state_bd {h : StripField} (H : OKf (ofStrip 2 h)) : ((diskState 2 h).2.2 : Measure ℂ) = Bd (ofStrip 2 h) := by
  obtain ⟨s, hs, hl⟩ := H.len
  have e : (halfLength 2 (ofStrip 2 h)).map P91.bd = Bd (ofStrip 2 h) := by
    refine Measure.map_congr ?_
    have h0 := half_atom H.surf.own.2 0
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx
    exact P91.bd_ne hx
  have hF : IsFiniteMeasure (Bd (ofStrip 2 h)) := ⟨by rw [hl.2.1]; exact ENNReal.ofReal_lt_top⟩
  rw [P91.lengthState_eq]
  show (finiteVersion ((halfLength 2 (ofStrip 2 h)).map P91.bd) : Measure ℂ) = _
  rw [e, P91.finiteVersion_coe]

/-! ## Rooted disks -/

structure OK (d : S05.D) : Prop where
  fld : OKf (ofStrip 2 d.1.1)
  form : d.1 = diskState 2 d.1.1
  root : ‖d.2‖ = 1

theorem intr_state {D : S04.DiskState} (H : OKf (ofStrip 2 D.1)) (h : D = diskState 2 D.1) : P231.Intr D := by
  obtain ⟨s, hs, hl⟩ := H.len
  have e1 : unitField 2 D = chg 2 dWin uncayley (ofStrip 2 D.1) := P100.unit_read 2 D
  have h1 := P88.good_of_ae (γ := 2) (h := unitField 2 D) (by
      rw [e1, P88.base_eq]; show Bd _ univ < ⊤; rw [hl.2.1]; exact ENNReal.ofReal_lt_top)
    (ae_of_all _ fun g => by rw [e1, P88.raw_eq, P88.base_eq]; exact H.surf.read g)
  refine ⟨h1.1, h1.2.trans ?_⟩
  rw [e1, P88.base_eq]
  conv_rhs => rw [h]
  exact (state_bd H).symm

theorem OK.bd {d : S05.D} (h : OK d) : (d.1.2.2 : Measure ℂ) = Bd (ofStrip 2 d.1.1) := by
  conv_lhs => rw [h.form]
  exact state_bd h.fld

theorem OK.len {d : S05.D} (h : OK d) : ∃ s, 0 < s ∧ CircleLength (d.1.2.2 : Measure ℂ) s := by rw [h.bd]; exact h.fld.len

theorem OK.rootOK {d : S05.D} (h : OK d) : P231.RootOK d := by
  obtain ⟨s, hs, hl⟩ := h.len
  exact ⟨intr_state h.fld h.form, h.root, by rw [hl.2.1]; exact ENNReal.ofReal_pos.2 hs, P228.circleGood_of_length hl⟩

/-- A disk in the read form whose field and root are those of a regular disk, moved. -/
theorem OK.move {d d' : S05.D} (h : OK d) (h' : d'.1 = diskState 2 d'.1.1) {θ : DiskAut}
    (e : unitField 2 d'.1 = chg 2 dWin (autMap θ) (unitField 2 d.1)) (hr : ‖d'.2‖ = 1) : OK d' :=
  ⟨by rw [P100.moved_unit 2 θ e]; exact h.fld.moved θ, h', hr⟩

theorem pulled_form (D : S04.DiskState) (f : ℂ → ℂ) : pulledDisk 2 D f = diskState 2 (pulledDisk 2 D f).1 := rfl

/-! ## Almost surely -/

theorem surf_half {s : ℝ} (hs : 0 < s) : ∀ᵐ k ∂diskHalfLaw 2 s, OKf k := by
  have hP := P88.half_prob (Or.inr rfl) s
  have hQ : IsProbabilityMeasure automorphismLaw := P88.haar_class.1
  have hg := P88.half_good (Or.inr rfl) hs ((limit_two s hs).2.1.mono fun d hd => hd.1)
  have hE := P88.moved_edge hs (P110.marking limit_two (Or.inr rfl) hs) hg {0}ᶜ
  have : IsProbabilityMeasure (P88.movedLaw 2 s) := P88.moved_prob
  have h1 : ∀ᵐ h ∂P88.movedLaw 2 s, CG (U := hWin) {0}ᶜ h ∧ ∀ x, cr h {x} = 0 := (nice_ae hE).mono fun h H => ⟨H.cg, H.atom⟩
  have h2 := ae_of_ae_map (P88.measurable_moved 2).aemeasurable h1
  have h3 : ∀ᵐ p ∂(diskHalfLaw 2 s).prod automorphismLaw, CG (U := hWin) {0}ᶜ (moved 2 p.2 p.1) ∧ ∀ x, cr (moved 2 p.2 p.1) {x} = 0 := by
    rw [← Measure.prod_swap] at h2
    exact ae_of_ae_map measurable_swap.aemeasurable h2
  have h4 : ∀ᵐ k ∂diskHalfLaw 2 s, Surf k := Measure.ae_ae_of_ae_prod h3
  have mk := P88.measurable_halfSample 2 s
  have h5 : ∀ᵐ d ∂diskLaw 2 s, CircleLength d.2.2 s := (limit_two s hs).2.1.mono fun d hd => hd.1
  have h6 := ae_of_ae_map (P88.measurable_state 2 s).aemeasurable h5
  have mC : MeasurableSet {k : HField | CircleLength (finiteVersion ((halfLength 2 k).map P91.bd) : Measure ℂ) s} :=
    (P91.measurableSet_circleLength s).preimage (P91.measurable_finiteVersion.comp ((Measure.measurable_map _ P91.measurable_bd).comp (P88.measurable_halfLength 2)))
  have h7 : ∀ᵐ k ∂diskHalfLaw 2 s, CircleLength (finiteVersion ((halfLength 2 k).map P91.bd) : Measure ℂ) s := by
    refine (ae_map_iff mk.aemeasurable mC).2 (h6.mono fun ω hω => ?_)
    rw [P91.lengthState_eq] at hω
    exact hω
  filter_upwards [h4, h7] with k a b
  refine ⟨a, s, hs, ?_⟩
  have e : (halfLength 2 k).map P91.bd = Bd k := by
    refine Measure.map_congr ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (half_atom a.own.2 0)] with x hx
    exact P91.bd_ne hx
  rw [(P110.version_coe (by rw [b.2.1]; exact (ENNReal.ofReal_pos.2 hs).ne')).1, e] at b
  exact b

/-- **A property of the half-plane field which holds almost surely, on a Borel set.** -/
theorem ae_K_field {s : ℝ} (hs : 0 < s) {p : HField → Prop} (h : ∀ᵐ k ∂diskHalfLaw 2 s, p k) :
    ∀ᵐ d ∂S05.K 2 s, p (ofStrip 2 d.1.1) ∧ d.1 = diskState 2 d.1.1 ∧ ‖d.2‖ = 1 := by
  obtain ⟨N, h1, mN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have mf : Measurable fun D : S04.DiskState => ofStrip 2 D.1 := (measurable_chg 2 S06P9.conf_log).comp measurable_fst
  have mB : MeasurableSet {D : S04.DiskState | ofStrip 2 D.1 ∉ N ∧ D = diskState 2 D.1} :=
    (mf mN.compl).inter (measurableSet_eq_fun measurable_id ((P101.measurable_diskState 2).comp measurable_fst))
  have mk := P88.measurable_halfSample 2 s
  have h2 : ∀ᵐ D ∂diskLaw 2 s, ofStrip 2 D.1 ∉ N ∧ D = diskState 2 D.1 := by
    refine (ae_map_iff (P88.measurable_state 2 s).aemeasurable mB).2 ?_
    have h3 : ∀ᵐ k ∂diskHalfLaw 2 s, k ∉ N := measure_eq_zero_iff_ae_notMem.1 h0
    exact (ae_of_ae_map mk.aemeasurable h3).mono fun ω hω => ⟨hω, rfl⟩
  have h4 : ∀ᵐ d ∂S05.K 2 s, ofStrip 2 d.1.1 ∉ N ∧ d.1 = diskState 2 d.1.1 := by
    show ∀ᵐ d ∂S04.sampledRootLaw 2 s, _
    rw [P91.sampled_eq]
    exact P91.ae_graph (P91.lenOf id measurable_id) (p := fun p : S05.D => ofStrip 2 p.1.1 ∉ N ∧ p.1 = diskState 2 p.1.1) (measurable_fst mB)
      (h2.mono fun d hd => ae_of_all _ fun _ => hd)
  have h5 := P91.sampled_good (γ := 2) hs ((limit_two s hs).2.1.mono fun d hd => hd.1)
  filter_upwards [h4, h5] with d a b
  exact ⟨by by_contra hn; exact a.1 (h1 hn), a.2, b.2⟩

/-- **The critical disk of any length is regular.** -/
theorem ae_OK {s : ℝ} (hs : 0 < s) : ∀ᵐ d ∂S05.K 2 s, OK d :=
  (ae_K_field hs (surf_half hs)).mono fun _ hd => ⟨hd.1, hd.2.1, hd.2.2⟩

end CriticalFK.P475
