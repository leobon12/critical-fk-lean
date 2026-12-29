import CriticalFK.P227ExtraAe

/-! P227: P6.13 for two slots at one common local target. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P227
open S11

variable {d : DepthReader} {P : Measure ComparisonBase} {K : Set ℂ} {U : Window} {p q : Sph}

theorem meas_slot (s n : ℕ) : Measurable fun w : ComparisonSample => w.2 s n :=
  (measurable_pi_iff.1 (measurable_pi_iff.1 measurable_snd s)) n

theorem inf_points {A A' O : Window} : A ⊓ O = A' ⊓ O ↔ points A ∩ points O = points A' ∩ points O :=
  ⟨fun h => congrArg (fun W : Window => points W) h, fun h => TopologicalSpace.Opens.ext h⟩

theorem dom_iff {C C' D D' : UnroutedCaller} (h : C = D) (h' : C' = D') (O : Window) :
    D.node.domain ⊓ O = D'.node.domain ⊓ O ↔ points C.node.domain ∩ points O = points C'.node.domain ∩ points O := by
  subst h; subst h'; exact inf_points

theorem slot_rd {L : P223.LiftFamily} {b : ComparisonBase} (hb : P223.GoodB L b) (i : ℕ × ℕ) (h : P223.Prs d L b i) :
    slotCaller d b i.1 i.2 = P223.rd d L b i := P223.slot_eq hb h.1

theorem prs_dom {L : P223.LiftFamily} {b : ComparisonBase} (hb : P223.GoodB L b) (s n s' n' : ℕ) (O : Window) :
    (P223.Prs d L b (s, n) ∧ P223.Prs d L b (s', n') ∧ (P223.rd d L b (s, n)).node.domain ⊓ O = (P223.rd d L b (s', n')).node.domain ⊓ O) ↔
      Present d b s n ∧ Present d b s' n' ∧ SameDom d b s n s' n' O := by
  have e1 : Present d b s n ↔ P223.Prs d L b (s, n) := P223.present_iff hb (s, n)
  have e2 : Present d b s' n' ↔ P223.Prs d L b (s', n') := P223.present_iff hb (s', n')
  refine Iff.trans (and_congr_right fun h1 => and_congr_right fun h2 => ?_) (and_congr e1.symm (and_congr e2.symm Iff.rfl))
  have c1 : slotCaller d b s n = P223.rd d L b (s, n) := by have h := slot_rd hb (s, n) h1; exact h
  have c2 : slotCaller d b s' n' = P223.rd d L b (s', n') := by have h := slot_rd hb (s', n') h2; exact h
  exact dom_iff c1 c2 O

theorem extra_ae (I : Inp) (hP : ComparisonLaw d K U p q P) {Q : Measure ComparisonSample} [IsProbabilityMeasure Q] (hQ : FreshEndpointCoupling P Q)
    (hall : ∀ᵐ w ∂Q, ∀ s n, Present d w.1 s n → SlotAll d w s n) (s n s' n' : ℕ) {O : Window} (hO : O ≤ U) :
    ∀ᵐ w ∂Q, Present d w.1 s n → Present d w.1 s' n' → SameDom d w.1 s n s' n' O → ∀ᵐ y ∂rim (w.1.quantum s n), (w.1.quantum s n).embed y ∈ onSphere O →
      SameInside O (slotData d s n (w.1, (w.2 s n).1, y)) (slotData d s' n' (w.1, (w.2 s' n').1, (w.1.quantum s' n').inverse ((w.1.quantum s n).embed y)))
        (unitScalar d w.1 s n) (unitScalar d w.1 s' n') →
      PMatch O (slotData d s n (w.1, (w.2 s n).1, y)) (slotData d s' n' (w.1, (w.2 s' n').1, (w.1.quantum s' n').inverse ((w.1.quantum s n).embed y)))
        (unitScalar d w.1 s n) (unitScalar d w.1 s' n') := by
  have := hP.1
  obtain ⟨L, hL, hLg⟩ := P223.exists_liftFamily I.b I.h I.f
  have hq := measurable_quantum s n
  have hq' := measurable_quantum s' n'
  let κ : Kernel ComparisonSample ℂ := seedK.comap (fun w => w.1.quantum s n) (hq.comp measurable_fst)
  have hsrc : ∀ s n, Measurable fun z : ComparisonSample × ℂ => (z.1.2 s n).1 := fun s n =>
    ((meas_slot s n).comp measurable_fst).fst
  have hemb : Measurable fun z : ComparisonSample × ℂ => (z.1.1.quantum s n).embed z.2 :=
    P223.measurable_embed'.comp ((hq.comp measurable_fst.fst).prodMk measurable_snd)
  let φ : ComparisonSample × ℂ → ComparisonBase × (ℂ × ℂ) := fun z => (z.1.1, (z.1.2 s n).1, z.2)
  let φ' : ComparisonSample × ℂ → ComparisonBase × (ℂ × ℂ) := fun z => (z.1.1, (z.1.2 s' n').1, P223.inv' (z.1.1.quantum s' n', (z.1.1.quantum s n).embed z.2))
  have hφ : Measurable φ := measurable_fst.fst.prodMk ((hsrc s n).prodMk measurable_snd)
  have hφ' : Measurable φ' := measurable_fst.fst.prodMk ((hsrc s' n').prodMk (P223.measurable_inv'.comp ((hq'.comp measurable_fst.fst).prodMk hemb)))
  let B : Set ComparisonBase := {b | P223.Prs d L b (s, n) ∧ P223.Prs d L b (s', n') ∧
    (P223.rd d L b (s, n)).node.domain ⊓ O = (P223.rd d L b (s', n')).node.domain ⊓ O}
  have hB : MeasurableSet B := (P223.meas_prs I.a.1.2 I.h hL (s, n)).inter ((P223.meas_prs I.a.1.2 I.h hL (s', n')).inter
    (P223.meas_cut (P223.meas_dom I.a.1.2 I.h hL (s, n)) (P223.meas_dom I.a.1.2 I.h hL (s', n')) O))
  let E : Set (ComparisonSample × ℂ) := {z | z.1.1 ∈ B ∧ (z.1.1.quantum s n).embed z.2 ∈ onSphere O}
  have hE : MeasurableSet E := (measurable_fst.fst hB).inter (hemb (P223.open_on O).measurableSet)
  have hbB : ∀ᵐ w ∂Q, w.1 ∈ B ↔ Present d w.1 s n ∧ Present d w.1 s' n' ∧ SameDom d w.1 s n s' n' O := by
    refine ae_base hQ (p := fun b => b ∈ B ↔ Present d b s n ∧ Present d b s' n' ∧ SameDom d b s n s' n' O) ?_
    filter_upwards [ae_baseOK' I hP hLg] with b hb
    exact prs_dom hb.gb s n s' n' O
  have hlen := ae_base hQ (lens_ae I hP)
  have hfst : Measure.QuasiMeasurePreserving Prod.fst (Q ⊗ₘ κ) Q := ⟨measurable_fst, by rw [← Measure.fst, Measure.fst_compProd]⟩
  have up : ∀ {R : ComparisonSample × ℂ → Prop}, MeasurableSet {z | R z} → (∀ᵐ w ∂Q, w.1 ∈ B → ∀ᵐ y ∂rim (w.1.quantum s n), (w.1.quantum s n).embed y ∈ onSphere O → R (w, y)) →
      ∀ᵐ z ∂Q ⊗ₘ κ, z ∈ E → R z := fun {R} hR h => by
    have hm : MeasurableSet {z | z ∈ E → R z} := by
      have : {z | z ∈ E → R z} = Eᶜ ∪ {z | R z} := by ext z; simp [imp_iff_not_or]
      rw [this]; exact hE.compl.union hR
    refine Measure.ae_compProd_of_ae_ae hm ?_
    filter_upwards [h, hbB, hall, hlen] with w h1 h2 h3 h4
    by_cases hw : w.1 ∈ B
    · have hp := h2.1 hw
      have H := (h3 s n hp.1).ok
      refine rim_seed ?_ ((h1 hw).mono fun y hy hz => hy hz.2)
      intro h0
      have := H.rim.2.2 univ isOpen_univ ⟨1, trivial, by simp [S04.boundaryCircle]⟩
      rw [h0] at this; exact lt_irrefl _ this
    · exact ae_of_all _ fun y hz => absurd hz.1 hw
  have ends_meas : ∀ {φ : ComparisonSample × ℂ → ComparisonBase × (ℂ × ℂ)}, Measurable φ → MeasurableSet {z | Ends (φ z).2} := fun hφ =>
    hφ.snd measurableSet_ends
  have key := pair_ae (hP.2.2.2.2 s n) (hP.2.2.2.2 s' n') (R := Q ⊗ₘ κ) hE.nullMeasurableSet hφ.aemeasurable hφ'.aemeasurable
    (fun N hN h0 => up (R := fun z => φ z ∉ N) (hφ hN).compl (by
      filter_upwards [extra_null hQ hN h0, hbB] with w h1 h2 hw
      exact (seed_rim (h1 (h2.1 hw).1)).mono fun y hy _ => hy))
    (fun N hN h0 => up (R := fun z => φ' z ∉ N) (hφ' hN).compl (by
      filter_upwards [extra_null hQ hN h0, hbB, hall, hlen] with w h1 h2 h3 h4 hw
      obtain ⟨a1, a2, a3⟩ := h2.1 hw
      have H' := (h3 s' n' a2).ok
      refine len_transfer (R := fun z => (w.1, (w.2 s' n').1, P223.inv' (w.1.quantum s' n', z)) ∉ N) H'.valid.2.1 H'.rim (h4 s n s' n' a1 a2 O hO a3) ?_
      filter_upwards [seed_rim (h1 a2), H'.most] with y hy hg
      rw [P223.inv'_embed H'.valid.2.1 (by rw [show closure IGBlueprint.D = Metric.closedBall 0 1 from P223.cB_eq, mem_closedBall_zero_iff]; exact (good_ends H' hg.1).2.1.le)]
      exact hy))
    ((hfst.ae ((ae_base hQ hP.2.2.2.1).and hbB)).and (up (ends_meas hφ) (by
      filter_upwards [hbB, hall] with w h2 h3 hw
      have H := (h3 s n (h2.1 hw).1).ok
      exact H.most.mono fun y hy _ => good_ends H hy.1)) |>.mono fun z hz hzE => ⟨hz.1.1.2.2 s n (hz.1.2.1 hzE.1).1, hz.2 hzE⟩)
    ((hfst.ae ((ae_base hQ hP.2.2.2.1).and hbB)).and (up (ends_meas hφ') (by
      filter_upwards [hbB, hall, hlen] with w h2 h3 h4 hw
      obtain ⟨a1, a2, a3⟩ := h2.1 hw
      have H' := (h3 s' n' a2).ok
      refine len_transfer (R := fun z => Ends ((w.2 s' n').1, P223.inv' (w.1.quantum s' n', z))) H'.valid.2.1 H'.rim (h4 s n s' n' a1 a2 O hO a3) ?_
      filter_upwards [H'.most] with y hg
      rw [P223.inv'_embed H'.valid.2.1 (by rw [show closure IGBlueprint.D = Metric.closedBall 0 1 from P223.cB_eq, mem_closedBall_zero_iff]; exact (good_ends H' hg.1).2.1.le)]
      exact good_ends H' hg.1)) |>.mono fun z hz hzE => ⟨hz.1.1.2.2 s' n' (hz.1.2.1 hzE.1).2.1, hz.2 hzE⟩) O
  have key' := Measure.ae_ae_of_ae_compProd key
  filter_upwards [key', hbB, hall, hlen] with w h1 h2 h3 h4 a1 a2 a3
  have hw := h2.2 ⟨a1, a2, a3⟩
  have H' := (h3 s' n' a2).ok
  have h5 : ∀ᵐ y ∂rim (w.1.quantum s n), (w.1.quantum s n).embed y ∈ onSphere O →
      P223.inv' (w.1.quantum s' n', (w.1.quantum s n).embed y) = (w.1.quantum s' n').inverse ((w.1.quantum s n).embed y) := by
    refine len_transfer (R := fun z => P223.inv' (w.1.quantum s' n', z) = (w.1.quantum s' n').inverse z) H'.valid.2.1 H'.rim (h4 s n s' n' a1 a2 O hO a3) ?_
    filter_upwards [H'.most] with y hg
    have hc : y ∈ closure IGBlueprint.D := by rw [show closure IGBlueprint.D = Metric.closedBall 0 1 from P223.cB_eq, mem_closedBall_zero_iff]; exact (good_ends H' hg.1).2.1.le
    rw [P223.inv'_embed H'.valid.2.1 hc, QuantumChart.inverse_embed _ H'.valid.2.1 hc]
  filter_upwards [seed_rim h1, h5] with y hy e hyO hS
  rw [← e hyO] at hS ⊢
  exact hy ⟨hw, hyO⟩ hS

/-- All pairs of tests. -/
theorem tests_ae (I : Inp) (hP : ComparisonLaw d K U p q P) {Q : Measure ComparisonSample} [IsProbabilityMeasure Q] (hQ : FreshEndpointCoupling P Q)
    (hall : ∀ᵐ w ∂Q, ∀ s n, Present d w.1 s n → SlotAll d w s n) (s n s' n' j j' : ℕ) (O : Window) :
    ∀ᵐ w ∂Q, Present d w.1 s n → Present d w.1 s' n' →
      SameInside O (slotData d s n (w.1, (w.2 s n).1, (w.2 s n).2 j)) (slotData d s' n' (w.1, (w.2 s' n').1, (w.2 s' n').2 j')) (unitScalar d w.1 s n) (unitScalar d w.1 s' n') →
      PMatch O (slotData d s n (w.1, (w.2 s n).1, (w.2 s n).2 j)) (slotData d s' n' (w.1, (w.2 s' n').1, (w.2 s' n').2 j')) (unitScalar d w.1 s n) (unitScalar d w.1 s' n') := by
  have := hP.1
  have hm : ∀ s n j, Measurable fun w : ComparisonSample => (w.1, (w.2 s n).1, (w.2 s n).2 j) := fun s n j => by
    have h1 := meas_slot s n
    exact measurable_fst.prodMk (h1.fst.prodMk ((measurable_pi_apply j).comp h1.snd))
  have hE : NullMeasurableSet {w : ComparisonSample | Present d w.1 s n ∧ Present d w.1 s' n'} Q := by
    have h1 := (present_null I.a I.b I.h I.f hP s n).inter (present_null I.a I.b I.h I.f hP s' n')
    exact h1.preimage ⟨measurable_fst, by rw [hQ.1]⟩
  have hv := ae_base hQ hP.2.2.2.1
  have hE' : ∀ s n j, ∀ᵐ w ∂Q, Present d w.1 s n → ValidQuantumChart d w.1 s n ∧ Ends ((w.2 s n).1, (w.2 s n).2 j) := fun s n j => by
    filter_upwards [hall] with w h hp
    exact ⟨(h s n hp).ok.valid, (h s n hp).ok.disc.dense.1.ends j⟩
  filter_upwards [pair_ae (hP.2.2.2.2 s n) (hP.2.2.2.2 s' n') hE (hm s n j).aemeasurable (hm s' n' j').aemeasurable
    (fun N hN h0 => (test_null hQ j hN h0).mono fun w hw hh => hw hh.1) (fun N hN h0 => (test_null hQ j' hN h0).mono fun w hw hh => hw hh.2)
    ((hE' s n j).mono fun w hw hh => hw hh.1) ((hE' s' n' j').mono fun w hw hh => hw hh.2) O] with w hw h1 h2
  exact hw ⟨h1, h2⟩

end CriticalFK.P227
#print axioms CriticalFK.P227.extra_ae
#print axioms CriticalFK.P227.tests_ae
