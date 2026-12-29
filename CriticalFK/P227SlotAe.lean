import CriticalFK.P227SlotEnds
import CriticalFK.P227Accum
import CriticalFK.P227Atlas

/-! P227: the facts of all present slots of the experiment, almost surely; the region and the crosscuts of a slot in a
planar window are the domain and the half-layer of the caller. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P227
open S11

theorem FreshFact.and {R S : CallerEndpoints → Fld dWin → Prop} (hR : FreshFact R) (hS : FreshFact S) : FreshFact fun e h => R e h ∧ S e h :=
  fun μ hμ hd => (hR μ hμ hd).and (hS μ hμ hd)

theorem fresh_all (h65 : S10.L6_5_crosscuts) (h65i : S10.L6_5_identification) (h65p : S10.L6_5_point) : FreshFact AllFan := fun μ hμ hd => by
  filter_upwards [fresh_fan h65 μ hμ hd, fresh_geometric h65 μ hμ hd, fresh_accum h65 h65i h65p μ hμ hd] with w a b c using ⟨a, b, c⟩

structure SlotAll (d : DepthReader) (w : ComparisonSample) (s n : ℕ) : Prop where
  ok : SlotOK ∅ d w s n
  region : ∀ V : Window, callerRegion w s n ∩ onSphere V = pt '' (points (slotCaller d w.1 s n).node.domain ∩ points V)
  lay : ∀ V : Window, (slotFan ∅ d w s n).lay ∩ onSphere V =
    pt '' ((hl (slotCaller d w.1 s n)).trace ∩ (points (slotCaller d w.1 s n).node.domain ∩ points V))

theorem slot_region_eq {d : DepthReader} {w : ComparisonSample} {s n : ℕ} (hv : ValidQuantumChart d w.1 s n) (V : Window) :
    callerRegion w s n ∩ onSphere V = pt '' (points (slotCaller d w.1 s n).node.domain ∩ points V) := by
  obtain ⟨⟨R, hR, hu⟩, -, -⟩ := hv
  have e : callerRegion w s n = R := P223.embed_image hu
  rw [e, ← hR, onSphere, image_preimage_inter]

theorem slot_lay_eq {d : DepthReader} {w : ComparisonSample} {s n : ℕ} (H : SlotOK ∅ d w s n) (hf : FanLayer (w.2 s n) (field0 d w.1 s n))
    (hc : (S10.halfLayer dWin (slotCaller d w.1 s n).node.mean (unitScalar d w.1 s n)).trace = (S10.halfLayer dWin 0 (field0 d w.1 s n)).trace)
    (hl' : LayerIn (w.1.quantum s n) (S10.halfLayer dWin (slotCaller d w.1 s n).node.mean (unitScalar d w.1 s n)) (hl (slotCaller d w.1 s n))) (V : Window) :
    (slotFan ∅ d w s n).lay ∩ onSphere V =
      pt '' ((hl (slotCaller d w.1 s n)).trace ∩ (points (slotCaller d w.1 s n).node.domain ∩ points V)) := by
  have hF := callerMap H.valid
  have hK := H.disc.all.fan.disk
  have e1 : (slotFan ∅ d w s n).lay = (w.1.quantum s n).sphereMap '' openFan (fan0 (w.2 s n) (field0 d w.1 s n)) := by
    have key : ∀ a ∈ S10.fanExcursions dWin (fan0 (w.2 s n) (field0 d w.1 s n)), (a.map (w.1.quantum s n).sphereMap).openTrace = (w.1.quantum s n).sphereMap '' a.openTrace := by
      rintro a ⟨j, s', t', h0, hst, h1, rfl, -⟩
      refine map_open hF ?_ (simple_part' (hK.facts.simple j) h0 hst h1)
      rw [N15_1.trace_part _ h0 hst.le h1]
      exact (image_mono (Icc_subset_Icc h0 h1)).trans (hK.inside j)
    ext z
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, hz⟩
      rw [key a ha] at hz
      obtain ⟨u, hu, rfl⟩ := hz
      exact ⟨u, ⟨a, ha, hu⟩, rfl⟩
    · rintro ⟨u, ⟨a, ha, hu⟩, rfl⟩
      exact ⟨_, ⟨a, ha, rfl⟩, by rw [key a ha]; exact ⟨u, hu, rfl⟩⟩
  have hr := slot_region_eq H.valid V
  rw [e1, show openFan _ = _ from hf, ← hc]
  ext z
  constructor
  · rintro ⟨⟨_, ⟨u, ⟨hu, huD⟩, rfl⟩, rfl⟩, hz⟩
    have huD' : u ∈ IGBlueprint.D := P223.mem_D.2 (P88.mem_disk.1 huD)
    have h1 : (w.1.quantum s n).embed u ∈ callerRegion w s n ∩ onSphere V := ⟨⟨u, huD', rfl⟩, hz⟩
    have h2 := h1
    rw [hr] at h2
    obtain ⟨v, hv, e⟩ := h2
    have hoff : u ∈ points (P223.offPole (w.1.quantum s n)) := by
      rw [P223.points_offPole, P223.poles_closed]
      exact ⟨huD', fun h => OnePoint.coe_ne_infty v (e.trans h)⟩
    have h3 := (hl' u hoff).1 hu
    have h4 := coord_val hoff
    refine ⟨v, ⟨?_, hv⟩, e⟩
    have : v = (w.1.quantum s n).coord u := OnePoint.coe_injective (e.trans h4.symm)
    rw [this]; exact h3
  · rintro ⟨v, ⟨hv, hvD⟩, rfl⟩
    have h1 : pt v ∈ callerRegion w s n ∩ onSphere V := hr.superset ⟨v, hvD, rfl⟩
    obtain ⟨u, hu, e⟩ := h1.1
    have hoff : u ∈ points (P223.offPole (w.1.quantum s n)) := by
      rw [P223.points_offPole, P223.poles_closed]
      exact ⟨hu, fun h => OnePoint.coe_ne_infty v (e.symm.trans h)⟩
    have h4 := coord_val hoff
    have : v = (w.1.quantum s n).coord u := OnePoint.coe_injective (e.symm.trans h4.symm)
    refine ⟨⟨pt u, ⟨u, ⟨(hl' u hoff).2 (this ▸ hv), P88.mem_disk.2 (P223.mem_D.1 hu)⟩, rfl⟩, e⟩, h1.2⟩

/-- **All present slots.** -/
theorem slots_ae (h44 : S04.L4_4_limit) (h65 : S10.L6_5_crosscuts) (h65i : S10.L6_5_identification) (h65p : S10.L6_5_point)
    (h1 : S10.U6_1a) (hb : S10.U6_1b) (hh : S10.U6_1h) (hf : S10.U6_1f_measurability) {d : DepthReader}
    {K : Set ℂ} {U : Window} {p q : Sph} {P : Measure ComparisonBase} (hP : ComparisonLaw d K U p q P)
    {Q : Measure ComparisonSample} (hQ : FreshEndpointCoupling P Q) :
    ∀ᵐ w ∂Q, ∀ s n, Present d w.1 s n → SlotAll d w s n := by
  have hbase : ∀ {R : ComparisonBase → Prop}, (∀ᵐ b ∂P, R b) → ∀ᵐ w ∂Q, R w.1 := fun hR => by
    rw [← hQ.1] at hR; exact ae_of_ae_map measurable_fst.aemeasurable hR
  refine ae_all_iff.2 fun s => ae_all_iff.2 fun n => ?_
  filter_upwards [hbase hP.2.2.2.1, sampled_dense h44 hP hQ s n, sampled h44 (fresh_all h65 h65i h65p) hP hQ s n, sampled h44 fresh_nearMiss hP hQ s n,
    sampled h44 (fresh_layer h65 h65i) hP hQ s n, sampled_extra h44 (fresh_all h65 h65i h65p) hP hQ s n, hbase (center_ae h1 hb hh hf hP),
    hbase (layers_ae h1 hb hh hf hP)] with w g1 g2 g3 g4 g5 g6 g7 g8 hp
  obtain ⟨c1, c2⟩ := g2 hp
  have h0 : ‖(w.2 s n).2 0‖ = 1 := (c2.1.2.2 0).1
  have H : SlotOK ∅ d w s n := ⟨g1.2.2 s n hp, ⟨g3 hp h0, c2, g4 hp h0⟩, c1, (g6 hp).mono fun y hy => ⟨Or.inr hy, notMem_empty _⟩, fun _ => notMem_empty _⟩
  exact ⟨H, slot_region_eq H.valid, slot_lay_eq H (g5 hp h0) (g7 s n hp) (g8 s n hp)⟩

/-- Finitely many points may be left out of the targets. -/
theorem SlotOK.avoid {d : DepthReader} {w : ComparisonSample} {s n : ℕ} (H : SlotOK ∅ d w s n) {M : Set Sph} (hM : M.Finite)
    (h : ∀ j, targetPoint w s n j ∉ M) : SlotOK M d w s n where
  valid := H.valid
  disc := H.disc
  rim := H.rim
  off := h
  most := by
    have h0 : ∀ᵐ y ∂P227.rim (w.1.quantum s n), ∀ m ∈ M, y ≠ (w.1.quantum s n).inverse m :=
      (ae_ball_iff hM.countable).2 fun m _ => measure_mono_null (fun y hy => by simpa using hy) (H.rim.2.1 _)
    filter_upwards [H.most, h0] with y h1 h2
    exact ⟨h1.1, fun hm => h2 _ hm (slot_back H y (good_ends H h1.1).2.1).symm⟩

end CriticalFK.P227
#print axioms CriticalFK.P227.slots_ae
