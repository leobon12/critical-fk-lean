import CriticalFK.P227World
import CriticalFK.P227Pole
import CriticalFK.P226Fixed

/-! P227: two copies of one internal caller have the same sampled paths and the same readings. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P227
open S11

/-- Two copies of one caller which is inside U. -/
structure Twin (d : DepthReader) (w : ComparisonSample) (U : Window) (s n s' n' : ℕ) : Prop where
  l : Slot d w s n
  r : Slot d w s' n'
  int : InternalCaller (slotCaller d w.1 s n) (points U)
  same : SameCaller (slotCaller d w.1 s n) (slotCaller d w.1 s' n')
  field : P231.SameField (slotCaller d w.1 s n) (slotCaller d w.1 s' n')
  src : sourcePoint w s n = sourcePoint w s' n'
  tgt : ∀ k, targetPoint w s n k = targetPoint w s' n' k

variable {d : DepthReader} {w : ComparisonSample} {U : Window} {s n s' n' : ℕ}

theorem Twin.dom (H : Twin d w U s n s' n') : (slotCaller d w.1 s n).node.domain = (slotCaller d w.1 s' n').node.domain := H.same.1

theorem Twin.sm (H : Twin d w U s n s' n') : Sm d w U s n s' n' := by
  have hD : points (slotCaller d w.1 s n).node.domain ∩ points U = points (slotCaller d w.1 s' n').node.domain ∩ points U := by rw [H.dom]
  refine same_inside (G := (slotCaller d w.1 s n).node.domain ⊓ U) (valid_fits H.l.all.ok.valid) (valid_fits H.r.all.ok.valid) hD H.l.pull H.r.pull rfl ?_
  obtain ⟨h, h', e1, e2, e3⟩ := H.field
  have g1 : (slotCaller d w.1 s n).node.domain ⊓ U ≤ (slotCaller d w.1 s n).node.domain := inf_le_left
  have g2 : (slotCaller d w.1 s n).node.domain ⊓ U ≤ (slotCaller d w.1 s' n').node.domain := H.dom ▸ inf_le_left
  show restrictField _ _ = shift _ (((slotCaller d w.1 s n).node.mean - (slotCaller d w.1 s' n').node.mean) * S10.heightGap)
  rw [H.same.2.1, sub_self, zero_mul, e1, e2, MoT.S03S2.rest_rest g1 le_top, MoT.S03S2.rest_rest g2 le_top, ← MoT.S03S2.rest_rest g1 le_top h,
    ← MoT.S03S2.rest_rest g1 le_top h', e3]
  ext φ; rw [Lib.N21_2.shift_apply_window]; simp

theorem closure_off_pole (H : SlotAll d w s n) {z : ℂ} (hz : pt z ∈ closure (callerRegion w s n)) : z ∈ closure (points (slotCaller d w.1 s n).node.domain) := by
  have ho : IsOpenMap (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe.isOpenMap
  obtain ⟨R, hR, hu⟩ := H.ok.valid.1
  have e : callerRegion w s n = R := P223.embed_image hu
  rw [← hR, ← e, ← ho.preimage_closure_eq_closure_preimage OnePoint.continuous_coe]
  exact hz

theorem path_room (H : SlotAll d w s n) (hi : InternalCaller (slotCaller d w.1 s n) (points U)) {y : Sph} (hy : y ∈ (slotFan ∅ d w s n).Y)
    (hp : pole ∉ ((slotFan ∅ d w s n).P y).trace) : ((slotFan ∅ d w s n).P y).trace ⊆ onSphere U := by
  intro z hz
  have hc : z ∈ closure (callerRegion w s n) := by
    have := (slot_ok H.ok).inside y hy z hz
    rw [slot_region] at this
    exact this.elim (fun h => subset_closure h) fun h => frontier_subset_closure h
  induction z using OnePoint.rec with
  | infty => exact absurd hz hp
  | coe v => exact ⟨v, hi (closure_off_pole H hc), rfl⟩

/-- **The paths of two copies agree.** -/
theorem Twin.path (H : Twin d w U s n s' n') {y : Sph} (hm : Mt d w U s n s' n' y y) (hy : y ∈ (slotFan ∅ d w s n).Y) (hy' : y ∈ (slotFan ∅ d w s' n').Y)
    (hp : pole ∉ ((slotFan ∅ d w s n).P y).trace) (hp' : pole ∉ ((slotFan ∅ d w s' n').P y).trace) : fanPortion d w s n y = fanPortion d w s' n' y := by
  have H1 := H.l.all.ok
  have H2 := H.r.all.ok
  have r1 := path_room H.l.all H.int hy hp
  have hi' : InternalCaller (slotCaller d w.1 s' n') (points U) := by
    show closure (points _) ⊆ _
    rw [← H.dom]; exact H.int
  have r2 := path_room H.r.all hi' hy' hp'
  have e1 := slot_path H1 hy
  have e2 := slot_path H2 hy'
  have hs : (fanPortion d w s n y).start = (fanPortion d w s' n' y).start := by
    rw [← e1, ← e2, (slot_ok H1).start y hy, (slot_ok H2).start y hy']; exact H.src
  have hf : (fanPortion d w s n y).finish = (fanPortion d w s' n' y).finish := by
    rw [← e1, ← e2, (slot_ok H1).finish y hy, (slot_ok H2).finish y hy']
  have h := hm 0 1 0 1 ⟨le_rfl, one_pos, le_rfl, le_rfl, one_pos, le_rfl, ?_, ?_, Or.inr ⟨rfl, rfl, hs⟩, Or.inr ⟨rfl, rfl, hf⟩, Or.inl ⟨rfl, rfl⟩⟩
  · rwa [N1_1.part_zero_one, N1_1.part_zero_one] at h
  · rw [N1_1.part_zero_one, ← e1]; exact ⟨r1, isCompact_Icc.image (P222.continuous_run _)⟩
  · rw [N1_1.part_zero_one, ← e2]; exact ⟨r2, isCompact_Icc.image (P222.continuous_run _)⟩

theorem Twin.tests (H : Twin d w U s n s' n') (hs : Sampled d w U) (hm : ∀ s n, Present d w.1 s n → ∀ k, pole ∉ ((slotFan ∅ d w s n).P (targetPoint w s n k)).trace)
    (k : ℕ) : fanPortion d w s n (targetPoint w s n k) = fanPortion d w s' n' (targetPoint w s' n' k) := by
  rw [← H.tgt k]
  have h := hs.tst s n s' n' k k H.l.pres H.r.pres H.sm
  rw [← H.tgt k] at h
  refine H.path h (slot_test H.l.all.ok k) (H.tgt k ▸ slot_test H.r.all.ok k) (hm s n H.l.pres k) ?_
  rw [H.tgt k]; exact hm s' n' H.r.pres k

/-! ### Two charts of one region -/

/-- The side which a chart gives to a point. -/
abbrev Pos (f : SphereMap) (p : Sph) : Prop := 0 < (value (InverseOn f (closure half) p)).re

theorem aff_closed {a : ℝ} (ha : 0 < a) {z : Sph} (hz : z ∈ closure half) : N17_2Chart.aff a 0 z ∈ closure half := by
  induction z using OnePoint.rec with
  | infty => exact hz
  | coe z =>
    refine N27_4Fin.pt_bar ?_
    have h3 : (0 : ℝ) ≤ z.im := N1_1.mem_closure_half hz
    show (0 : ℝ) ≤ ((a : ℂ) * z + ((0 : ℝ) : ℂ)).im
    simpa using mul_nonneg ha.le h3

theorem aff_back {a : ℝ} (ha : 0 < a) (z : Sph) : N17_2Chart.aff a 0 (N17_2Chart.aff a⁻¹ 0 z) = z := by
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  induction z using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt _ = pt _
    congr 1
    push_cast
    rw [add_zero, add_zero, mul_inv_cancel_left₀ ha']

theorem pos_iff {f g : SphereMap} (h : P226.Fol f g) (hg : InjOn g (closure half)) (p : Sph) : Pos f p ↔ Pos g p := by
  obtain ⟨a, ha, he⟩ := h
  by_cases hp : ∃ z, z ∈ closure half ∧ f z = p
  · obtain ⟨h1, h2⟩ := Classical.epsilon_spec (p := fun z => z ∈ closure half ∧ f z = p) hp
    change InverseOn f (closure half) p ∈ closure half at h1
    change f (InverseOn f (closure half) p) = p at h2
    have h3 : g (N17_2Chart.aff a 0 (InverseOn f (closure half) p)) = p := (he h1).symm.trans h2
    have h4 := aff_closed ha h1
    obtain ⟨h5, h6⟩ := Classical.epsilon_spec (p := fun z => z ∈ closure half ∧ g z = p) ⟨_, h4, h3⟩
    change InverseOn g (closure half) p ∈ closure half at h5
    change g (InverseOn g (closure half) p) = p at h6
    have h7 := hg h5 h4 (h6.trans h3.symm)
    unfold Pos
    rw [h7]
    generalize InverseOn f (closure half) p = z
    induction z using OnePoint.rec with
    | infty => exact Iff.rfl
    | coe z =>
      show 0 < z.re ↔ 0 < ((a : ℂ) * z + ((0 : ℝ) : ℂ)).re
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      exact (mul_pos_iff_of_pos_left ha).symm
  · have hp' : ¬ ∃ z, z ∈ closure half ∧ g z = p := by
      rintro ⟨z, hz, e⟩
      refine hp ⟨N17_2Chart.aff a⁻¹ 0 z, aff_closed (inv_pos.2 ha) hz, ?_⟩
      rw [he (aff_closed (inv_pos.2 ha) hz)]
      show g (N17_2Chart.aff a 0 (N17_2Chart.aff a⁻¹ 0 z)) = p
      rw [aff_back ha]; exact e
    have e : (fun z => z ∈ closure half ∧ f z = p) = fun z => z ∈ closure half ∧ g z = p :=
      funext fun z => propext ⟨fun h => absurd ⟨z, h⟩ hp, fun h => absurd ⟨z, h⟩ hp'⟩
    unfold Pos InverseOn
    rw [e]

theorem chart_chord (H : SlotOK ∅ d w s n) {y : Sph} (hy : y ∈ (slotFan ∅ d w s n).Y) :
    ChordChart (callerChart w s n y) (callerRegion w s n) (sourcePoint w s n) y ∧ InjOn (callerChart w s n y) (closure half) := by
  obtain ⟨⟨z, hz, rfl⟩, -⟩ := hy
  have E := good_ends H hz
  have e1 : callerChart w s n ((w.1.quantum s n).sphereMap (pt z)) = (w.1.quantum s n).sphereMap ∘ discChord (w.2 s n).1 z := callerChart_to H.valid E
  obtain ⟨⟨R, hR, hu⟩, hinj, -⟩ := H.valid
  have eR : callerRegion w s n = R := P223.embed_image hu
  have G : P226.Gd (w.1.quantum s n, (0 : ℝ), (w.2 s n).1, z) := ⟨by
    show IsUniformization _ disc (callerRegion w s n)
    rw [eR]; exact hu, hinj, E.1, E.2.1, E.2.2⟩
  have hc := G.cht
  have hs := G.strip
  have e2 : P226.fa (w.1.quantum s n, (0 : ℝ), (w.2 s n).1, z) = (w.1.quantum s n).sphereMap ∘ discChord (w.2 s n).1 z := rfl
  rw [e2] at hc
  show ChordChart (callerChart w s n ((w.1.quantum s n).sphereMap (pt z))) _ _ _ ∧ InjOn (callerChart w s n ((w.1.quantum s n).sphereMap (pt z))) _
  rw [e1]
  refine ⟨⟨⟨hc.unif, hc.cont⟩, ?_, ?_⟩, hc.inj⟩
  · exact congrArg (w.1.quantum s n).sphereMap hs.1.2.1
  · exact congrArg (w.1.quantum s n).sphereMap hs.1.2.2

theorem pos_same (H : SlotOK ∅ d w s n) (H' : SlotOK ∅ d w s' n') (hR : callerRegion w s n = callerRegion w s' n') (hx : sourcePoint w s n = sourcePoint w s' n')
    (hpole : pole ∉ callerRegion w s n) {y : Sph} (hy : y ∈ (slotFan ∅ d w s n).Y) (hy' : y ∈ (slotFan ∅ d w s' n').Y) (p : Sph) :
    Pos (callerChart w s n y) p ↔ Pos (callerChart w s' n' y) p := by
  obtain ⟨c1, i1⟩ := chart_chord H hy
  obtain ⟨c2, i2⟩ := chart_chord H' hy'
  rw [← hR, ← hx] at c2
  exact pos_iff (N13_1Fin.chord_unique hpole c1 c2 (fun p hp h => i2 hp P226.zero_closure (h.trans c2.2.1.symm))
    fun p hp h => i2 hp N17_2Chart.pole_mem (h.trans c2.2.2.symm)) i2 p

theorem first_pos {R : Set Sph} {f g : SphereMap} (h : ∀ p, Pos f p ↔ Pos g p) (c : Curve) (s t : ℝ) : firstDirectionIn R f c s t = firstDirectionIn R g c s t := by
  unfold firstDirectionIn
  split_ifs with hh
  · exact congrArg some (decide_eq_decide.2 (h _))
  · rfl

theorem read_pos {R : Set Sph} {f g : SphereMap} (h : ∀ p, Pos f p ↔ Pos g p) (K : Set Sph) (V : Window) (A : List DirectedPortion) (c : Curve) :
    anchoredReadout K V R f A c = anchoredReadout K V R g A c := by
  unfold anchoredReadout
  simp only [first_pos h]

end CriticalFK.P227
#print axioms CriticalFK.P227.Twin.tests
#print axioms CriticalFK.P227.pos_same
#print axioms CriticalFK.P227.read_pos
