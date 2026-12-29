import CriticalFK.P464Word
import CriticalFK.P25Std

/-! P464, `Q13_grid`, 13: a Borel list of the pockets of a line with any legal word (`P25List`, `P25Std` for general words). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib CriticalFK.P25
open MoT.S13S2 (spot slot dom_eq_of_mem slot_inj measurableSet_slot measurable_chart)
open scoped ENNReal Classical
namespace CriticalFK.P464

variable {w : Word}

theorem ch_prob (hl : w.legal) : IsProbabilityMeasure (chordal 4 w) := StageLaw.isProbabilityMeasure_chordal four.1 hl.1

theorem ch_good (hl : w.legal) : ∀ᵐ c ∂chordal 4 w, N4_5I.Good c := N4_5I.C3a 4 _ four (N5_2.ready_of_legal hl) hl

theorem ch_null (hl : w.legal) : ∀ᵐ c ∂chordal 4 w, volume c.realTrace = 0 := N14_2.ordinary_null four hl

/-- **The list** of the pockets on one side. -/
theorem list_w (s : Side) (hl : w.legal) : ∃ q : ℕ → Curve → Pocket, (∀ i, Measurable (q i)) ∧
      ∀ᵐ c ∂chordal 4 w, ∀ p : Pocket, p.ofChord c → p.side = s → ∃ i, c ∈ slot s q i ∧ (q i c).dom = p.dom := by
  have := ch_prob hl
  have hm : ∀ i : ℕ, Measurable fun c : Curve => ((fun _ : ℕ => spot i), c) := fun i => measurable_const.prodMk measurable_id
  have hsel : ∀ i : ℕ, ∃ q : (ℕ → ℂ) × Curve → Pocket, Measurable q ∧
      ∀ᵐ y ∂(chordal 4 w).map (fun c => ((fun _ : ℕ => spot i), c)), N34_4.PocketAt s (q y) y.1 y.2 := by
    intro i
    refine N34_4.pocket_choice s _ ?_
    have hinj : MeasurableEmbedding fun c : Curve => ((fun _ : ℕ => spot i), c) := measurableEmbedding_prodMk_left _
    refine hinj.ae_map_iff.2 ?_
    filter_upwards [ch_good hl, ch_null hl] with c hc h0
    exact ⟨hc.1, good_chord hc, exists_side hc h0 s⟩
  choose Q hQ hQ' using hsel
  refine ⟨fun i c => Q i ((fun _ => spot i), c), fun i => (hQ i).comp (hm i), ?_⟩
  have h1 : ∀ᵐ c ∂chordal 4 w, ∀ i, N34_4.PocketAt s (Q i ((fun _ => spot i), c)) (fun _ => spot i) c :=
    ae_all_iff.2 fun i => ae_of_ae_map (hm i).aemeasurable (hQ' i)
  filter_upwards [h1] with c hc p hp hs
  have hne : ∃ i, spot i ∈ points p.dom := by
    have h2 : (points p.dom).Nonempty := by
      obtain ⟨z, hz, e⟩ := hp.2.2.2.1
      exact ⟨z, e ▸ mem_connectedComponentIn hz⟩
    exact (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open p.dom.isOpen h2
  set i := Nat.find hne with hi
  have h2 : spot i ∈ points p.dom := Nat.find_spec hne
  have h3 := hc i
  have h4 := h3.2.2.1 ⟨p, hp, hs, h2⟩
  have h5 := dom_eq_of_mem h3.1 hp h4 h2
  exact ⟨i, ⟨h3.1, h3.2.1, h4, fun j hj => by rw [h5]; exact Nat.find_min hne hj⟩, h5⟩

/-- The list of the pockets on the side `t`. -/
def qk (w : Word) (t : Side) : ℕ → Curve → Pocket := if h : w.legal then (list_w t h).choose else fun _ _ => default

theorem qk_spec (hl : w.legal) (t : Side) : (∀ i, Measurable (qk w t i)) ∧ ∀ᵐ c ∂chordal 4 w, ∀ p : Pocket, p.ofChord c → p.side = t →
      ∃ i, c ∈ slot t (qk w t) i ∧ (qk w t i c).dom = p.dom := by
  have e : qk w t = (list_w t hl).choose := dite_eq_left hl
  rw [e]; exact (list_w t hl).choose_spec

/-- The entries of the list which count. -/
def okw (w : Word) (i : Ix) : Set Curve := slot i.1 (qk w i.1) i.2 ∩ {c | N4_5I.Good c}

/-- The charts of the pockets. -/
def kw (w : Word) (i : Ix) (c : Curve) : SphereMap := if c ∈ okw w i then (qk w i.1 i.2 c).chart else id

theorem kw_eq {i : Ix} {c : Curve} (hc : c ∈ okw w i) : kw w i c = (qk w i.1 i.2 c).chart := ite_eq_left hc

theorem V_kw {i : Ix} {c : Curve} (hc : c ∈ okw w i) : V (kw w i c) = points (qk w i.1 i.2 c).dom := by
  rw [kw_eq hc]; exact (gd_chart hc.1.1).2

theorem kw_gd (i : Ix) (c : Curve) : Gd (kw w i c) := by
  by_cases hc : c ∈ okw w i
  · rw [kw_eq hc]; exact (gd_chart hc.1.1).1
  · rw [show kw w i c = id from ite_eq_right hc]; exact gd_id

theorem kw_disj {c : Curve} {i j : Ix} (hij : i ≠ j) (hi : c ∈ okw w i) (hj : c ∈ okw w j) : Disjoint (V (kw w i c)) (V (kw w j c)) := by
  rw [V_kw hi, V_kw hj]
  refine disjoint_left.2 fun z hz hz' => hij ?_
  have hd := dom_eq_of_mem hi.1.1 hj.1.1 hz hz'
  have hs := (MoT.S12G.same_pocket ⟨hi.2.1, good_chord hi.2⟩ hi.1.1 hj.1.1 hd).1
  have h1 : i.1 = j.1 := hi.1.2.1.symm.trans (hs.trans hj.1.2.1)
  obtain ⟨a, i⟩ := i
  obtain ⟨b, j⟩ := j
  obtain rfl : a = b := h1
  exact Prod.ext rfl (slot_inj hi.1 hj.1 hd)

theorem okw_meas (hl : w.legal) (i : Ix) : MeasurableSet (okw w i) :=
  (measurableSet_slot (qk_spec hl i.1).1 i.2).inter N4_5I.measurableSet_good

theorem kw_meas (hl : w.legal) (i : Ix) (z : Sph) : Measurable fun c => kw w i c z := by
  have e : (fun c => kw w i c z) = fun c => if c ∈ okw w i then (qk w i.1 i.2 c).chart z else z := by
    funext c; unfold kw; split_ifs <;> rfl
  rw [e]
  exact Measurable.ite (okw_meas hl i) ((measurable_chart z).comp ((qk_spec hl i.1).1 i.2)) measurable_const

theorem kw_comp {c : Curve} {i : Ix} (hi : c ∈ okw w i) : ∃ z ∈ H \ c.finiteTrace, V (kw w i c) = connectedComponentIn (H \ c.finiteTrace) z := by
  rw [V_kw hi]
  obtain ⟨z, hz, e⟩ := hi.1.1.2.2.2.1
  exact ⟨z, hz, e⟩

/-- Every component is on the list. -/
theorem kw_all (hl : w.legal) : ∀ᵐ c ∂chordal 4 w, ∀ z ∈ H \ c.finiteTrace, ∃ i, c ∈ okw w i ∧ z ∈ V (kw w i c) := by
  filter_upwards [(qk_spec hl .left).2, (qk_spec hl .right).2, ch_good hl] with c h1 h2 h3 z hz
  obtain ⟨p, hp, e⟩ := good_pocket h3 (A := connectedComponentIn (H \ c.finiteTrace) z) ⟨z, hz, rfl⟩
  have hzp : z ∈ points p.dom := e ▸ mem_connectedComponentIn hz
  obtain ⟨i, hi, hd⟩ : ∃ i, c ∈ slot p.side (qk w p.side) i ∧ (qk w p.side i c).dom = p.dom := by
    rcases hs : p.side with _ | _
    · exact h1 p hp hs
    · exact h2 p hp hs
  refine ⟨(p.side, i), ⟨hi, h3⟩, ?_⟩
  rw [V_kw (i := (p.side, i)) ⟨hi, h3⟩]
  show z ∈ points (qk w p.side i c).dom
  rw [hd]; exact hzp

theorem kw_reg (hl : w.legal) : ∀ᵐ c ∂chordal 4 w, (⋃ i, ⋃ _ : c ∈ okw w i, V (kw w i c)) = H \ c.finiteTrace := by
  filter_upwards [kw_all hl] with c h
  ext z
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, hi, hz⟩
    obtain ⟨y, -, e⟩ := kw_comp hi
    rw [e] at hz; exact connectedComponentIn_subset _ _ hz
  · intro hz; obtain ⟨i, hi, h⟩ := h z hz; exact ⟨i, hi, h⟩

/-- Fixed points of the half-plane are off the line. -/
theorem ch_off (hl : w.legal) {z : ℂ} (hz : z ∈ H) : ∀ᵐ c ∂chordal 4 w, z ∉ c.finiteTrace :=
  N35_4FinCho.ae_notMem_chordal (k := 4) (by norm_num) (by norm_num) hl.1 (show (0 : ℝ) < z.im from hz).ne'

theorem vol_of_dim {c : Curve} (h : dimH (H ∩ c.finiteTrace) ≤ ENNReal.ofReal (1 + 4 / 8)) : volume (H ∩ c.finiteTrace) = 0 := by
  refine InteractingSLE.volume_eq_zero_of_dimH_lt_two (h.trans_lt ?_)
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)

open IGBlueprint.Lib.N4_5K (gCF offTr offTr_sub) in
/-- **From a line, or its head, to a splitting.** -/
theorem cut_of {ι : Type} [Countable ι] {μ : Measure Curve} [IsProbabilityMeasure μ] {g : Curve → Curve} {A : ι → Set Curve} {F : ι → Curve → ℂ → ℂ}
    {u : ι → ℂ → ℝ} {B : ℝ} (h : Cls A F u B) {u0 : ℂ → ℝ} (hm0 : Measurable u0) (hb0 : ∀ z ∈ H, |u0 z| ≤ B) (hu0 : ∀ z ∈ H, u0 z = w.mean 4 z)
    (hid : ∀ Φ : HTest, ∫ c, gCF (offTr (g c)) (mc w (g c)) Φ ∂μ = gCF HO (w.mean 4) Φ)
    (hr : ∀ᵐ c ∂μ, rgn A F c = offTr (g c)) (hv : ∀ᵐ c ∂μ, volume (H ∩ (g c).finiteTrace) = 0)
    (hval : ∀ᵐ c ∂μ, ∀ i, c ∈ A i → ∀ z ∈ H, mc w (g c) (F i c z) = u i z) (hoff : ∀ z ∈ H, ∀ᵐ c ∂μ, z ∉ (g c).finiteTrace) :
    Cut μ A F u u0 B := by
  refine { h with prob := inferInstance, mu0 := hm0, bu0 := hb0, hit := fun z hz => ?_, id := fun Φ => ?_ }
  · filter_upwards [hr, hoff z hz] with c h1 h2
    rw [h1]; exact ⟨hz, h2⟩
  · have e1 : gCF HO (w.mean 4) Φ = gc H u0 Φ := by
      unfold gCF gc
      have : ∫ z, w.mean 4 z * Φ z = ∫ z in H, u0 z * Φ z := by
        rw [← integral_indicator (show IsOpen H from QuantumZipper.isOpen_H).measurableSet]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        by_cases hz : z ∈ H
        · simp only [indicator_of_mem hz]; rw [hu0 z hz]
        · simp only [indicator_of_notMem hz]
          rw [image_eq_zero_of_notMem_tsupport fun h => hz (Φ.tsupport_subset h), mul_zero]
      rw [this]; rfl
    rw [← e1, ← hid Φ]
    refine integral_congr_ae ?_
    filter_upwards [hr, hv, hval] with c h1 h2 h3
    have h4 : ∀ z ∈ rgn A F c, val A F u c z = mc w (g c) z := fun z hz => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hz
      obtain ⟨y, hy, rfl⟩ := hi.2
      rw [h.val_eq hi, (h.wk i c).iv_co hy, h3 i hi.1 y hy]
    unfold gCF gc
    rw [← h1]
    have : ∫ z in rgn A F c, val A F u c z * Φ z = ∫ z, mc w (g c) z * Φ z := by
      rw [← integral_indicator (h.op c).measurableSet]
      refine integral_congr_ae ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with z hz
      by_cases hz' : z ∈ rgn A F c
      · rw [indicator_of_mem hz', h4 z hz']
      · have h0 : Φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz ⟨Φ.tsupport_subset h, by
          by_contra hn
          exact hz' (h1 ▸ ⟨Φ.tsupport_subset h, hn⟩)⟩
        rw [indicator_of_notMem hz', h0, mul_zero]
    rw [this]

end CriticalFK.P464
