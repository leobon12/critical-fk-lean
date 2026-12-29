import CriticalFK.P472Set
import CriticalFK.P231DiskTest
import CriticalFK.P100Good
import CriticalFK.P231Tests

/-! P472, part 4: the invariant tests which say that a disk of the exploration is a good critical surface, and their law under the
kernels `K 2` and `J 2`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical

namespace CriticalFK.P472
open S04 P291
open P88 (moved act autM autI GoodLen)
open MoT.Anc6 (ofStrip)
open P104 (LM)

/-- The set of good surfaces. -/
def GS : Set HField := exists_set.choose
theorem GS_meas : MeasurableSet GS := exists_set.choose_spec.1
theorem GS_surf {k : HField} (h : k ∈ GS) : Surf5 k := exists_set.choose_spec.2.1 k h
theorem GS_moved (g : DiskAut) {k : HField} (h : k ∈ GS) : moved 2 g k ∈ GS := exists_set.choose_spec.2.2.1 g k h
theorem GS_full {s : ℝ} (hs : 0 < s) : ∀ᵐ ω ∂shapeLaw 2, ofStrip 2 (S04.diskField 2 s ω) ∈ GS := exists_set.choose_spec.2.2.2 s hs

theorem GS_iff {g : DiskAut} {k : HField} : moved 2 g k ∈ GS ↔ k ∈ GS :=
  ⟨fun h => by have := GS_moved (autI g) h; rwa [moved_one] at this, GS_moved g⟩

/-- A good disk record. -/
structure DOk (D : DiskState) : Prop where
  mem : ofStrip 2 D.1 ∈ GS
  mass : 0 < (D.2.2 : Measure ℂ) univ
  circle : P228.CircleGood (D.2.2 : Measure ℂ)

theorem DOk.length {D : DiskState} (h : DOk D) : ∃ s, 0 < s ∧ CircleLength (D.2.2 : Measure ℂ) s :=
  ⟨_, ENNReal.toReal_pos h.mass.ne' (measure_ne_top _ _), h.circle.length⟩

theorem measurable_dok : MeasurableSet {D : DiskState | DOk D} := by
  have e : {D : DiskState | DOk D} = (fun D : DiskState => ofStrip 2 D.1) ⁻¹' GS ∩ ({D | 0 < (D.2.2 : Measure ℂ) univ} ∩
      {D | P228.CircleGood (D.2.2 : Measure ℂ)}) := by
    ext D; exact ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [e]
  exact (((P91.measurable_ofStrip 2).comp measurable_fst) GS_meas).inter
    ((measurableSet_lt measurable_const (P91.measurable_mass.comp measurable_snd.snd)).inter (measurable_snd.snd P228.measurableSet_circleGood))

theorem field_iff {D D' : DiskState} {f : ℂ → ℂ} {θ : DiskAut} (hθ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, f z = autMap θ z)
    (h : S05.unitField 2 D' = chg 2 dWin f (S05.unitField 2 D)) : ofStrip 2 D'.1 = moved 2 θ (ofStrip 2 D.1) := by
  rw [P100.read_unit 2 D', h, P100.unit_read 2 D, ← P88.moved_eq]
  congr 1
  exact S03S2.chg_congr' 2 (fun z hz => hθ z (mem_closedBall_zero_iff.2 (P88.mem_disk.1 hz).le)) _

theorem dok_iff {D D' : DiskState} (_hd : S05.DiskDataSupported D) (hd' : S05.DiskDataSupported D') {f : ℂ → ℂ}
    (hf : ConfOnto f dWin dWin) (hc : ContinuousOn f (Metric.closedBall 0 1))
    (h : S05.unitField 2 D' = chg 2 dWin f (S05.unitField 2 D)) (hb : (D.2.2 : Measure ℂ) = (D'.2.2 : Measure ℂ).map f) :
    DOk D ↔ DOk D' := by
  obtain ⟨θ, hθ⟩ := P104.exists_aut hf hc
  have h1 := field_iff (fun z hz => hθ hz) h
  have hae : ∀ᵐ z ∂(D'.2.2 : Measure ℂ), z ∈ S04.boundaryCircle := by rw [ae_iff]; exact hd'.2
  have hb1 : (D.2.2 : Measure ℂ) = (D'.2.2 : Measure ℂ).map (autMap θ) := by
    rw [hb]
    exact Measure.map_congr (hae.mono fun z hz => hθ (mem_closedBall_zero_iff.2 (le_of_eq (show ‖z‖ = 1 from hz))))
  have hb2 := P231.back_measure hd'.2 hb1
  have hm : (D.2.2 : Measure ℂ) univ = (D'.2.2 : Measure ℂ) univ := by
    rw [hb1, Measure.map_apply (P88.measurable_autMap θ) MeasurableSet.univ, preimage_univ]
  constructor
  · intro H
    exact ⟨by rw [h1]; exact GS_moved θ H.mem, hm ▸ H.mass, by rw [hb2]; exact H.circle.map_aut _⟩
  · intro H
    exact ⟨GS_iff.1 (h1 ▸ H.mem), hm ▸ H.mass, by rw [hb1]; exact H.circle.map_aut θ⟩

def rT (d : S05.D) : ℝ≥0∞ := if DOk d.1 then 0 else 1
def mT (d : S05.MarkedD) : ℝ≥0∞ := if DOk d.1.1 then 0 else 1

theorem rT_meas : Measurable rT := Measurable.ite (measurable_fst measurable_dok) measurable_const measurable_const
theorem mT_meas : Measurable mT := Measurable.ite (measurable_fst.fst measurable_dok) measurable_const measurable_const
theorem rT_le (d : S05.D) : rT d ≤ 1 := by unfold rT; split_ifs <;> simp
theorem mT_le (d : S05.MarkedD) : mT d ≤ 1 := by unfold mT; split_ifs <;> simp
theorem rT_zero {d : S05.D} : rT d = 0 ↔ DOk d.1 := by unfold rT; split_ifs with h <;> simp [h]
theorem mT_zero {d : S05.MarkedD} : mT d = 0 ↔ DOk d.1.1 := by unfold mT; split_ifs with h <;> simp [h]

theorem rT_inv : S05.RootInvariant 2 rT := by
  intro d d' f hd hd' hf hc hr _ hb
  unfold S05.rootSurface Srf.pull at hr
  injection hr with _ h2 h3
  unfold rT; rw [propext (dok_iff hd hd' hf hc h2 hb)]

theorem mT_inv : S05.MarkInvariant 2 mT := by
  intro d d' f hd hd' hf hc hr _ hb
  unfold mT; rw [propext (dok_iff hd hd' hf hc (P104.surf_field hr).1 hb)]

/-! ### The kernels -/

/-- What is known of a sampled disk. -/
structure DFull (D : DiskState) : Prop where
  ok : DOk D
  state : D = diskState 2 D.1

theorem measurable_full : MeasurableSet {D : DiskState | DFull D} := by
  have : StandardBorelSpace (FiniteMeasure ℂ) := P189.finite_standard
  have e : {D : DiskState | DFull D} = {D | DOk D} ∩ {D | D = diskState 2 D.1} := by
    ext D; exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [e]
  exact measurable_dok.inter (measurableSet_eq_fun measurable_id ((P101.measurable_diskState 2).comp measurable_fst))

theorem disk_full {s : ℝ} (hs : 0 < s) : ∀ᵐ D ∂diskLaw 2 s, DFull D := by
  have hm := P88.measurable_state 2 s
  have h1 := P149.critical_boundary_good hs
  unfold diskLaw at h1 ⊢
  refine (ae_map_iff hm.aemeasurable measurable_full).2 ?_
  filter_upwards [ae_of_ae_map hm.aemeasurable h1, GS_full hs] with ω a b
  exact ⟨⟨b, by rw [a.2.1]; exact ENNReal.ofReal_pos.2 hs, P228.circleGood_of_length a⟩, rfl⟩

theorem K_full {s : ℝ} (hs : 0 < s) : ∀ᵐ d ∂S05.K 2 s, DFull d.1 := by
  show ∀ᵐ p ∂S04.sampledRootLaw 2 s, DFull p.1
  rw [P91.sampled_eq]
  exact P91.ae_graph (P91.lenOf id measurable_id) (p := fun p : S05.D => DFull p.1) (measurable_fst measurable_full)
    ((disk_full hs).mono fun d hd => ae_of_all _ fun _ => hd)

theorem J_full {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) : ∀ᵐ d ∂S05.J 2 z, DFull d.1.1 := by
  have h1 := K_full (add_pos hz.1 hz.2)
  have h2 : (S05.J 2 z).map Prod.fst = S05.K 2 (z.1 + z.2) := P91.prescribed_fst _
  rw [← h2] at h1
  exact ae_of_ae_map measurable_fst.aemeasurable h1

theorem rT_K {s : ℝ} (hs : 0 < s) : ∫⁻ d, rT d ∂S05.K 2 s = 0 := by
  rw [lintegral_eq_zero_iff rT_meas]; exact (K_full hs).mono fun d hd => rT_zero.2 hd.ok

theorem mT_J {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) : ∫⁻ d, mT d ∂S05.J 2 z = 0 := by
  rw [lintegral_eq_zero_iff mT_meas]; exact (J_full hz).mono fun d hd => mT_zero.2 hd.ok

/-! ### Use -/

theorem DFull.len {D : DiskState} (h : DFull D) : LM 2 (ofStrip 2 D.1) = D.2.2 := by
  have h1 : (D.2.2 : Measure ℂ) = (finiteVersion ((halfLength 2 (ofStrip 2 D.1)).map P91.bd) : Measure ℂ) := by
    conv_lhs => rw [h.state]
    rw [P91.lengthState_eq]; rfl
  by_cases hF : IsFiniteMeasure ((halfLength 2 (ofStrip 2 D.1)).map P91.bd)
  · rw [h1, P91.finiteVersion_coe]; rfl
  · have h0 : finiteVersion ((halfLength 2 (ofStrip 2 D.1)).map P91.bd) = 0 := by unfold finiteVersion; exact dite_eq_right hF
    rw [h0] at h1
    have := h.ok.mass
    rw [h1] at this
    exact absurd this (lt_irrefl _)

theorem DFull.good {D : DiskState} (h : DFull D) : Good4 (ofStrip 2 D.1) := by
  refine (GS_surf h.ok.mem).good fun h0 => ?_
  have h1 := h.ok.mass
  rw [← h.len] at h1
  unfold LM at h1
  rw [half_eq, h0, smul_zero, Measure.map_zero] at h1
  exact absurd h1 (lt_irrefl _)

end CriticalFK.P472
