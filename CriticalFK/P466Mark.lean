import CriticalFK.P466Sys
import CriticalFK.P466GdMk
import InteractingSLE.WangWu.ReverseContactGood

/-!
# The explored set is a marked set with mean zero in the rest
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P466
open S44 S10 P25
open S07 (SignedRecord signedStopPast geometricMarks)
open S05 (parentTrace)
open P110 (Mo Mi)
open InteractingSLE (hittingSigma)
open InteractingSLE.LocalSets
local notation "QH" => QuantumZipper.H

variable {c : ℝ} {x y : ℂ} {τ : SignedRecord → ℝ≥0}

/-- The explored set in the half-plane. -/
def lam (c : ℝ) (x y : ℂ) (τ : SignedRecord → ℝ≥0) (k : HField) : Set ℂ := setH (Mo x (P101.mid x y)) (lay c x y τ (back c x y k)).trace

/-- The mean in the half-plane. -/
def mval (c : ℝ) (x y : ℂ) (τ : SignedRecord → ℝ≥0) (k : HField) : ℂ → ℝ :=
  valH (Mo x (P101.mid x y)) dWin (2 * heightGap) c (lay c x y τ (back c x y k))

/-- What holds for the layer of almost every field. -/
structure Lay (c : ℝ) (x y : ℂ) (τ : SignedRecord → ℝ≥0) (k : HField) : Prop where
  hs : Hs k (crit k)
  tr : (lay c x y τ (back c x y k)).trace = closure (frontier IGBlueprint.D ∪ parentTrace (geometricMarks x y) (crit k) '' Icc 0 (tim c x y τ k))
  rule : ∀ n, CellIndex dWin (lay c x y τ (back c x y k)) n → LabelRule c x y (crit k) (tim c x y τ k) (lay c x y τ (back c x y k)) n

theorem ae_lay (hT : Q13_transport) (hd : GoodMarks x y) (hL : LocalAt c x y τ) (hs : ∀ᵐ k ∂zeroLaw, Hs k (crit k)) :
    ∀ᵐ k ∂zeroLaw, Lay c x y τ k := by
  have h1 := hL.1
  rw [← back_law hT hd] at h1
  filter_upwards [hs, ae_of_ae_map (back_meas hd).aemeasurable h1] with k a b
  have e : (signedExploration c x y (back c x y k)).geometry = crit k := geo_back hd k
  refine ⟨a, ?_, ?_⟩
  · have := b.2.1; rw [e] at this; exact this
  · have := b.2.2; rw [e] at this; exact this

variable {k : HField}

theorem Lay.gen (K : Lay c x y τ k) : P106.Gen (crit k) := K.hs.tour.fine.gen

theorem Lay.tr' (K : Lay c x y τ k) : (lay c x y τ (back c x y k)).trace =
    frontier IGBlueprint.D ∪ parentTrace (geometricMarks x y) (crit k) '' Icc 0 (tim c x y τ k) := by
  rw [K.tr]
  exact (isClosed_frontier.union (isCompact_Icc.image (P103.parentTrace_continuous _ K.gen.tame)).isClosed).closure_eq

theorem Lay.lam_eq (hd : GoodMarks x y) (K : Lay c x y τ k) : lam c x y τ k = QH ∩ (crit k).full '' Icc 0 (tim c x y τ k) := by
  ext z
  show z ∈ QH ∧ Mo x (P101.mid x y) z ∈ (lay c x y τ (back c x y k)).trace ↔ z ∈ QH ∧ z ∈ (crit k).full '' Icc 0 (tim c x y τ k)
  rw [K.tr']
  refine and_congr_right fun hz => ⟨?_, ?_⟩
  · rintro (h | ⟨r, hr, e⟩)
    · have h1 := mo_ball hd (show 0 < z.im from hz)
      have : frontier (IGBlueprint.D) = Metric.sphere 0 1 := frontier_ball (0 : ℂ) one_ne_zero
      rw [this] at h
      exact absurd (mem_sphere_zero_iff_norm.1 h) (mem_ball_zero_iff.1 h1).ne
    · refine ⟨r, hr, mo_inj_iff hd (K.gen.tame.2 r) (le_of_lt hz) ?_⟩
      rw [← e]; exact (P112.trace_eq (d := geometricMarks x y) hd K.gen.tame r).symm
  · rintro ⟨r, hr, rfl⟩
    exact Or.inr ⟨r, hr, P112.trace_eq (d := geometricMarks x y) hd K.gen.tame r⟩

theorem Lay.unb (hd : GoodMarks x y) (K : Lay c x y τ k) : ∀ z ∈ lowerUnion (lam c x y τ k),
    ¬ Bornology.IsBounded (connectedComponentIn (lowerUnion (lam c x y τ k)) z) := by
  rw [K.lam_eq hd]
  have e : lowerUnion (QH ∩ (crit k).full '' Icc 0 (tim c x y τ k)) = {w : ℂ | w.im ≤ 0} ∪ (crit k).full '' Icc 0 (tim c x y τ k) := by
    ext z
    show (z ∈ QH ∧ _) ∨ z.im ≤ 0 ↔ z.im ≤ 0 ∨ _
    rcases le_or_gt z.im 0 with hz | hz
    · exact ⟨fun _ => Or.inl hz, fun _ => Or.inr hz⟩
    · exact ⟨fun h => h.elim (fun h => Or.inr h.2) Or.inl, fun h => h.elim Or.inr fun h => Or.inl ⟨hz, h⟩⟩
  have hc : IsPreconnected (lowerUnion (QH ∩ (crit k).full '' Icc 0 (tim c x y τ k))) := by
    rw [e]
    refine IsPreconnected.union 0 (by simp) ⟨0, ⟨le_rfl, zero_le⟩, K.gen.full0⟩ InteractingSLE.isPreconnected_lowerHalf ?_
    exact isPreconnected_Icc.image _ K.gen.tame.1.continuousOn
  intro z hz hb
  refine InteractingSLE.not_isBounded_lowerHalf (hb.subset fun w hw => ?_)
  exact hc.subset_connectedComponentIn hz subset_rfl (Or.inr hw)

/-- The rest is a cell of the explored layer, with the label `c`. -/
theorem Lay.cell (hd : GoodMarks x y) (K : Lay c x y τ k) : ∃ n, CellIndex dWin (lay c x y τ (back c x y k)) n ∧
    points (cell dWin (lay c x y τ (back c x y k)) n) = S05.targetComponent (geometricMarks x y) (crit k) (tim c x y τ k) ∧
    (lay c x y τ (back c x y k)).label n = c := by
  set A := lay c x y τ (back c x y k) with hA
  set t := tim c x y τ k with ht
  have hU := (P112.target_spec (d := geometricMarks x y) hd K.gen.tame t).1
  have eO : points dWin \ A.trace = IGBlueprint.D \ parentTrace (geometricMarks x y) (crit k) '' Icc 0 t := by
    rw [ptsD, K.tr']
    ext w
    constructor
    · rintro ⟨a, b⟩; exact ⟨a, fun h => b (Or.inr h)⟩
    · rintro ⟨a, b⟩
      refine ⟨a, fun h => h.elim (fun h => ?_) b⟩
      have : frontier (IGBlueprint.D) = Metric.sphere 0 1 := frontier_ball (0 : ℂ) one_ne_zero
      rw [this] at h
      exact (mem_ball_zero_iff.1 a).ne (mem_sphere_zero_iff_norm.1 h)
  have h1 : restChart x y (crit k) t 0 ∈ S05.targetComponent (geometricMarks x y) (crit k) t :=
    (rest_cht hd K.gen t).bij.mapsTo (Metric.mem_ball_self one_pos)
  obtain ⟨n, hn⟩ := P202.exists_cell (V := dWin) (A := A) (by rw [eO]; exact P112.comp_sub hU h1)
  have hi := P202.index_of_mem hn
  have e1 : points (S10.cell dWin A n) = S05.targetComponent (geometricMarks x y) (crit k) t := by
    have hi1 := hi.1
    rw [P202.points_cell hi] at hn ⊢
    rw [eO] at hi1 hn ⊢
    exact P112.comp_eq ⟨_, hi1, rfl⟩ hU hn h1
  exact ⟨n, hi, e1, rest_label hd K.gen (K.rule n hi) e1⟩

/-- **The mean in the rest.** -/
theorem Lay.mean (hd : GoodMarks x y) (K : Lay c x y τ k) : ∀ z ∈ P106.dom (crit k) (tim c x y τ k), mval c x y τ k z = 0 := by
  intro z hz
  obtain ⟨n, -, h2, h3⟩ := K.cell hd
  have h1 : Mo x (P101.mid x y) z ∈ S05.targetComponent (geometricMarks x y) (crit k) (tim c x y τ k) := by
    rw [P114.target_ma (d := geometricMarks x y) hd K.gen]; exact ⟨z, hz, rfl⟩
  rw [← h2] at h1
  show lm dWin (2 * heightGap) c (lay c x y τ (back c x y k)) _ = 0
  have hg := P201.gap_pos
  have e3 : layerMean dWin (lay c x y τ (back c x y k)) (Mo x (P101.mid x y) z) = c := by rw [P202.layerMean_of_mem h1, h3]
  rw [lm_eq (by rw [e3, sub_self, abs_zero]; linarith), e3, sub_self]

/-! ## The configuration -/

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HField} {X : Ω → Stage}
  {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}

theorem marked_of (hT : Q13_transport) (hd : GoodMarks x y) (hτ : Measurable τ) (hL : LocalAt c x y τ) (mh : Measurable h) (hl : P.map h = zeroLaw)
    (hs : ∀ᵐ k ∂zeroLaw, Hs k (crit k)) :
    Lib.ExtYu.MarkedSet (past c x y τ h) P h (fun ω => lam c x y τ (h ω)) ∧
    Lib.ExtYu.IsMeanGiven P h (fun ω => lam c x y τ (h ω)) (fun _ => 0) (fun ω => mval c x y τ (h ω)) := by
  have R := rec_of (Ω := Ω) (P := P) (h := h) hT hd hτ hL mh hl hs
  have bd : Bornology.IsBounded (points dWin) := round_isJordanWindow.2
  have e : (fun ω => fieldH (mo_bij hd) c (back c x y (h ω))) = h := funext fun ω => fieldH_back hd (h ω)
  have r1 := R.loc (mo_bij hd) bd
  have r2 := R.isMeanGiven (mo_bij hd) bd
  have r3 := R.lset (mo_bij hd) bd
  rw [e] at r1 r2 r3
  refine ⟨⟨R.le, r3.meas, ?_, r3.rel, r1, ?_⟩, r2⟩
  · refine le_trans ?_ (show MeasurableSpace.comap h inferInstance ≤ aeSigma (MeasurableSpace.comap h inferInstance) P from fun s hs => ⟨s, hs, ae_eq_refl _⟩)
    refine measurable_iff_comap_le.1 ?_
    exact (past_meas hT.1 hd (hT.2.1 c x y hd).1 hτ).comp ((back_meas hd).comp (comap_measurable h))
  · have h1 := ae_lay hT hd hL hs
    rw [← hl] at h1
    exact (ae_of_ae_map mh.aemeasurable h1).mono fun ω K => K.unb hd

end CriticalFK.P466
