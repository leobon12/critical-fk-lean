import CriticalFK.P570Unique
import CriticalFK.P570Label
import CriticalFK.P570Covers
import CriticalFK.P368Optima
import CriticalFK.P375Output

/-! (9.11), p.170, on the actual maps: the eligible weight of one output is at most C₂ η A N. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P570
open I01

/-- Disjoint gains on a nearly saturating minimizing path save at most the defect. -/
theorem disjoint_gain {Ω' : Type} {O : Window} {W' : ℕ → Type} {E : S17.PassageData Ω' O W'} {ω : Ω'}
    {d : P02.Distance O} (hE : S17.Splicing E) (hpos : E.PositiveUnits) (hS : S17.SmallCircuitsAt E ω)
    (hd : P02.IsLocalLengthMetric d) {C : ℝ≥0} (hU : S17.UpperAt E d C ω) {W U : Set O} {p q : O} {L : ℝ}
    {γ : C(ℝ, O)} (hγ : S18.ArcGeodesic d W p q L γ) (hγU : range γ ⊆ U) {ι : Type*} {disk : ι → Set O}
    {δ u B a' η e : ℝ} {l r : ι → ℝ} (S : Finset ι) (hu : 0 < a' * u) (hδ : 0 ≤ δ * u)
    (hg : ∀ i ∈ S, S18.GainInterval E ω U (disk i) γ L C δ u B a' (l i) (r i))
    (hdis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (Ioo (l i) (r i)) (Ioo (l j) (r j))) (hη : η ≤ C) (he : 0 ≤ e)
    (hF : ENNReal.ofReal (C - η) * ENNReal.ofReal L ≤ S17.F_U E ω U p q + ENNReal.ofReal ((1 + C) * e)) :
    (S.card : ℝ) * (δ * u) ≤ η * L + (1 + C) * e := by
  have hL := hγ.1
  have h := splice (G := fun s t => S17.F_U E ω U (γ s) (γ t)) C.coe_nonneg
    (fun a b c => P363.F_U_triangle hE hpos hS U _ _ _) l r (fun _ => ENNReal.ofReal (δ * u)) S L hL
    (fun s t hs hst ht => by
      have h1 := arc_internal hd hγ hγU hs hst ht
      refine (P363.F_U_le_internal hE.1.1 hU (h1.trans_lt ENNReal.ofReal_lt_top)).trans ?_
      rw [ENNReal.ofReal_mul C.coe_nonneg]
      exact mul_le_mul' (by simp) h1)
    (fun i hi => by
      obtain ⟨g1, g2, g3, -, g5, g6⟩ := hg i hi
      refine ⟨g1, lt_of_le_of_ne g2 fun heq => ?_, g3, g6⟩
      rw [← heq, Icc_self] at g5
      have h0 : volume ({l i} ∩ γ ⁻¹' disk i) = 0 := measure_mono_null inter_subset_left (by simp)
      rw [h0] at g5
      exact absurd (ENNReal.ofReal_pos.2 (half_pos hu)) (not_lt.2 g5)) hdis
  simp only [hγ.2.1, hγ.2.2.1, Finset.sum_const, nsmul_eq_mul] at h
  have hfin : S17.F_U E ω U p q < ∞ := (le_self_add.trans h).trans_lt ENNReal.ofReal_lt_top
  rw [← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg (Nat.cast_nonneg _) hδ),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg hL)] at h
  have hce : 0 ≤ (1 + (C : ℝ)) * e := mul_nonneg (by have := C.coe_nonneg; positivity) he
  rw [← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_mul (sub_nonneg.2 hη),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg hce, ENNReal.ofReal_le_ofReal_iff
      (add_nonneg ENNReal.toReal_nonneg hce)] at hF
  linarith

variable {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} {ξ : Ioi (0:ℝ)} {D : ST2.DGMetric} {η₀ : ℝ}

/-- Metric, small circuits and the attained upper comparison at one sample. -/
structure Regular (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) (C : ℝ≥0) (ω : Ω) : Prop where
  metric : P02.IsLocalLengthMetric (x.metric ξ D ω)
  circuits : S17.SmallCircuitsAt (x.passage ξ.val 0) ω
  upper : S17.UpperAt (x.passage ξ.val 0) (x.metric ξ D ω) C ω

theorem regular_ae (h : CoverInput) (hD : ST2.IsCriticalDG ξ D) (x : OrdinaryExtractions Ω)
    (hfin : (x.val.comparison ξ D).C 0 < ∞) :
    S17.Splicing (x.val.passage ξ.val 0) ∧ (x.val.passage ξ.val 0).PositiveUnits ∧
      ∀ᵐ ω ∂x.val.law, Regular x.val ξ D ((x.val.comparison ξ D).C 0).toNNReal ω := by
  obtain ⟨q, a, b, hq, hq8, ha, hb, hin⟩ := h ξ D hD
  have h := hin Ω x
  have hC := (P368.U9_optima_of Ω _ _ x.val.law (x.val.passage ξ.val 0) (x.val.metric ξ D)).1
    ((x.val.comparison ξ D).C 0).toNNReal (by rw [← ordinary_upperOptimum]; exact (ENNReal.coe_toNNReal hfin.ne).symm)
  refine ⟨(h.2.2.1 0).2.2, (h.2.2.1 0).1, ?_⟩
  filter_upwards [circuits ξ.property (by norm_num) hq h hC,
    h.2.2.2.1, hC] with ω h1 h2 h3
  exact ⟨h2, h1, h3⟩

/-- The constant of (9.11). It only depends on the system and the grid. -/
def outputFactor (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) : ℝ :=
  6 * (2 * ((modification x ξ D).2.multiplicity * ((modification x ξ D).1.count + 1) : ℕ) *
    (2 * ((modification x ξ D).1.chamber + 12 * (modification x ξ D).1.error) / (modification x ξ D).1.length) + 1) /
    ((modification x ξ D).1.saving * S18.weight ξ.val (modification x ξ D).1.offset)

end CriticalFK.P570
