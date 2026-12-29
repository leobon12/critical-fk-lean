import CriticalFK.P567Defs
import CriticalFK.P569Transfer
import CriticalFK.P363Joining

/-! P567: a certificate of the proposal passes to the output, and the strict gain of (9.6e), p.167. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P567
open I01

variable {Ω : Type} [MeasurableSpace Ω]

/-- A certificate depends only on the lower profiles of a region around its compact range. -/
theorem certificate_transfer {x : OrdinaryData Ω} (hx : ∀ j, 0 < x.unit j) {ξ : ℝ} {ω ω' : Ω}
    (hn : x.NormalizedComparison 0 ω) (hA : P569.Settled x ξ ω) (hE : (x.passage ξ 0).WalkLaws) {V : Set ℂ}
    (hV : IsOpen V) (hs : P569.SameLower x ξ V ω ω') {K : Set Chart} {a b : Chart} {t : ℝ≥0}
    (h : S17.ProtectedCertificate (x.passage ξ 0) ω' K a b t) (hKV : ∀ z ∈ K, z.1 ∈ V) :
    S17.ProtectedCertificate (x.passage ξ 0) ω K a b t := by
  obtain ⟨hK, ha, hb, hr⟩ := (P363.certificate_iff_free hE ω' K a b t).1 h
  have key (n : ℕ) : ∀ᶠ j in atTop, ∃ w, (x.passage ξ 0).available ω' j w ∧
      dist ((x.passage ξ 0).draw ω' j w 0) a < 1 / ((n:ℝ) + 1) ∧ dist ((x.passage ξ 0).draw ω' j w 1) b < 1 / ((n:ℝ) + 1) ∧
      range ((x.passage ξ 0).draw ω' j w) ⊆ Metric.thickening (1 / ((n:ℝ) + 1)) K ∧
      (x.passage ξ 0).cost ω' j w ≤ t + ENNReal.ofReal (1 / ((n:ℝ) + 1)) := by
    have hp : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
    have h1 := hr _ Metric.isOpen_thickening (Metric.self_subset_thickening hp K) ⟨_, hp.le⟩ (Real.toNNReal (1 / ((n:ℝ) + 1)))
      hp (Real.toNNReal_pos.2 hp)
    exact h1.mono fun j ⟨w, h1, h2, h3, h4, h5⟩ => ⟨w, h1, h2, h3, h4, h5⟩
  obtain ⟨r, hr1, hr2⟩ := Filter.extraction_forall_of_eventually key
  choose w h1 h2 h3 h4 h5 using hr2
  refine P569.transfer hx hn hA hE hV hs (P569.protected_of_near hr1 hK ha hb h1 h2 h3 h4) hKV ?_
  have h6 : Tendsto (fun n : ℕ => (t:ℝ≥0∞) + ENNReal.ofReal (1 / ((n:ℝ) + 1))) atTop (𝓝 (t + ENNReal.ofReal 0)) :=
    (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat).const_add _
  refine (liminf_le_liminf (Eventually.of_forall h5)).trans ?_
  rw [h6.liminf_eq]; simp

omit [MeasurableSpace Ω] in
/-- A crossing of a shortcut gives the marked saving. -/
theorem gain_of_crosses {O : Window} {W : ℕ → Type} {E : S17.PassageData Ω O W} {ω : Ω} (hE : S17.Splicing E)
    (hpos : E.PositiveUnits) (hS : S17.SmallCircuitsAt E ω) {m : P02.Distance O} {C c₁ : ℝ≥0} (hC : S17.UpperAt E m C ω)
    {dk U : Set O} (hU : dk ⊆ U) {p q : O} {t₀ : ℝ≥0} {K : Set O} (hK : K ⊆ dk)
    (hcert : S17.ProtectedCertificate E ω K p q t₀) {d : ℝ≥0∞} (hd : (t₀ : ℝ≥0∞) ≤ c₁ * d) {a a' e u B : ℝ} (ha : 0 < a)
    (hu : 0 < u) (he : 0 < e) (hc : c₁ < C) (he2 : e < ((C:ℝ) - c₁) * a / (16 * C))
    (hda : ENNReal.ofReal (a * u) ≤ d) {γ : C(ℝ, O)} {L s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) (htL : t ≤ L)
    (hB : t - s ≤ B * u) (hdt : d ≤ ENNReal.ofReal (t - s + 4 * e * u))
    (hvol : ENNReal.ofReal (a' * u / 2) ≤ volume (Icc s t ∩ γ ⁻¹' dk)) {v w : O} (hvw : (v = p ∧ w = q) ∨ (v = q ∧ w = p))
    (hv : P02.internalDistance m dk (γ s) v ≤ ENNReal.ofReal (2 * e * u))
    (hw : P02.internalDistance m dk w (γ t) ≤ ENNReal.ofReal (2 * e * u)) :
    S18.GainInterval E ω U dk γ L C (((C:ℝ) - c₁) * a / 2) u (B * u) a' s t := by
  have hWL : E.WalkLaws := hE.1.1
  refine ⟨h0, hst, htL, hB, hvol, ?_⟩
  have hfin : d ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdt
  have hCpos : (0:ℝ) < C := lt_of_le_of_lt c₁.2 (by exact_mod_cast hc)
  -- the shortcut in the direction of the path
  have h1 : S17.F_U E ω dk v w ≤ c₁ * d := by
    have h2 : S17.F_U E ω dk p q ≤ c₁ * d := (S17.F_U_le_certificate E ω dk p q t₀ ⟨K, hcert.choose_spec.1.1, hK, hcert⟩).trans hd
    rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h2
    · rw [P363.F_U_symm hWL]; exact h2
  have join {y z : O} (h : P02.internalDistance m dk y z ≤ ENNReal.ofReal (2 * e * u)) :
      S17.F_U E ω dk y z ≤ C * ENNReal.ofReal (2 * e * u) :=
    (P363.F_U_le_internal hWL hC (h.trans_lt ENNReal.ofReal_lt_top)).trans (by gcongr)
  have h3 : S17.F_U E ω dk (γ s) (γ t) ≤ ENNReal.ofReal (c₁ * d.toReal + 4 * C * e * u) := by
    refine (P363.F_U_triangle hE hpos hS dk _ v _).trans ?_
    refine (add_le_add (join hv) ((P363.F_U_triangle hE hpos hS dk v w _).trans (add_le_add h1 (join hw)))).trans ?_
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul C.coe_nonneg, ← ENNReal.ofReal_mul c₁.coe_nonneg, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)
  have mono : S17.F_U E ω U (γ s) (γ t) ≤ S17.F_U E ω dk (γ s) (γ t) := by
    unfold S17.F_U
    split_ifs
    · exact le_rfl
    · exact le_iInf₂ fun b ⟨K, k1, k2, k3⟩ => iInf₂_le b ⟨K, k1, k2.trans hU, k3⟩
  have ed : a * u ≤ d.toReal := (ENNReal.ofReal_le_iff_le_toReal hfin).1 hda
  have et : d.toReal - 4 * e * u ≤ t - s := by
    have := (ENNReal.le_ofReal_iff_toReal_le hfin (by have := sub_nonneg.2 hst; positivity)).1 hdt
    linarith
  have halg : ((C:ℝ) - c₁) * a * u / 2 < C * (t - s) - (c₁ * d.toReal + 4 * C * e * u) := by
    have hcc : (c₁:ℝ) < C := by exact_mod_cast hc
    have k1 : e * (16 * C) < (C - c₁) * a := (lt_div_iff₀ (by positivity)).1 he2
    have k2 : e * (16 * C) * u < (C - c₁) * a * u := mul_lt_mul_of_pos_right k1 hu
    have k3 : (C:ℝ) * (d.toReal - 4 * e * u) ≤ C * (t - s) := mul_le_mul_of_nonneg_left et hCpos.le
    have k4 : ((C:ℝ) - c₁) * (a * u) ≤ (C - c₁) * d.toReal := mul_le_mul_of_nonneg_left ed (sub_nonneg.2 hcc.le)
    nlinarith
  refine (add_le_add (mono.trans h3) le_rfl).trans ?_
  have hcc : (0:ℝ) ≤ C - c₁ := sub_nonneg.2 (by exact_mod_cast hc.le)
  rw [← ENNReal.ofReal_add (by have := d.toReal_nonneg; positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

end CriticalFK.P567
