import CriticalFK.P129Edge
import CriticalFK.P129Below
import CriticalFK.P129Mass
import CriticalFK.P129Meas
import CriticalFK.P129ModelC
import CriticalFK.P88Canon
import MoT.S03S2F

/-! The slab majorant of a field in the small half disk. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal
namespace CriticalFK.P129
open CriticalFK.S06 CriticalFK.S04

theorem Vset_eq : points Vw = Vset := by
  ext z; exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

theorem Bx_readsV : Reads (points Vw) Bx := by rw [Vset_eq]; exact reads_V Bx_V

/-- Equal lengths of all paths give equal lengths of all pieces. -/
theorem len_sub {W : Set ℂ} {D D' : ℂ → ℂ → ℝ≥0∞} (h : ∀ q : InteriorPath W, length D q.1 0 1 = length D' q.1 0 1) (q : InteriorPath W)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : length D q.1 a b = length D' q.1 a b := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, a + t * (b - a) ∈ Icc (0 : ℝ) 1 := fun t ht => by
    constructor <;> nlinarith [ht.1, ht.2]
  let r : InteriorPath W := ⟨⟨piece q.1 a b, by unfold piece; exact q.1.continuous.comp (by fun_prop)⟩,
    fun t ht => q.2 _ (hmem t ht)⟩
  have h1 : length D r.1 0 1 = length D q.1 a b := length_piece _ _ hab
  have h2 : length D' r.1 0 1 = length D' q.1 a b := length_piece _ _ hab
  rw [← h1, ← h2, h r]

/-- The functional. -/
def tS (γ θ : ℝ) (g : Fld Vw) : ℝ≥0∞ := slabIn Bx γ θ (wP Vw (mWt γ) g) (boundaryInitial γ Jw g)

theorem aem_tS {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {g : Ω → Fld Vw} (hg : Measurable g)
    (H : LocGFF Vw (P.map g)) (γ θ : ℝ) : AEMeasurable (fun ω => tS γ θ (g ω)) P := by
  obtain ⟨h1, h2⟩ := wP_facts (w := mWt γ) Vw_conn ((mWt_cont γ).mono Vw_half) (fun _ _ => ENNReal.ofReal_ne_top) hg H
  refine aem_slabIn (fun x _ y _ => h1 x y) (h2.mono fun ω h => h.2) Bx_open Bx_readsV (fun a b => ?_) γ θ
  exact ((Measure.measurable_coe measurableSet_Ioo).comp ((P88.measurable_boundaryInitial γ Vw_flat).comp hg)).aemeasurable

theorem beta_half {γ θ : ℝ} (hγ : 0 < γ) : γ / 2 * alpha γ θ = θ * xi0 := by
  unfold alpha S06.beta; field_simp

/-- **A bounded change of the field.** -/
theorem tS_change {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → Fld Vw}
    (hX : Measurable X) (hY : Measurable Y) (LX : LocGFF Vw (P.map X)) (LY : LocGFF Vw (P.map Y)) (EY : LocGFFEdge Vw Jw (P.map Y))
    {f : Ω → ℂ → ℝ} (hf : ∀ᵐ ω ∂P, ContinuousOn (f ω) (points Vw ∪ onLine Jw) ∧ X ω = Y ω + regular Vw (f ω)) {S : Ω → ℝ}
    (hS : ∀ᵐ ω ∂P, ∀ z ∈ points Vw ∪ onLine Jw, |f ω z| ≤ S ω) {γ θ : ℝ} (hγ : γ ∈ Ioc 0 2) (hα : 0 ≤ alpha γ θ) :
    ∀ᵐ ω ∂P, tS γ θ (X ω) ≤ ENNReal.ofReal (Real.exp ((1 + θ) * xi0 * S ω)) * tS γ θ (Y ω) := by
  have hx : 0 ≤ xi0 := gamma0_spec.2.2.1.le
  have b1 := below_version Vw_conn (w := mWt γ) hY hX LY LX (hf.mono fun ω h => ⟨h.1.mono subset_union_left, h.2⟩) ((mWt_cont γ).mono Vw_half)
  filter_upwards [b1, ae_of_ae_map hY.aemeasurable (initial_ge hγ Vw_flat EY), hf, hS] with ω b1 b2 b3 b4
  have nz : ∀ a : ℝ, ENNReal.ofReal (Real.exp a) ≠ 0 := fun a => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have c1 : Below (points Vw) (ENNReal.ofReal (Real.exp (xi0 * S ω))) (wP Vw (mWt γ) (X ω)) (wP Vw (mWt γ) (Y ω)) :=
    b1 _ _ subset_rfl fun z hz => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (b4 z (Or.inl hz))) hx))
  have c2 : ∀ a b : ℝ, -1 ≤ a → a < b → b ≤ 2 → boundaryInitial γ Jw (Y ω) (Ioo a b) ≤
      ENNReal.ofReal (Real.exp (γ / 2 * S ω)) * boundaryInitial γ Jw (X ω) (Ioo a b) := fun a b _ _ _ => by
    have h := b2 (f ω) b3.1 (-S ω) (Ioo a b) measurableSet_Ioo fun x _ hx => (abs_le.1 (b4 x (Or.inr ⟨x, hx, rfl⟩))).1
    rw [← b3.2] at h
    refine le_trans (le_of_eq ?_) (mul_le_mul_right h _)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    simp
  have := slabIn_le hα c1 (nz _) ENNReal.ofReal_ne_top Bx_readsV (nz _) ENNReal.ofReal_ne_top c2
  refine this.trans (le_of_eq ?_)
  unfold tS
  congr 1
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  linear_combination S ω * beta_half (θ := θ) hγ.1

/-- Restriction of the class to a smaller half disk. -/
theorem edge_rest {U V : Window} (hVU : V ≤ U) {I J : Set ℝ} (hV : FlatEdge V I) (hIJ : I ⊆ J) {μ : Measure (Fld U)} (H : LocGFFEdge U J μ) :
    LocGFFEdge V I (μ.map (restrictField V)) := by
  refine S03S2.locGFFEdge_of fun x hx => ?_
  obtain ⟨ρ, hρ, h1⟩ := S03S2.edge_pt H (hIJ hx)
  obtain ⟨r, hr, h2⟩ := hV.2 x hx
  have hle : halfBallW x (min ρ r) ≤ V := fun z hz => by
    have : z ∈ points V ∩ Metric.ball (x : ℂ) r := h2 ▸ ⟨Metric.ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩
    exact this.1
  refine ⟨min ρ r, lt_min hρ hr, hle, ?_⟩
  have h3 := (h1 (min ρ r) (min_le_left _ _)).2
  rw [Measure.map_map (Lib.N2_3R.measurable_restrictField hle) (Lib.N2_3R.measurable_restrictField hVU)]
  convert h3 using 2
  funext k
  exact S03S2.rest_rest hle hVU k

/-- The pinned field in the small half disk. -/
theorem pinned_Vw : LocGFF Vw (pinnedLaw.map (restrictField Vw)) ∧ LocGFFEdge Vw Jw (pinnedLaw.map (restrictField Vw)) := by
  have hr := Lib.N2_3R.measurable_restrictField (U := (⊤ : Window)) (V := hWin) (fun _ _ => mem_univ _)
  have e : pinnedLaw.map (restrictField Vw) = (pinnedLaw.map (restrictField hWin)).map (restrictField Vw) := by
    rw [Measure.map_map (Lib.N2_3R.measurable_restrictField Vw_half) hr]
    congr 1
    funext h
    exact (S03S2.rest_rest Vw_half (fun _ _ => mem_univ _) h).symm
  rw [e]
  exact ⟨S03S2.loc_rest Vw_half pinned_loc, edge_rest Vw_half Vw_flat (subset_univ _) P128.pinned_edge⟩

/-- The functional is at most the majorant of the model. -/
theorem tS_model (hc : U4_3_critical_covariance) {γ θ : ℝ} (hγ : Subcritical γ ∨ γ = 2) (hα : 0 ≤ alpha γ θ) :
    ∀ᵐ h ∂pinnedLaw, tS γ θ (restrictField Vw h) ≤ slabIn Bx γ θ (modelProxy γ h) (modelBoundary γ h) := by
  have hP := P128.pinned_gauss.prob
  have hr := Lib.N2_3R.measurable_restrictField (U := (⊤ : Window)) (V := hWin) (fun _ _ => mem_univ _)
  have hr' := Lib.N2_3R.measurable_restrictField (U := (⊤ : Window)) (V := Vw) (fun _ _ => mem_univ _)
  have hP' : IsProbabilityMeasure (pinnedLaw.map (restrictField hWin)) :=
    (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance
  have hV := P124.localProxy_version
  have i1 := ae_of_ae_map hr.aemeasurable (hV.2.1 hWin _ pinned_loc half_connected)
  have i2 := ae_of_ae_map hr.aemeasurable (hV.2.2 hWin Vw Vw_half _ pinned_loc)
  have i3 := ae_of_ae_map hr'.aemeasurable (hV.2.1 Vw _ pinned_Vw.1 Vw_conn)
  have i4 := ae_of_ae_map hr.aemeasurable (edge_cov hγ hc P128.flat_univ inclCollar inclCollar_meas hP' P128.pinned_edge)
  filter_upwards [i1, i2, i3, i4] with h i1 i2 i3 i4
  have er : restrictField Vw (restrictField hWin h) = restrictField Vw h := S03S2.rest_rest Vw_half (fun _ _ => mem_univ _) h
  have c1 : Below (points Vw) 1 (wP Vw (mWt γ) (restrictField Vw h)) (modelProxy γ h) := fun q => by
    let q' : InteriorPath (points hWin) := ⟨q.1, fun t ht => Vw_half (q.2 t ht)⟩
    have e1 : length (modelProxy γ h) q.1 0 1 = weightedLength (localProxy hWin (restrictField hWin h)) (mWt γ) q.1 :=
      length_weighted i1 hWin.isOpen (mWt_cont γ) q'
    have e2 : length (wP Vw (mWt γ) (restrictField Vw h)) q.1 0 1 = weightedLength (localProxy Vw (restrictField Vw h)) (mWt γ) q.1 :=
      length_weighted i3 Vw.isOpen ((mWt_cont γ).mono Vw_half) q
    have e3 := weightedLength_len (w := mWt γ) (M := 1) (p := q.1) (D := localProxy Vw (restrictField Vw h)) (D' := localProxy hWin (restrictField hWin h))
      fun a b ha hab hb => by
        rw [one_mul]
        refine (len_sub (fun r => ?_) q ha hab hb).symm.le
        have := i2 r
        rwa [er] at this
    rw [e1, e2]; exact e3
  have c2 : ∀ a b : ℝ, -1 ≤ a → a < b → b ≤ 2 → modelBoundary γ h (Ioo a b) ≤ 1 * boundaryInitial γ Jw (restrictField Vw h) (Ioo a b) := by
    intro a b ha _ hb
    have := i4 (Ioo a b) (Ioo_subset_Ioo (by linarith) (by linarith)) measurableSet_Ioo
    rw [show inclCollar.map = id from rfl, S03S2.chg_incl γ Vw_half, er, show inclCollar.edge '' Ioo a b = Ioo a b from image_id _] at this
    rw [one_mul, this]; exact le_rfl
  have := slabIn_le hα c1 one_ne_zero ENNReal.one_ne_top Bx_readsV one_ne_zero ENNReal.one_ne_top c2
  rwa [ENNReal.one_rpow, one_mul, one_mul] at this

end CriticalFK.P129
