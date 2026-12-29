import CriticalFK.P1864All
import CriticalFK.P1902Stop

/-! P1978: **both labels occur on every side of every wall**, also on the side which contains the pole (`ae_bothSides`), and the passage of a property of
free fields to all sides of all walls (`ae_allSides`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1978
open S10 P202 P209 P214 P223

/-- **From free fields to all sides of all walls.** -/
theorem ae_allSides (h1 : U6_1a) (hb : U6_1b) (hh : U6_1h) {G : (V : Window) → ℝ → Fld V → Prop} {𝒱 : Window → Prop}
    (hdir : ∀ s, ∀ W : Wall, W.Valid → pole ∉ W.loop.trace → 𝒱 (sideWindow W s))
    (hm : MeasurableSet {y : Window × ℝ × PlaneField | G y.1 y.2.1 (restrictField y.1 y.2.2)})
    (hG : ∀ V, 𝒱 V → ∀ c, ∀ᵐ T ∂gffLaw V (fun _ => c), G V c T) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls false J) W → ∀ s, G (sideWindow W s) (W.datum s) (baseField J W s) := by
  have : Countable Side := Finite.to_countable
  let OK : AuxiliaryField → Wall → Prop := fun J W => ∀ s, G (sideWindow W s) (baseMean W s * heightGap) (baseField J W s)
  have h0 : ∀ᵐ x ∂P202.cam false, OK x.1.1 x.2 := by
    filter_upwards [ae_all_iff.2 fun s : Side => P223.ae_sides (G := G) (𝒱 := 𝒱) hb false s (hdir s) hm hG, P209.ae_no_pole h1 hb false]
      with x hx hp s
    show G _ (baseMean x.2 s * heightGap) _
    unfold baseMean
    rw [div_mul_cancel₀ _ P202.heightGap_pos'.ne']
    exact hx s hp
  have h1' : ∀ᵐ x ∂preliminaryLaw false, ∀ W, Occurs (walls false x.1) W → OK x.1 W := by
    filter_upwards [(P208.ae_wallCampbell_iff _ fun x : PalmSample => OK x.1.1 x.2).1 h0, (hh false).1.2.1] with x hx hs W hW s
    obtain ⟨V, hV, hVW⟩ := hs.2 W hW
    have h := hx V hV s
    have e := (P211.sideNode_same (J := x.1) hVW s).1
    have e2 : ∀ N M : HalfNode, N = M → G N.domain (N.mean * heightGap) N.field → G M.domain (M.mean * heightGap) M.field := by
      rintro N _ rfl h; exact h
    exact e2 _ _ e h
  have hK : IsMarkovKernel (wallKernel false) := (hb false).2.2.1
  rw [← (hb false).2.1.2] at h1'
  filter_upwards [Measure.ae_ae_of_ae_compProd h1'] with J hJ W hW s
  obtain ⟨S, hS⟩ := hJ.exists
  have h := hS W hW s
  unfold baseMean at h
  rwa [div_mul_cancel₀ _ P202.heightGap_pos'.ne'] at h

/-- Both labels are labels of cells. -/
def BothC (D : Window) (A : Layer) (d : ℝ) : Prop :=
  (∃ i, CellIndex D A i ∧ A.label i = d - 2 * heightGap) ∧ ∃ i, CellIndex D A i ∧ A.label i = d + 2 * heightGap

theorem bothC_iff {D : Window} {A : Layer} {d : ℝ} : BothC D A d ↔ P1864.BothM D A d := by
  have key : ∀ v, (∃ i, CellIndex D A i ∧ A.label i = v) ↔ ∃ z ∈ points D, z ∉ A.trace ∧ layerMean D A z = v := fun v => by
    constructor
    · rintro ⟨i, hi, e⟩
      have hz := P211.cell_nonempty hi
      have h2 := P202.cell_le _ _ _ hz
      change _ ∈ points (P202.offL _ _) at h2
      rw [P202.points_offL] at h2
      exact ⟨_, h2.1, h2.2, by rw [P202.layerMean_of_mem hz, e]⟩
    · rintro ⟨z, hz, ht, e⟩
      obtain ⟨i, hi⟩ := P202.exists_cell (V := D) (A := A) ⟨hz, ht⟩
      exact ⟨i, P202.index_of_mem hi, by rw [← e, P202.layerMean_of_mem hi]⟩
  exact and_congr (key _) (key _)

/-- The layer of a side. -/
abbrev two (D : Window) (d : ℝ) (T : Fld D) : Layer := twoValued D d (2 * heightGap) (2 * heightGap) T

theorem both_jordan (h6 : P6_1) {F : Window} (hF : IsJordanWindow F) (d : ℝ) : ∀ᵐ T ∂gffLaw F (fun _ => d), BothC F (two F d T) d := by
  obtain ⟨f, hf⟩ : ∃ f, JordanConformalMap f F := P214.exists_jordanMap hF
  have hg := heightGap_pos
  obtain ⟨m, rfl⟩ : ∃ m, d = m * heightGap := ⟨d / heightGap, by field_simp⟩
  have hU := P202.admissible_of_dirichlet (P212.isDirichlet_of_jordan hF)
  filter_upwards [P212.ae_pull (P212.conf hf) hU ((P1864.disk_full P201.U6_1a_new hf m).and (P1864.both_disk h6 m))] with T hT
  obtain ⟨a, b⟩ := hT
  have e : P212.pull (P212.conf_back hf) (P212.pull (P212.conf hf) T) = T := by
    refine P212.pull_pull (P212.conf_back hf) (P212.conf hf) (fun z hz => ?_) T
    exact P212.back_right hf z hz
  rw [e] at a
  refine bothC_iff.2 ?_
  have key : ∀ v, (∃ z ∈ points dWin, z ∉ (fullLayer dWin m (P212.pull (P212.conf hf) T)).trace ∧
      layerMean dWin (fullLayer dWin m (P212.pull (P212.conf hf) T)) z = v) →
      ∃ z ∈ points F, z ∉ (two F (m * heightGap) T).trace ∧ layerMean F (two F (m * heightGap) T) z = v := by
    rintro v ⟨z, hz, ht, hv⟩
    have hz' : z ∈ IGBlueprint.D := by rwa [P212.pD] at hz
    obtain ⟨a1, a2⟩ := a z hz'
    exact ⟨f z, (P212.conf hf).2.mapsTo hz, fun h => ht (a1.2 h), a2.symm.trans hv⟩
  exact ⟨key _ b.1, key _ b.2⟩

theorem both_image (h6 : P6_1) {w : ℂ} {F : Window} (hF : IsJordanWindow F) (h0 : (0 : ℂ) ∈ points F) (d : ℝ) :
    ∀ᵐ T ∂gffLaw (dn w F) (fun _ => d), BothC (dn w F) (two (dn w F) d T) d := by
  have hg := heightGap_pos
  have h1 : U6_1a := P201.U6_1a_new
  have hd := (dirichlet_of_jordan hF).1
  have hU := P202.admissible_of_dirichlet hd
  have := P202.isProbability_gff hU d
  let _ : StandardBorelSpace (Fld F) := LQGMetric.standardBorelSpace_distOn _
  let _ : StandardBorelSpace (Fld (dn w F)) := LQGMetric.standardBorelSpace_distOn _
  have hne : Nonempty (Fld F) := ⟨0⟩
  rw [← Ph_law hU d]
  refine P202.ae_map_of (measurable_Ph F) ?_
  filter_upwards [both_jordan h6 hF d, two_push (w := w) h1 hd hF.2 (Or.inl h0) (m := d) (a := 2 * heightGap) (b := 2 * heightGap)
    (by linarith) (by linarith) (by linarith)] with T a b
  have key : ∀ v, (∃ i, CellIndex F (two F d T) i ∧ (two F d T).label i = v) →
      ∃ i, CellIndex (dn w F) (two (dn w F) d (Ph w F T)) i ∧ (two (dn w F) d (Ph w F T)).label i = v := by
    rintro v ⟨j, hj, e⟩
    obtain ⟨i, i1, -, i3⟩ := P231.cell_fwd b.2.1 b.2.2 hj
    exact ⟨i, i1, i3.trans e⟩
  exact ⟨key _ a.1, key _ a.2⟩

/-- The windows which are sides. -/
def SideW (V : Window) : Prop := IsJordanWindow V ∨ ∃ w F, IsJordanWindow F ∧ (0 : ℂ) ∈ points F ∧ V = dn w F

theorem sideW_of (s : Side) (W : Wall) (hW : W.Valid) (hp : pole ∉ W.loop.trace) : SideW (sideWindow W s) := by
  by_cases hs : pole ∈ W.side s
  · have h2 := P220.opp_sides hW s
    obtain ⟨x, hx⟩ := h2.symm.connA.nonempty
    obtain ⟨w, hw⟩ : ∃ w : ℂ, pt w ∈ W.side (P220.opp s) := by
      induction x using OnePoint.rec with
      | infty => exact absurd hs fun h => h2.disj.le_bot ⟨h, hx⟩
      | coe w => exact ⟨w, hx⟩
    have hw2 : pt w ∉ closure (W.side s) := fun h => (h2.disj.closure_left (P209.side_open hW _)).le_bot ⟨h, hw⟩
    obtain ⟨F, hF, h0, e⟩ := side_image hW hs hw2
    exact .inr ⟨w, F, hF, h0, e⟩
  · exact .inl (P220.disk_jordan hW hp hs)

/-- **Both labels occur on every side of every wall.** -/
theorem ae_bothSides (h6 : P6_1) : ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls false J) W → ∀ s, P1864.BothM (sideWindow W s) (lyr J W s) (W.datum s) := by
  have h1 : U6_1a := P201.U6_1a_new
  refine (ae_allSides h1 h6.1 h6.2.1 (G := fun V d T => BothC V (two V d T) d) (𝒱 := SideW) sideW_of ?_ ?_).mono fun J h W hW s => ?_
  · have h2 := P357.meas_both (X := Window × ℝ × PlaneField) h1 measurable_fst measurable_snd.fst measurable_snd.snd
    convert h2 using 1
    ext y
    show BothC _ _ _ ↔ P357.BothL _ _ _
    unfold P357.BothL
    rw [P357.first_eq]
    rfl
  · rintro V (hV | ⟨w, F, hF, h0, rfl⟩) d
    · exact both_jordan h6 hV d
    · exact both_image h6 hF h0 d
  · exact bothC_iff.1 (h W hW s)

end CriticalFK.P1978
#print axioms CriticalFK.P1978.ae_bothSides
