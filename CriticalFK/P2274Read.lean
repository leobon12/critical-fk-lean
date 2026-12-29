import CriticalFK.P2028Defs
import CriticalFK.P2042Pair
import CriticalFK.P1897Chart

/-! P2274, part 1: **the length of a piece and of its image** (`mass_moved`). Two charts of one region differ by an automorphism A of the disk; where the rim points off a closed set K are read in U the two
fields differ by A and a constant τ (`local_eq`). A piece whose frontier misses K has K inside a compact part, so in a collar both fields agree and `LocalLengths` applies. Deterministic. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2274
open S11 P223 MoT S05
open S04 (DiskAut autMap)
open P231 (ChartsVia coord_into pulls_off coord_via aut_off)
open P112 (Cht)
open P2028 (collar LocalLengths)

variable {q q' : QuantumChart} {D : Window}

/-- **Two readings, where the fields agree.** -/
theorem local_eq (h : Fits q D) (h' : Fits q' D) {A : DiskAut} (hA : ChartsVia A q.embed q'.embed) (γ : ℝ) {L L' : PlaneField} {k k' : Fld dWin}
    (hp : q.Pulls (Q γ) L k) (hp' : q'.Pulls (Q γ) L' k') {U W : Window} (e : restrictField U L' = restrictField U L) (hW : W ≤ dWin)
    (hU : ∀ v ∈ points W, q'.embed v ∈ onSphere U) : restrictField W k' = restrictField W (chg γ dWin (autMap A) k) := by
  have hin : ∀ v ∈ points W, v ∈ IGBlueprint.D := fun v hv => mem_D.2 (P88.mem_disk.1 (hW hv))
  have hWo : W ≤ offPole q' := fun v hv => by
    show v ∈ points (offPole q')
    rw [points_offPole, poles_closed]
    exact ⟨hin v hv, P223.ne_pole (hU v hv)⟩
  have hle : ∀ q : QuantumChart, offPole q ≤ dWin := fun q z hz => by
    have hz : z ∈ points (offPole q) := hz
    rw [points_offPole] at hz; exact P88.mem_disk.2 (mem_D.1 hz.1)
  have hc := coord_into h
  have hc' := coord_into h'
  have r1 : ∀ {V V' V'' : Window} (_ : V ≤ V') {f : ℂ → ℂ}, Conf f V' V'' → Conf f V V'' := fun h _ hf => ⟨hf.diff.mono h, hf.inj.mono h, hf.maps.mono_left h⟩
  have ho := r1 hWo (aut_off hA)
  have cU : Conf q'.coord W U := ⟨(r1 hWo hc').diff, (r1 hWo hc').inj, fun z hz => (P223.coord_eq (hU z hz)).2⟩
  have e1 : restrictField W k' = chg γ W q'.coord (restrictField U L') := by
    rw [← Lib.N21_2.restrictField_trans hWo (hle q') k', pulls_off h' γ le_top hp', S03S2.rest_chg γ hc' hWo, S03S2.chg_rest γ (r1 hWo hc') le_top,
      S03S2.chg_rest γ cU le_top]
  have ec : EqOn (q.coord ∘ autMap A) q'.coord (points W) := fun z hz => (coord_via hA (mem_D.1 (hin z hz)).le).symm
  rw [e1, S03S2.rest_chg γ (P88.conf_aut A) hW, ← S03S2.chg_rest γ ho (hle q), pulls_off h γ le_top hp, MoT.chg_comp γ hc ho,
    S03S2.chg_congr' γ ec, S03S2.chg_rest γ (r1 hWo hc') le_top, e, S03S2.chg_rest γ cU le_top]

theorem mem_collar {b : ℝ} {z : ℂ} : z ∈ points (collar b) ↔ b < ‖z‖ ∧ ‖z‖ < 1 := Iff.rfl

theorem collar_le (b : ℝ) : collar b ≤ dWin := fun _ hz => P88.mem_disk.2 hz.2

/-- A compact set of the open disk stays away from a collar. -/
theorem exists_collar {K : Set ℂ} (hK : IsClosed K) (h1 : ∀ z ∈ K, ‖z‖ ≠ 1) : ∃ b < 1, ∀ z, b < ‖z‖ → ‖z‖ < 1 → z ∉ K := by
  have c : IsCompact (K ∩ Metric.closedBall 0 1) := (isCompact_closedBall (0 : ℂ) 1).inter_left hK
  rcases (K ∩ Metric.closedBall 0 1).eq_empty_or_nonempty with e | hne
  · exact ⟨0, one_pos, fun z _ h2 h3 => (eq_empty_iff_forall_notMem.1 e z) ⟨h3, mem_closedBall_zero_iff.2 h2.le⟩⟩
  · obtain ⟨w, hw, hm⟩ := c.exists_isMaxOn hne continuous_norm.continuousOn
    exact ⟨‖w‖, lt_of_le_of_ne (mem_closedBall_zero_iff.1 hw.2) (h1 w hw.1), fun z hz h2 h3 =>
      absurd (hm ⟨h3, mem_closedBall_zero_iff.2 h2.le⟩) (not_le.2 hz)⟩

/-- **The total length of a region and of its image.** V, V' are one region in two charts q, q'; its frontier misses the closed set K, and off K and the pole the fields differ by τ. -/
theorem mass_moved (h : Fits q D) (h' : Fits q' D) {A : DiskAut} (hA : ChartsVia A q.embed q'.embed) {L L' : PlaneField} {d d' : S04.DiskState} {τ : ℝ}
    (hp : q.Pulls (Q 2) L (shift (unitField 2 d) τ)) (hp' : q'.Pulls (Q 2) L' (unitField 2 d')) {U : Window} (e : restrictField U L' = restrictField U L)
    {K : Set Sph} (hK : IsClosed K) (hU : ∀ p, p ≠ pole → p ∉ K → p ∈ onSphere U) {V V' : Set ℂ} {χ χ' : ℂ → ℂ} (c : Cht V χ) (c' : Cht V' χ')
    (hV : V ⊆ IGBlueprint.D) (hV' : V' ⊆ IGBlueprint.D) (eV : autMap A '' V' = V) (hF : Disjoint (frontier (q'.embed '' V')) K)
    {𝒢 : Set S04.DiskState} (l : LocalLengths 𝒢) (g : pulledDisk 2 d χ ∈ 𝒢) (g' : pulledDisk 2 d' χ' ∈ 𝒢) :
    ((pulledDisk 2 d' χ').2.2 : Measure ℂ) univ = ENNReal.ofReal (Real.exp τ) * ((pulledDisk 2 d χ).2.2 : Measure ℂ) univ := by
  have fc : Conf χ dWin dWin := P100.Cht.conf c hV
  have fc' : Conf χ' dWin dWin := P100.Cht.conf c' hV'
  have fA := P88.conf_aut A
  have E := P229.fits_emb h'
  have pb : points dWin = Metric.ball (0 : ℂ) 1 := P100.ball_eq
  -- the two charts
  have k1 : IsComponentChart V χ := ⟨by rw [P104.ball_eq, ← pb]; exact fc.diff, by rw [P104.ball_eq]; exact c.bij⟩
  have k2 : IsComponentChart V (autMap A ∘ χ') := by
    refine ⟨by rw [P104.ball_eq, ← pb]; exact (fA.comp fc').diff, ?_⟩
    rw [P104.ball_eq, ← eV]
    refine BijOn.comp (InjOn.bijOn_image fun z hz w hw k => ?_) c'.bij
    exact P100.aut_inj A (mem_D.1 (hV' hz)).le (mem_D.1 (hV' hw)).le k
  obtain ⟨θ, hθ⟩ := P229.comp_aut k1 k2
  -- the collar
  have cr : ContinuousOn (fun z => q'.embed (χ' z)) (Metric.closedBall 0 1) := q'.continuous_embed.comp_continuousOn c'.cont
  obtain ⟨b, b1, b2⟩ := exists_collar (K := Metric.closedBall (0 : ℂ) 1 ∩ (fun z => q'.embed (χ' z)) ⁻¹' K) (cr.preimage_isClosed_of_isClosed Metric.isClosed_closedBall hK) (by
    rintro z ⟨-, hz⟩ h1
    refine disjoint_left.1 hF ⟨image_closure_subset_closure_image q'.continuous_embed (mem_image_of_mem _ (c'.bdry h1)), fun h2 => ?_⟩ hz
    obtain ⟨w, hw, e⟩ := interior_subset h2
    have := E.inj (mem_closedBall_zero_iff.2 (mem_D.1 (hV' hw)).le) (mem_closedBall_zero_iff.2 (P100.Cht.closed c' hV' h1.le)) e
    exact c'.off h1 (this ▸ hw))
  -- off the pole
  have hin : ∀ z : ℂ, ‖z‖ < 1 → χ' z ∈ V' := fun z hz => c'.bij.mapsTo (mem_ball_zero_iff.2 hz)
  obtain ⟨b', b1', b2'⟩ : ∃ b' < 1, ∀ z, b' < ‖z‖ → ‖z‖ < 1 → q'.embed (χ' z) ≠ pole := by
    by_cases hz : ∃ z, ‖z‖ < 1 ∧ q'.embed (χ' z) = pole
    · obtain ⟨z, z1, z2⟩ := hz
      refine ⟨‖z‖, z1, fun w hw hw1 k => ?_⟩
      have := E.inj (mem_closedBall_zero_iff.2 (mem_D.1 (hV' (hin w hw1))).le) (mem_closedBall_zero_iff.2 (mem_D.1 (hV' (hin z z1))).le) (k.trans z2.symm)
      rw [c'.bij.injOn (mem_ball_zero_iff.2 hw1) (mem_ball_zero_iff.2 z1) this] at hw
      exact lt_irrefl _ hw
    · exact ⟨0, one_pos, fun w _ hw k => hz ⟨w, hw, k⟩⟩
  refine l _ g _ g' θ τ (max b b') (max_lt b1 b1') ?_
  -- the window in the disk
  let C := collar (max b b')
  have hC : C ≤ dWin := collar_le _
  let W : Window := ⟨(dWin : Set ℂ) ∩ q'.embed ⁻¹' onSphere U, dWin.isOpen.inter ((P202.isOpen_onSphere U).preimage q'.continuous_embed)⟩
  have hW : W ≤ dWin := fun v hv => hv.1
  have cC : Conf χ' C W := ⟨fc'.diff.mono hC, fc'.inj.mono hC, fun z hz => by
    have h1 : max b b' < ‖z‖ ∧ ‖z‖ < 1 := hz
    refine ⟨fc'.maps (hC hz), hU _ (b2' z ((le_max_right _ _).trans_lt h1.1) h1.2) fun k => b2 z ((le_max_left _ _).trans_lt h1.1) h1.2 ⟨mem_closedBall_zero_iff.2 h1.2.le, k⟩⟩⟩
  have key := local_eq h h' hA 2 hp hp' e hW fun v hv => hv.2
  have eθ : EqOn (autMap A ∘ χ') (χ ∘ autMap θ) (points C) := fun z hz => (hθ z (mem_ball_zero_iff.2 (show ‖z‖ < 1 from (mem_collar.1 hz).2))).symm
  have cA : Conf (autMap A ∘ χ') C dWin := ⟨(fA.comp fc').diff.mono hC, (fA.comp fc').inj.mono hC, (fA.comp fc').maps.mono_left hC⟩
  have fθ := P88.conf_aut θ
  show restrictField C _ = restrictField C _
  rw [P104.unit_pulled 2 d' fc', P104.unit_pulled 2 d fc, S03S2.rest_chg 2 fc' hC, ← S03S2.chg_rest 2 cC hW, key, S03S2.chg_rest 2 cC hW, MoT.chg_comp 2 fA ⟨fc'.diff.mono hC, fc'.inj.mono hC, fc'.maps.mono_left hC⟩,
    S03S2.chg_congr' 2 eθ, ← MoT.S08J.chg_shift fθ, ← MoT.S08J.chg_shift fc, MoT.chg_comp 2 fc fθ, S03S2.rest_chg 2 (fc.comp fθ) hC]

end CriticalFK.P2274
#print axioms CriticalFK.P2274.mass_moved
