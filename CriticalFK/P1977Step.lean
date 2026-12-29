import CriticalFK.P1977Cell
import CriticalFK.P212Contact

/-! P1977, part 4: **one layer in one cell.** C is a Jordan window in the disk whose rim does not meet the pole. A free field in C and its image under the chart q have
corresponding half-layers (`cell_step`): both are read in the disk, by a chart φ of C and by the chart `q ∘ φ` of the image. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open MoT hiding Q
open scoped ENNReal Classical
namespace CriticalFK.P1977
open S10 S11 P223 P227

/-! ### The chart of the image -/

section
variable {q : QuantumChart} {D C : Window} {φ : ℂ → ℂ} (hφ : JordanConformalMap φ C)

/-- The chart q after φ. -/
def after (q : QuantumChart) (hφ : JordanConformalMap φ C) : QuantumChart :=
  ⟨q.disk, ⟨fun z => q.embed (φ z), q.continuous_embed.comp (continuousOn_iff_continuous_domRestrict.1 (by
    have := hφ.2.2.2.2.1; rwa [P212.closure_D] at this))⟩⟩

theorem after_embed {z : ℂ} (hz : z ∈ closure IGBlueprint.D) : (after q hφ).embed z = q.embed (φ z) := by
  rw [P212.closure_D] at hz
  show q.embed (φ (closedRetraction z)) = _
  rw [closedRetraction_of_mem ⟨z, hz⟩]

theorem after_coord {z : ℂ} (hz : z ∈ closure IGBlueprint.D) : (after q hφ).coord z = q.coord (φ z) := by
  unfold QuantumChart.coord; rw [after_embed hφ hz]

theorem after_off {z : ℂ} (hC : C ≤ dWin) : z ∈ points (offPole (after q hφ)) ↔ z ∈ IGBlueprint.D ∧ φ z ∈ points (offPole q) := by
  rw [points_offPole, poles_closed, points_offPole, poles_closed]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : (after q hφ).embed z ≠ pole := h2
    rw [after_embed hφ (subset_closure h1)] at h3
    exact ⟨h1, mem_dWin.1 (hC (hφ.2.2.2.1.mapsTo h1)), h3⟩
  · rintro ⟨h1, -, h2⟩
    refine ⟨h1, ?_⟩
    show (after q hφ).embed z ≠ pole
    rw [after_embed hφ (subset_closure h1)]; exact h2

theorem closure_in (hC : C ≤ dWin) : closure (points C) ⊆ closure IGBlueprint.D := closure_mono fun _ hz => mem_dWin.1 (hC hz)

theorem region_open (h : Fits q D) (hC : C ≤ dWin) : IsOpen (q.embed '' points C) := by
  obtain ⟨⟨R, -, hu⟩, -⟩ := id h
  have e : q.embed '' points C = q.embed '' IGBlueprint.D ∩ q.inverse ⁻¹' points C := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzD := mem_dWin.1 (hC hz)
      exact ⟨⟨z, hzD, rfl⟩, by show q.inverse (q.embed z) ∈ points C; rw [q.inverse_embed h.2 (subset_closure hzD)]; exact hz⟩
    · rintro ⟨⟨z, hz, rfl⟩, h2⟩
      have h2 : q.inverse (q.embed z) ∈ points C := h2
      rw [q.inverse_embed h.2 (subset_closure hz)] at h2
      exact ⟨z, h2, rfl⟩
  rw [e]
  refine (h.inverse_cont.mono (image_mono subset_closure)).isOpen_inter_preimage ?_ C.isOpen
  rw [embed_image hu]; exact hu.2.1.1

theorem after_tame (h : Tame q D) (hC : C ≤ dWin) (hp : ∀ z ∈ frontier (points C), q.embed z ≠ pole) : Tame (after q hφ) (img q C) := by
  have hm : ∀ {z}, z ∈ IGBlueprint.D → φ z ∈ points C := fun hz => hφ.2.2.2.1.mapsTo hz
  have hcl : ∀ {z}, z ∈ closure IGBlueprint.D → φ z ∈ closure IGBlueprint.D := fun {z} hz =>
    closure_in hC (by rw [← P212.image_closure hφ]; exact ⟨z, hz, rfl⟩)
  have hconn : IsConnected (points C) := by
    rw [← hφ.2.2.2.1.image_eq]
    exact ((convex_ball (0 : ℂ) 1).isConnected ⟨0, Metric.mem_ball_self one_pos⟩).image _ hφ.2.1.continuousOn
  refine ⟨⟨⟨q.embed '' points C, ?_, S10.round_isJordanWindow.1.choose_spec.1.1.1, ⟨region_open h.fits hC, hconn.image _ q.continuous_embed.continuousOn⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · rw [image_eq hC, points_img h.fits]
  · rintro _ ⟨z, hz, rfl⟩
    show (after q hφ).embed z ∈ _
    rw [after_embed hφ (subset_closure hz)]; exact ⟨_, hm hz, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
    change (after q hφ).embed z = (after q hφ).embed w at e
    rw [after_embed hφ (subset_closure hz), after_embed hφ (subset_closure hw)] at e
    rw [hφ.2.2.2.1.injOn hz hw (h.fits.2 (hcl (subset_closure hz)) (hcl (subset_closure hw)) e)]
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hφ.2.2.2.1.surjOn hy
    exact ⟨pt z, ⟨z, hz, rfl⟩, after_embed hφ (subset_closure hz)⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    have he : 𝓝 (pt z) = map pt (𝓝 z) := (OnePoint.isOpenEmbedding_coe.map_nhds_eq z).symm
    unfold ContinuousAt
    rw [he, tendsto_map'_iff]
    exact (after q hφ).continuous_embed.tendsto z
  · intro z hz hne
    have hzD : z ∈ IGBlueprint.D := by obtain ⟨x, hx, e⟩ := hz; exact OnePoint.coe_injective e ▸ hx
    have hne : (after q hφ).embed z ≠ pole := hne
    rw [after_embed hφ (subset_closure hzD)] at hne
    have h1 : DifferentiableAt ℂ φ z := hφ.2.1.differentiableAt (Metric.isOpen_ball.mem_nhds hzD)
    have h2 := (h.fits.coord_diff (mem_dWin.1 (hC (hm hzD))) hne).comp z h1
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hzD] with u hu
    exact after_coord hφ (subset_closure hu)
  · intro z hz w hw e
    rw [after_embed hφ hz, after_embed hφ hw] at e
    exact hφ.2.2.2.2.2 hz hw (h.fits.2 (hcl hz) (hcl hw) e)
  · intro z hz
    have hz1 : z ∈ closure IGBlueprint.D := mem_cB.2 hz.le
    rw [after_embed hφ hz1]
    exact hp _ (by rw [← P212.image_circle hφ]; exact ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩)
  · rintro ⟨z, hz, e⟩
    rw [after_embed hφ (subset_closure hz)] at e
    obtain ⟨w, hw⟩ := h.out ⟨_, mem_dWin.1 (hC (hm hz)), e⟩
    refine ⟨w, ?_⟩
    rintro ⟨u, hu, e2⟩
    rw [after_embed hφ hu] at e2
    exact hw ⟨_, hcl hu, e2⟩
end

/-! ### Fields -/

/-- The mean of a shifted layer. -/
theorem mean_add {V : Window} {A B : Layer} {s : ℝ} (h : B.trace = A.trace) (hl : ∀ n, CellIndex V A n → B.label n = A.label n + s) {z : ℂ}
    (hz : z ∈ points (P201.off V A)) : layerMean V B z = layerMean V A z + s := by
  obtain ⟨n, hn⟩ := P202.exists_cell (V := V) (A := A) hz
  have hi := P202.index_of_mem hn
  rw [P202.layerMean_of_mem hn, ← hl n hi]
  rw [← (cell_congr h n).2] at hn
  exact P202.layerMean_of_mem hn

theorem dirichlet_disk : IsDirichletDomain dWin := disk_dirichlet

/-- **One layer in one cell.** -/
theorem cell_step (h1 : U6_1a) {q : QuantumChart} {D C : Window} (h : Tame q D) (hJ : IsJordanWindow C) (hC : C ≤ dWin)
    (hp : ∀ z ∈ frontier (points C), q.embed z ≠ pole) (d m : ℝ) :
    ∀ᵐ k ∂gffLaw C (fun _ => d * heightGap), ∀ S : Fld (img q C),
      restrictField (C ⊓ offPole q) (shift k (m * heightGap)) = chg 0 (C ⊓ offPole q) q.coord S →
        Rel q C (img q C) (halfLayer C d k) (halfLayer (img q C) (d + m) S) (m * heightGap) := by
  obtain ⟨φ, hφ⟩ := P214.exists_jordanMap hJ
  have hT := after_tame hφ h hC hp
  have hA := P202.admissible_of_dirichlet (P212.isDirichlet_of_jordan hJ)
  have a1 := chart_half h1 hT (d + m)
  rw [show (d + m) * heightGap = d * heightGap + m * heightGap by ring, ← P211.gff_up P214.adm_disk] at a1
  have a2 := ae_of_ae_map (P211.meas_shift _).aemeasurable a1
  have a3 := P212.ae_pull (P212.conf hφ) hA (a2.and ((disk_half h1 hφ d).and (shift_half h1 disk_dirichlet d m)))
  filter_upwards [a3] with k hk S hS
  obtain ⟨b1, b2, b3, b4⟩ := hk
  rw [P212.pull_pull (P212.conf_back hφ) (P212.conf hφ) (P212.back_right hφ)] at b2
  set k' := P212.pull (P212.conf hφ) k with hk'
  set q' := after q hφ with hq'
  have hle : offPole q' ≤ dWin := fun z hz => mem_dWin.2 (off_D hz)
  have hmap : MapsTo φ (points (offPole q')) (points (C ⊓ offPole q)) := fun z hz => by
    obtain ⟨c1, c2⟩ := (after_off hφ hC).1 hz
    exact ⟨hφ.2.2.2.1.mapsTo c1, c2⟩
  have cφ : Conf φ dWin C := bij_conf (P212.conf hφ)
  have cP : Conf φ (offPole q') (C ⊓ offPole q) := ⟨cφ.diff.mono hle, cφ.inj.mono hle, hmap⟩
  have cq : Conf q.coord (C ⊓ offPole q) (img q C) :=
    ⟨(P231.coord_into h.fits).diff.mono inter_subset_right, (P231.coord_into h.fits).inj.mono inter_subset_right, fun z hz => (img_iff h.fits hz.2).2 hz.1⟩
  have hs : Seen q' S (shift k' (m * heightGap)) := by
    unfold Seen
    rw [hk', pull_chg, ← P65.chg_shift 0 cφ, S03S2.rest_chg 0 cφ hle, ← S03S2.chg_rest 0 cP inf_le_left, hS, chg_comp 0 cq cP]
    exact S03S2.chg_congr' 0 (fun z hz => (after_coord hφ (subset_closure (off_D hz))).symm) _
  have b5 := b1 S hs
  have key : ∀ w ∈ points (offPole q), w ∈ points C → ∃ z ∈ IGBlueprint.D, φ z = w ∧ z ∈ points (offPole q') ∧ q'.coord z = q.coord w := fun w hw hwC => by
    obtain ⟨z, hz, rfl⟩ := hφ.2.2.2.1.surjOn hwC
    exact ⟨z, hz, rfl, (after_off hφ hC).2 ⟨hz, hw⟩, after_coord hφ (subset_closure hz)⟩
  have hzd : ∀ {z}, z ∈ IGBlueprint.D → z ∈ points dWin := fun hz => mem_dWin.2 hz
  constructor
  · intro w hw
    constructor
    · rintro ⟨hwC, hwA⟩
      obtain ⟨z, hz, rfl, hzo, e⟩ := key w hw hwC
      refine ⟨(img_iff h.fits hw).2 hwC, fun h2 => hwA ?_⟩
      rw [← e] at h2
      have h3 := (b5 z hzo).1.2 h2
      rw [b3] at h3
      exact (b2 z hz).1.1 h3
    · rintro ⟨h2, h3⟩
      have hwC := (img_iff h.fits hw).1 h2
      obtain ⟨z, hz, rfl, hzo, e⟩ := key w hw hwC
      refine ⟨hwC, fun h4 => h3 ?_⟩
      have h5 := (b2 z hz).1.2 h4
      rw [← b3] at h5
      rw [← e]; exact (b5 z hzo).1.1 h5
  · rintro w hw ⟨hwC, hwA⟩
    obtain ⟨z, hz, rfl, hzo, e⟩ := key w hw hwC
    have h2 : z ∉ (halfLayer dWin d k').trace := fun h3 => hwA ((b2 z hz).1.1 h3)
    rw [← e, ← (b5 z hzo).2, mean_add b3 b4 ⟨hzd hz, h2⟩, (b2 z hz).2]

end CriticalFK.P1977
