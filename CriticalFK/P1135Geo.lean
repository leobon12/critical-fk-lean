import CriticalFK.S10DefsField
import CriticalFK.P25Std
import CriticalFK.P201Window
import IGBlueprint.Lib.N7_3ActiveStep
import IGBlueprint.Lib.N14_1PocketUnique
import IGBlueprint.Lib.N14_4Pocket

/-! P1135: the two sides of the ordinary level line from `0` to `∞`, as Borel random windows. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib
open MoT.S13S2 (slot measurable_dom)
open CriticalFK.S10 (heightGap)
open scoped Classical
namespace CriticalFK.P1135
open P25

theorem r0 : (-2 : ℝ) < 0 := by norm_num

/-- The union of the pockets on the side `t`. -/
def dm (t : Side) (c : Curve) : Window :=
  ⟨⋃ i, ⋃ _ : c ∈ oks 0 0 (t, i), V (kd 0 0 (t, i) c),
    isOpen_iUnion fun i => isOpen_iUnion fun _ => (kd_gd (t, i) c).V_open⟩

theorem mem_dm {t : Side} {c : Curve} {z : ℂ} :
    z ∈ points (dm t c) ↔ ∃ i, c ∈ oks 0 0 (t, i) ∧ z ∈ V (kd 0 0 (t, i) c) := by
  show z ∈ ⋃ i, ⋃ _ : c ∈ oks 0 0 (t, i), V (kd 0 0 (t, i) c) ↔ _
  simp only [mem_iUnion, exists_prop]

theorem dm_sub (t : Side) (c : Curve) : points (dm t c) ⊆ H := fun z hz => by
  obtain ⟨i, -, h⟩ := mem_dm.1 hz
  exact (kd_gd (t, i) c).V_sub h

theorem dm_le (t : Side) (c : Curve) : dm t c ≤ hWin := dm_sub t c

theorem dm_disj (c : Curve) : Disjoint (points (dm .right c)) (points (dm .left c)) :=
  disjoint_left.2 fun z h1 h2 => by
    obtain ⟨i, hi, hz⟩ := mem_dm.1 h1
    obtain ⟨j, hj, hz'⟩ := mem_dm.1 h2
    exact disjoint_left.1 (kd_disj (i := (Side.right, i)) (j := (Side.left, j)) (by simp) hi hj) hz hz'

theorem dm_union (c : Curve) : points (dm .right c) ∪ points (dm .left c) =
    ⋃ i, ⋃ _ : c ∈ oks 0 0 i, V (kd 0 0 i c) := by
  ext z
  rw [mem_union, mem_dm, mem_dm]
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro (⟨i, h⟩ | ⟨i, h⟩) <;> exact ⟨_, h⟩
  · rintro ⟨⟨_ | _, i⟩, h⟩
    · exact Or.inr ⟨i, h⟩
    · exact Or.inl ⟨i, h⟩

/-- A ball in a side lies in one of its pockets. -/
theorem ball_dm {t : Side} {c : Curve} (n : ℕ) :
    (P201.bl n : Set ℂ) ⊆ points (dm t c) ↔
      ∃ i, c ∈ oks 0 0 (t, i) ∧ (P201.bl n : Set ℂ) ⊆ points (pk 0 0 t i c).dom := by
  constructor
  · intro h
    obtain ⟨i, hi, hz⟩ := mem_dm.1 (h (P201.ctr_mem n))
    refine ⟨i, hi, ?_⟩
    rw [← V_kd (i := (t, i)) hi]
    set R : Set ℂ := ⋃ j, ⋃ _ : c ∈ oks 0 0 (t, j) ∧ j ≠ i, V (kd 0 0 (t, j) c) with hR
    have hRo : IsOpen R := isOpen_iUnion fun j => isOpen_iUnion fun _ => (kd_gd (t, j) c).V_open
    refine (P201.bl_conn n).subset_left_of_subset_union (kd_gd (t, i) c).V_open hRo ?_ ?_
      ⟨_, P201.ctr_mem n, hz⟩
    · refine disjoint_left.2 fun z h1 h2 => ?_
      simp only [hR, mem_iUnion] at h2
      obtain ⟨j, ⟨hj, hne⟩, h2⟩ := h2
      exact disjoint_left.1 (kd_disj (i := (t, i)) (j := (t, j))
        (fun e => hne (congrArg Prod.snd e).symm) hi hj) h1 h2
    · intro z hz
      obtain ⟨j, hj, h2⟩ := mem_dm.1 (h hz)
      by_cases e : j = i
      · subst e; exact Or.inl h2
      · exact Or.inr (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨⟨hj, e⟩, h2⟩⟩)
  · rintro ⟨i, hi, h⟩ z hz
    refine mem_dm.2 ⟨i, hi, ?_⟩
    rw [V_kd (i := (t, i)) hi]; exact h hz

theorem measurable_dm (t : Side) : Measurable (dm t) := by
  refine P201.meas_win_iff fun n => ?_
  have e : {c | (P201.bl n : Set ℂ) ⊆ points (dm t c)} =
      ⋃ i, oks 0 0 (t, i) ∩ {c | (P201.bl n : Set ℂ) ⊆ points (pk 0 0 t i c).dom} := by
    ext c
    simp only [mem_ofPred_eq, ball_dm, mem_iUnion, mem_inter_iff]
  rw [e]
  exact MeasurableSet.iUnion fun i => (oks_meas r0 r0 (t, i)).inter
    ((measurable_dom.comp ((pk_spec r0 r0 t).1 i)) (P201.meas_sub (P201.bl n).isOpen))

/-- The ordinary line does not touch the right ray. -/
theorem ae_off : ∀ᵐ c ∂ln 0 0, Disjoint c.realTrace Side.right.ray := by
  have hL := N7_1.legal_adj r0 r0
  have hw : N7_3Base.PassWordOK 4 .left (Word.adjacent 0 0) := by
    refine ⟨hL.1, fun r hr => ?_⟩
    show avoid 4 ≤ (Word.adjacent 0 0).cum .right r
    rw [N7_1.cum_adj_right 0 0 hr]
    norm_num [avoid]
  filter_upwards [N7_3ActiveStep.ae_disjoint_opp_ray_of_passWordOK ord4 hw (N5_2.ready_of_legal hL)]
    with c hc
  refine disjoint_left.2 fun x hx hr => disjoint_left.1 hc hx ?_
  exact ⟨x, hr, rfl⟩

/-- **The right side is one pocket**, based at the whole ray. -/
theorem ae_side : ∀ᵐ c ∂ln 0 0, ∃ p : Pocket, p.ofChord c ∧ p.base = Side.right.physicalRay ∧
    points (dm .right c) = points p.dom := by
  filter_upwards [ln_good r0 r0, ln_null r0 r0, ae_off, (pk_spec r0 r0 .right).2] with c hG h0 ha hl
  obtain ⟨p, hp, hs⟩ := exists_side hG h0 .right
  refine ⟨p, hp, N14_1.base_eq hG ha hp hs, ?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨i, hi, hz⟩ := mem_dm.1 hz
    rw [V_kd (i := (Side.right, i)) hi] at hz
    rwa [← N14_1.pocket_dom_unique hG ha hi.1.1 hp hi.1.2.1 hs]
  · intro hz
    obtain ⟨i, hi, hd⟩ := hl p hp hs
    refine mem_dm.2 ⟨i, ⟨hi, hG⟩, ?_⟩
    rw [V_kd (i := (Side.right, i)) ⟨hi, hG⟩]
    show z ∈ points (pk 0 0 .right i c).dom
    rwa [hd]

theorem V_sc {f : SphereMap} (hf : Gd f) : IsSimplyConnected (V f) := by
  have hc : Continuous fun z : H => localCoord f z :=
    continuousOn_iff_continuous_domRestrict.1 hf.diff.continuousOn
  have he : IsOpenEmbedding fun z : H => localCoord f z := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap hc
      (fun a b h => Subtype.ext (hf.injOn a.2 b.2 h)) fun O hO => ?_
    have e : (fun z : H => localCoord f z) '' O = localCoord f '' (Subtype.val '' O) := by
      rw [image_image]
    rw [e]
    exact hf.open_image (QuantumZipper.isOpen_H.isOpenMap_subtype_val O hO)
      (Subtype.coe_image_subset _ _)
  have e : V f = (fun z : H => localCoord f z) '' univ := by
    ext z; simp [V]
  rw [e, he.isEmbedding.isSimplyConnected_image,
    ← (IsEmbedding.subtypeVal (p := fun z => z ∈ H)).isSimplyConnected_image, image_univ,
    Subtype.range_coe_subtype]
  exact InteractingSLE.isSimplyConnected_H

/-- **The geometry of the right side.** -/
theorem ae_geo : ∀ᵐ c ∂ln 0 0, IsSimplyConnected (points (dm .right c)) ∧
    IsConnected (points (dm .right c)) ∧
    {z : ℂ | z.im = 0 ∧ 0 < z.re} ⊆ closure (points (dm .right c)) := by
  filter_upwards [ae_side] with c hc
  obtain ⟨p, hp, hb, e⟩ := hc
  have hs : IsSimplyConnected (points (dm .right c)) := by
    rw [e, ← (gd_chart hp).2]; exact V_sc (gd_chart hp).1
  refine ⟨hs, hs.isPathConnected.isConnected, ?_⟩
  rintro z ⟨h0, h1⟩
  have hz : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simp [h0])
  have hzb : realPt z.re ∈ p.base := by
    rw [hb]
    refine ⟨z.re, ?_, rfl⟩
    show 0 < Side.right.sign * z.re
    simpa [Side.sign] using h1
  rw [e, hz]
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨w, hw, -, hwp⟩ := N14_1.pocket_near_base hp hzb ε hε
  exact ⟨w, hwp, by rw [dist_comm]; exact hw⟩

/-- The two weights of the line at the height `λ` in the data `(0, 2λ)`. -/
theorem wl_zero : wl (0, 2 * heightGap) heightGap 1 = 0 := by
  have h := lm4_pos.ne'
  have e : heightGap = lm4 := rfl
  simp only [wl, e]; field_simp; ring

theorem wr_zero : wr (0, 2 * heightGap) heightGap 1 = 0 := by
  have h := lm4_pos.ne'
  have e : heightGap = lm4 := rfl
  simp only [wr, e]; field_simp; ring

theorem gap_pos : 0 < heightGap := lm4_pos

theorem okS : (std (0, 2 * heightGap) heightGap 1).Ok (0, 2 * heightGap) (2 * heightGap) := by
  have h := gap_pos
  have e : lm4 = heightGap := rfl
  refine std_ok ⟨Or.inl rfl, ?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> simp only [e]
  · linarith
  · linarith
  · rw [abs_zero]; linarith
  · rw [abs_of_pos (by linarith)]
  · rw [one_mul, sub_self, abs_zero]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

/-- The mean of the field given the line. -/
def M (c : Curve) (z : ℂ) : ℝ := heightGap + 1 * mn 0 0 c z

/-- On the right the mean is `2λ`, on the left it is `0`. -/
theorem ae_M : ∀ᵐ c ∂ln 0 0, (∀ z ∈ points (dm .right c), M c z = 2 * heightGap) ∧
    ∀ z ∈ points (dm .left c), M c z = 0 := by
  have h := okS.val
  unfold std at h
  simp only [wl_zero, wr_zero] at h
  filter_upwards [h] with c hc
  have e : lm4 = heightGap := rfl
  constructor
  · intro z hz
    obtain ⟨i, hi, w, hw, rfl⟩ := mem_dm.1 hz
    have h1 := hc (Side.right, i) hi w hw
    simp only [reduceCtorEq, ite_false, e] at h1
    rw [show heightGap + 1 * heightGap = 2 * heightGap by ring, two_same] at h1
    exact h1
  · intro z hz
    obtain ⟨i, hi, w, hw, rfl⟩ := mem_dm.1 hz
    have h1 := hc (Side.left, i) hi w hw
    simp only [ite_true, e] at h1
    rw [show heightGap - 1 * heightGap = 0 by ring, two_same] at h1
    exact h1

/-- **The identity of the line.** -/
theorem line_id (Φ : HTest) :
    ∫ c, gc (points (dm .right c) ∪ points (dm .left c)) (M c) Φ ∂ln 0 0 =
      gc H (two 0 (2 * heightGap)) Φ := by
  have h := (okS.id Φ).2
  unfold std Spl.reg at h
  simp only [wl_zero, wr_zero] at h
  simp only [dm_union]
  exact h

end CriticalFK.P1135
