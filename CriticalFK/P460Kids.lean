import CriticalFK.P201Line
import CriticalFK.P289Geom

/-! P460: the closures of the children of one line, on the closed half-plane of the sphere. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (shore contacts shore_cases)
open IGBlueprint.Lib.N6_6Region (closed_cases dom_in run_mem)
open MoT.S13S2 (slot)
open MoT.S12G (shore_not_half side_inj)
open CriticalFK.P25 CriticalFK.P201
namespace CriticalFK.P460

/-- What is needed about one line `c` and its children. -/
structure SG (S : Spl) (c : Curve) : Prop where
  lg : LG S c
  off : ∀ i, c ∈ S.ok i → ∀ z ∈ half, S.kid i c z ∈ half \ c.trace
  base : ∀ i, c ∈ S.ok i → ∀ z ∈ i.1.physicalRay, S.kid i c z ∈ i.1.physicalRay
  tr : ∀ i, c ∈ S.ok i → ∀ z ∈ S.kid i c '' closure half, z ∈ c.trace → z ∈ S.kid i c '' shore i.1.opp
  arc : ∀ i, c ∈ S.ok i → ∀ z ∈ shore i.1.opp, S.kid i c z ∈ c.trace
  touch : ∀ i, c ∈ S.ok i → ∀ z ∈ S.kid i c '' closure half, z ∈ shore i.1.opp → z ∈ c.trace
  sides : ∀ s : Side, ∀ z ∈ c.trace, z ∈ half → ∃ i, c ∈ S.ok i ∧ i.1 = s ∧ z ∈ S.kid i c '' closure half
  null : volume c.realTrace = 0
  inn : (c.trace ∩ half).Nonempty

/-- A side which the line does not touch belongs to one child. -/
def Full (S : Spl) (t : Side) (c : Curve) : Prop :=
  ∃ i, c ∈ S.ok i ∧ i.1 = t ∧ shore t ⊆ S.kid i c '' closure half

variable {c : Curve} {p : Pocket} {x : ℝ × ℝ} {s σ : ℝ}

theorem shore_off_ray {t : Side} {z : Sph} (h : z ∈ t.physicalRay) : z ∉ shore t.opp := ray_opp h

theorem image_arc (hp : p.ofChord c) {z : Sph} (hz : z ∈ shore p.side.opp) : p.chart z ∈ c.trace := by
  have hz' : z ∈ closure half := N5_3Fin.shore_subset hz
  have hcl : p.chart z ∈ closure (onSphere p.dom) := by
    have := mem_image_of_mem p.chart hz'
    rwa [cl_image hp] at this
  rcases closed_cases hp hcl with h | h | ⟨t, -, e⟩
  · rw [← N9_8.image_half hp] at h
    obtain ⟨w, hw, e⟩ := h
    have := (gd_chart hp).1.inj (subset_closure hw) hz' e
    subst this
    exact absurd hz (fun h' => shore_not_half h' hw)
  · obtain ⟨w, hw, e⟩ := h
    have := (gd_chart hp).1.inj (N5_3Fin.shore_subset (subset_closure hw)) hz' e
    subst this
    exact absurd hz (shore_off_ray hw)
  · exact e ▸ N9_8.run_mem_trace c t

theorem trace_arc (hp : p.ofChord c) {z : Sph} (hz : z ∈ Cl p) (ht : z ∈ c.trace) :
    z ∈ p.chart '' shore p.side.opp := by
  rw [← cl_image hp] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  refine ⟨w, ?_, rfl⟩
  by_cases hw' : w ∈ half
  · exact absurd ht (dom_in hp (N9_8.image_half hp ▸ mem_image_of_mem _ hw')).2
  rcases half_cases hw hw' p.side with h | h
  · rcases shore_cases h with rfl | ⟨x, hx, rfl⟩
    · exact N14_1.pole_mem_closure_ray _
    · rcases hx.eq_or_lt with h3 | h3
      · have : x = 0 := side_inj (s := p.side) (by rw [← h3, mul_zero])
        subst this; exact N14_1.zero_mem_closure_ray _
      · exact absurd ht (disjoint_left.1 hp.2.2.2.2.2.2.1 ⟨_, ⟨x, h3, rfl⟩, rfl⟩)
  · exact h

/-- A good line whose real points are a null set enters the half-plane. -/
theorem inn_of (hG : N4_5I.Good c) (h0 : volume c.realTrace = 0) : (c.trace ∩ half).Nonempty := by
  by_contra hn
  have h1 : ∀ t, c.run t ∈ closure half ∧ c.run t ∉ half := fun t =>
    ⟨hG.2.2.2.1 (N9_8.run_mem_trace c t), fun h => hn ⟨_, N9_8.run_mem_trace c t, h⟩⟩
  have hf : ContinuousOn (fun t => N3_2.heightOf (c.run t)) (Icc (0 : ℝ) 1) :=
    N3_2.height_cont.comp (N17_2Window.continuous_run c).continuousOn fun t _ => (h1 t).1
  have h2 : Ioi (0 : ℝ) ⊆ c.realTrace ∪ (fun x => -x) ⁻¹' c.realTrace := by
    intro y hy
    have hy' : (0 : ℝ) < y := hy
    have h3 : N3_2.heightOf (realPt y) ∈ Icc (N3_2.heightOf (c.run 0)) (N3_2.heightOf (c.run 1)) := by
      rw [hG.2.1, hG.2.2.1, N3_2.height_infty, show pt 0 = realPt 0 by simp [realPt]]
      refine ⟨(N5_3Fin.height_abs ?_).le, (N3_2.real_height_lt _).le⟩
      rw [abs_zero, abs_of_pos hy']; exact hy'
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one hf h3
    have ht' : N3_2.heightOf (c.run t) = N3_2.heightOf (realPt y) := ht
    have hreal : ∃ x : ℝ, c.run t = realPt x := by
      rcases half_cases (h1 t).1 (h1 t).2 .left with h | h <;> rcases shore_cases h with e | ⟨x, -, e⟩
      · rw [e, N3_2.height_infty] at ht'; exact absurd ht'.symm (N3_2.real_height_lt _).ne
      · exact ⟨x, e⟩
      · rw [e, N3_2.height_infty] at ht'; exact absurd ht'.symm (N3_2.real_height_lt _).ne
      · exact ⟨x, e⟩
    obtain ⟨x, hx⟩ := hreal
    rw [hx] at ht'
    have hxy : |x| = |y| := by
      rcases lt_trichotomy |x| |y| with h | h | h
      · exact absurd ht' (N5_3Fin.height_abs h).ne
      · exact h
      · exact absurd ht' (N5_3Fin.height_abs h).ne'
    have hm : realPt x ∈ c.trace := hx ▸ N9_8.run_mem_trace c t
    rcases abs_eq_abs.1 hxy with e | e
    · left; exact e ▸ hm
    · right; show realPt (-y) ∈ c.trace; exact e ▸ hm
  have h4 : volume ((fun x : ℝ => -x) ⁻¹' c.realTrace) = 0 :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.preimage_null h0
  have h5 := measure_mono_null h2 (measure_union_null h0 h4)
  simp at h5

/-- The entry of the list for a pocket. -/
theorem entry {l r : ℝ} (hl : -2 < l) (hr : -2 < r) : ∀ᵐ c ∂ln l r, ∀ p : Pocket, p.ofChord c →
    ∃ i : Ix, c ∈ oks l r i ∧ i.1 = p.side ∧ kd l r i c '' closure half = Cl p := by
  filter_upwards [(pk_spec hl hr .left).2, (pk_spec hl hr .right).2, ln_good hl hr] with c h1 h2 h3 p hp
  obtain ⟨i, hi, hd⟩ : ∃ i, c ∈ slot p.side (pk l r p.side) i ∧ (pk l r p.side i c).dom = p.dom := by
    rcases hs : p.side with _ | _
    · exact h1 p hp hs
    · exact h2 p hp hs
  have hk : c ∈ oks l r (p.side, i) := ⟨hi, h3⟩
  refine ⟨(p.side, i), hk, rfl, ?_⟩
  rw [kd_eq hk, cl_image hi.1]
  show Cl (pk l r p.side i c) = Cl p
  unfold Cl; rw [hd]

theorem ae_SG (h : Fits x s σ) : ∀ᵐ c ∂(std x s σ).law, SG (std x s σ) c := by
  filter_upwards [ae_LG h, entry h.wl h.wr, ln_null h.wl h.wr] with c hL hE h0
  have hG := hL.good
  have key : ∀ i, c ∈ (std x s σ).ok i → (pk (wl x s σ) (wr x s σ) i.1 i.2 c).ofChord c ∧
      (pk (wl x s σ) (wr x s σ) i.1 i.2 c).side = i.1 ∧
      (std x s σ).kid i c = (pk (wl x s σ) (wr x s σ) i.1 i.2 c).chart := fun i hi =>
    ⟨hi.1.1, hi.1.2.1, kd_eq hi⟩
  refine ⟨hL, fun i hi z hz => ?_, fun i hi z hz => ?_, fun i hi z hz ht => ?_, fun i hi z hz => ?_,
    fun i hi z hz hz' => ?_, fun s z hz hz' => ?_, h0, inn_of hG h0⟩
  · obtain ⟨a1, a2, a3⟩ := key i hi
    rw [a3]; exact dom_in a1 (N9_8.image_half a1 ▸ mem_image_of_mem _ hz)
  · obtain ⟨a1, a2, a3⟩ := key i hi
    rw [a3]
    have h1 := a1.2.2.2.2.2.1 (mem_image_of_mem _ (a2.symm ▸ hz : z ∈ (pk _ _ i.1 i.2 c).side.physicalRay))
    rwa [a2] at h1
  · obtain ⟨a1, a2, a3⟩ := key i hi
    rw [a3] at hz ⊢
    rw [cl_image a1] at hz
    have h1 := trace_arc a1 hz ht
    rwa [a2] at h1
  · obtain ⟨a1, a2, a3⟩ := key i hi
    rw [a3]; rw [← a2] at hz; exact image_arc a1 hz
  · obtain ⟨a1, a2, a3⟩ := key i hi
    rw [a3, cl_image a1] at hz; rw [← a2] at hz'
    rcases closed_cases a1 hz with h1 | h1 | ⟨t, -, e⟩
    · exact absurd (dom_in a1 h1).1 (shore_not_half hz')
    · exact absurd hz' (shore_off_ray (a1.2.2.2.2.2.1 h1))
    · exact e ▸ N9_8.run_mem_trace c t
  · obtain ⟨t, ht, rfl⟩ := hz
    obtain ⟨p, hp, hs, htp⟩ := N5_3Fin.interval_exists (good3 hG) (σ := s) (x := t) ht
      fun h1 => shore_not_half h1.2 hz'
    obtain ⟨i, hi, hi1, hi2⟩ := hE p hp
    refine ⟨i, hi, hi1.trans hs, ?_⟩
    show _ ∈ kd _ _ i c '' closure half
    rw [hi2]
    exact (run_mem hp hG.1 ht).2 ⟨htp.1.le, htp.2.le⟩

theorem ae_Full (h : Fits x s σ) (t : Side) (h0 : 0 ≤ t.select (wl x s σ) (wr x s σ)) :
    ∀ᵐ c ∂(std x s σ).law, Full (std x s σ) t c := by
  filter_upwards [entry h.wl h.wr, P289.chord_geometry ord4 h.wl h.wr] with c hE hc
  have h1 : avoid 4 ≤ t.select (wl x s σ) (wr x s σ) := by
    rwa [show avoid 4 = 0 by unfold avoid; norm_num]
  obtain ⟨-, ⟨A, ⟨p, hp, hs, -⟩, -⟩, h3⟩ := hc.one t h1
  obtain ⟨i, hi, hi1, hi2⟩ := hE p hp
  refine ⟨i, hi, hi1.trans hs, ?_⟩
  show _ ⊆ kd _ _ i c '' closure half
  rw [hi2]
  refine closure_minimal ?_ isClosed_closure
  rw [← (h3 p hp hs).2.2]
  exact N6_6Region.base_closure hp

end CriticalFK.P460
