import CriticalFK.P460Open
import CriticalFK.P460Rot

/-! P460: the closures of the loops are in the open disk (`P212.rimAvoidance_of` for one layer, from `S43.U6_1a` only). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P460
open CriticalFK.P25 S10

theorem layer_eq (h : HField) : fullLayer dWin 0 (pullAdd dWin S44.toHalf (fun _ => 0) h) = S44.loopLayer h := by
  unfold fullLayer S44.loopLayer; rw [zero_mul]

theorem real_half (x : ℝ) : realPt x ∈ closure half ∧ realPt x ∉ half :=
  ⟨Lib.N9_8.realPt_mem_closure_half x, by
    rintro ⟨w, hw, e⟩
    have e' : w = (x : ℂ) := OnePoint.coe_injective e
    have h1 : 0 < w.im := hw
    rw [e'] at h1; simp at h1⟩

/-- The rim without the image of an open interval. -/
theorem closed_rest (a b : ℝ) :
    IsClosed (dS '' ((closure half \ half) \ pt '' {z : ℂ | z.re ∈ Ioo a b})) := by
  have ho : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ QuantumZipper.isOpen_H
  have ho' : IsOpen (pt '' {z : ℂ | z.re ∈ Ioo a b}) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_Ioo.preimage Complex.continuous_re)
  have hc : IsClosed ((closure half \ half) \ pt '' {z : ℂ | z.re ∈ Ioo a b}) :=
    (isClosed_closure.sdiff ho).sdiff ho'
  exact (hc.isCompact.image_of_continuousOn (dS_cont.mono fun z hz => hz.1.1)).isClosed

/-- The loops touch the rim only outside an open arc. -/
theorem touch_arc (hT : P201.TV) {a b : ℝ}
    (hη : ∀ᵐ η ∂TT.P, ∀ κ, Lf η κ → ∀ x ∈ Icc a b, realPt x ∉ CC κ η) :
    P212.Touch dWin 0 (dS '' ((closure half \ half) \ pt '' {z : ℂ | z.re ∈ Ioo a b})) := by
  have i2 : StandardBorelSpace (Fld dWin) := LQGMetric.standardBorelSpace_distOn dWin
  have i1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have h0 : IsProbabilityMeasure zeroLaw := P202.isProbability_gff IGBlueprint.Lib.N7_1F.hWin_adm 0
  unfold P212.Touch
  rw [zero_mul, ← disk_law]
  refine ae_map_of_ae measurable_pull (to_field hT hη fun ω h hm hA n hn => ?_)
  rw [layer_eq] at hn ⊢
  obtain ⟨ν, hν, e, -⟩ := cell_node hm hn
  rw [closure_node e]
  rintro _ ⟨⟨z, hz, rfl⟩, hz'⟩
  rw [P212.fr_disk] at hz'
  have hcl : z ∈ closure half := by
    obtain ⟨w, hw, rfl⟩ := hz; exact (tt_ok.gd ν ω).maps_cl hw
  refine ⟨z, ⟨⟨hcl, fun h' => ?_⟩, ?_⟩, rfl⟩
  · have h1 := mem_ball_zero_iff.1 (dS_ball h')
    rw [mem_sphere_zero_iff_norm.1 hz'] at h1; exact lt_irrefl _ h1
  · rintro ⟨w, hw, rfl⟩
    have hn' : pt w ∉ half := fun h' => by
      have h1 := mem_ball_zero_iff.1 (dS_ball h')
      rw [mem_sphere_zero_iff_norm.1 hz'] at h1; exact lt_irrefl _ h1
    have hw0 : w.im = 0 := le_antisymm (not_lt.1 fun h2 => hn' ⟨w, h2, rfl⟩) (im_of_mem hcl)
    have e' : pt w = realPt w.re := congrArg pt (Complex.ext rfl (by simpa using hw0))
    rw [e'] at hz
    exact hA ν hν w.re (Ioo_subset_Icc_self hw) hz

/-- **No loop touches the rim.** -/
theorem ae_inside (h : S43.U6_1a) : ∀ᵐ h ∂zeroLaw, ∀ n, CellIndex dWin (S44.loopLayer h) n →
    closure (points (cell dWin (S44.loopLayer h) n)) ⊆ IGBlueprint.D := by
  have hT : P201.TV := ⟨h.1, h.2.1⟩
  obtain ⟨a, b, hab, -, hη⟩ := avoid h
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  set m : ℝ := ((a : ℝ) + b) / 2 with hm
  have hmI : m ∈ Ioo (a : ℝ) b := ⟨by linarith, by linarith⟩
  obtain ⟨r1, r2⟩ := real_half m
  have h1 := touch_none hT (closed_rest a b) (ζ := dS (realPt m)) (dS_sphere r1 r2) (fun hc => by
    obtain ⟨z, hz, e⟩ := hc
    have := dS_inj hz.1.1 r1 e
    subst this
    exact hz.2 ⟨(m : ℂ), by simpa using hmI, rfl⟩) (touch_arc hT hη)
  unfold P212.Touch at h1
  rw [zero_mul, ← disk_law] at h1
  filter_upwards [ae_of_ae_map measurable_pull.aemeasurable h1] with h hh n hn z hz
  have h2 := hh n (by rw [layer_eq]; exact hn)
  rw [layer_eq] at h2
  have h3 := P212.cell_in_disk _ _ hz
  rw [P212.closure_D, mem_closedBall_zero_iff] at h3
  refine mem_ball_zero_iff.2 (lt_of_le_of_ne h3 fun e => ?_)
  exact (h2 ⟨hz, by rw [P212.fr_disk]; exact mem_sphere_zero_iff_norm.2 e⟩).elim

/-- **No final cell touches the boundary**, also below every node with the value 0. -/
theorem ae_rim (h : S43.U6_1a) : ∀ᵐ ω ∂TT.P, ∀ π, ty0 p0 π = P0 → Rim (P201.sb π ω) := by
  refine ae_below (to_tree ⟨h.1, h.2.1⟩ (ae_inside h) fun ω h hm hB κ hκ z hz => ?_)
  obtain ⟨n, hn, e⟩ := node_cell hm hκ
  have h1 := hB n hn
  rw [closure_node e] at h1
  have hcl : z ∈ closure half := by
    obtain ⟨w, hw, rfl⟩ := hz; exact (tt_ok.gd κ ω).maps_cl hw
  by_contra hn'
  have h2 := mem_ball_zero_iff.1 (h1 ⟨z, hz, rfl⟩)
  rw [mem_sphere_zero_iff_norm.1 (dS_sphere hcl hn')] at h2
  exact lt_irrefl _ h2

end CriticalFK.P460
