import CriticalFK.P482Side
import CriticalFK.S48DefsNear
import CriticalFK.P114Seam

/-! Frames of a capped disk with the boundary labels of a limit disk on the circle, and change of the frame by a
homeomorphism of the plane which preserves the disc. -/
noncomputable section
open Set Filter Topology Metric
namespace CriticalFK.P482
open ST1 S03 S48

/-- A point of the sphere in the plane. -/
def toC (z : ST3.Sphere) : ℂ := z.elim 0 id

variable {D : S08.Filling}

/-- The frame after a homeomorphism of the plane which preserves the circle. -/
def move (F : Frame D) (W : ℂ ≃ₜ ℂ) (hW : W '' sphere 0 1 = sphere 0 1) : Frame D where
  cap := F.cap
  exact := F.exact
  place := F.place.trans W.onePointCongr
  tour i := (⟨W.onePointCongr, W.onePointCongr.continuous⟩ : C(ST3.Sphere, ST3.Sphere)).comp (F.tour i)
  tour_spec i := by
    refine ⟨W.onePointCongr.injective.comp (F.tour_spec i).1, ?_⟩
    change range (W.onePointCongr ∘ F.tour i) = (W.onePointCongr ∘ F.place) '' _
    rw [range_comp, (F.tour_spec i).2, image_comp]
  seam := by
    change (W.onePointCongr ∘ F.place) '' _ = _
    rw [image_comp, F.seam, image_image]
    conv_rhs => rw [← hW, image_image]
    rfl
  outer := by
    change W.onePointCongr (F.place (redPoint F.cap)) = _
    rw [F.outer]; rfl

theorem move_place (F : Frame D) (W : ℂ ≃ₜ ℂ) (hW : W '' sphere 0 1 = sphere 0 1) {x : Cap F.cap} {z : ℂ}
    (h : F.place x = OnePoint.some z) : (move F W hW).place x = OnePoint.some (W z) := by
  change W.onePointCongr (F.place x) = _
  rw [h]; rfl

theorem move_disc (F : Frame D) (W : ℂ ≃ₜ ℂ) (hW : W '' sphere 0 1 = sphere 0 1)
    (hW' : W '' closedBall 0 1 = closedBall 0 1) (h : F.place '' capSide F.cap = closedDisc) :
    (move F W hW).place '' capSide F.cap = closedDisc := by
  change (W.onePointCongr ∘ F.place) '' _ = _
  rw [image_comp, h]
  unfold closedDisc
  rw [image_image]
  conv_rhs => rw [← hW', image_image]
  rfl

/-- The strip in the plane. -/
def Qr (F : Frame D) (hk : 0 < D.1) (θ s : ℝ) : ℂ := toC (F.place (band F.cap hk θ (cl s)))

section
variable (F : Frame D) (hk : 0 < D.1) (hd : F.place '' capSide F.cap = closedDisc)
  (h0 : corner F.cap hk 0 ∈ capSide F.cap)
include hd h0

theorem Qr_spec (θ s : ℝ) : F.place (band F.cap hk θ (cl s)) = OnePoint.some (Qr F hk θ s) := by
  obtain ⟨z, -, e⟩ : F.place (band F.cap hk θ (cl s)) ∈ closedDisc :=
    hd ▸ mem_image_of_mem _ (band_side F.cap hk F.exact h0 θ (cl_mem s))
  unfold Qr; rw [← e]; rfl

theorem Qr_eq {θ θ' s s' : ℝ} (e : Qr F hk θ s = Qr F hk θ' s') :
    band F.cap hk θ (cl s) = band F.cap hk θ' (cl s') :=
  F.place.injective (by rw [Qr_spec F hk hd h0, Qr_spec F hk hd h0, e])

/-- **The strip in a frame is a ring along the circle.** -/
theorem Qr_ring : Ring (Qr F hk) := by
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have hcirc : ∀ θ s, ‖Qr F hk θ s‖ = 1 ↔ band F.cap hk θ (cl s) ∈ capTrace F.cap := by
    intro θ s
    have h2 := F.seam
    constructor
    · intro h3
      have h4 : F.place (band F.cap hk θ (cl s)) ∈ F.place '' capTrace F.cap := by
        change _ ∈ F.place '' ST1.interfaceTrace _ _ _
        rw [h2, Qr_spec F hk hd h0]
        exact ⟨_, mem_sphere_zero_iff_norm.2 h3, rfl⟩
      exact F.place.injective.mem_set_image.1 h4
    · intro h3
      have h4 : F.place (band F.cap hk θ (cl s)) ∈ F.place '' capTrace F.cap := mem_image_of_mem _ h3
      change _ ∈ F.place '' ST1.interfaceTrace _ _ _ at h4
      rw [h2, Qr_spec F hk hd h0] at h4
      obtain ⟨z, hz, e⟩ := h4
      rw [← OnePoint.coe_injective e]; exact mem_sphere_zero_iff_norm.1 hz
  refine ⟨?_, fun θ s => ?_, fun θ => ?_, fun θ s hs => ?_, fun θ θ' s hs s' hs' e => ?_, fun u hu => ?_⟩
  · rw [OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff]
    have : (OnePoint.some ∘ fun p : ℝ × ℝ => Qr F hk p.1 p.2) =
        fun p : ℝ × ℝ => F.place (band F.cap hk p.1 (cl p.2)) :=
      funext fun p => (Qr_spec F hk hd h0 _ _).symm
    rw [this]
    exact F.place.continuous.comp ((band_cont F.cap hk F.exact).comp
      (continuous_fst.prodMk (cl_cont.comp continuous_snd)))
  · unfold Qr; rw [band_per F.cap hk F.exact]
  · rw [hcirc, cl_eq h1]; exact band_top F.cap hk F.exact θ
  · have h2 : ‖Qr F hk θ s‖ ≤ 1 := by
      obtain ⟨z, hz, e⟩ : F.place (band F.cap hk θ (cl s)) ∈ closedDisc :=
        hd ▸ mem_image_of_mem _ (band_side F.cap hk F.exact h0 θ (cl_mem s))
      rw [Qr_spec F hk hd h0] at e
      rw [← OnePoint.coe_injective e]; exact mem_closedBall_zero_iff.1 hz
    refine lt_of_le_of_ne h2 fun h3 => ?_
    rw [hcirc, cl_eq ⟨hs.1, hs.2.le⟩] at h3
    exact band_low F.cap hk F.exact θ hs h3
  · have h2 := Qr_eq F hk hd h0 e
    rw [cl_eq ⟨hs.1.le, hs.2⟩, cl_eq hs'] at h2
    exact band_inj F.cap hk F.exact hs hs' h2
  · have h2 : (OnePoint.some u : ST3.Sphere) ∈ F.place '' capTrace F.cap := by
      change _ ∈ F.place '' ST1.interfaceTrace _ _ _
      rw [F.seam]; exact ⟨u, mem_sphere_zero_iff_norm.2 hu, rfl⟩
    obtain ⟨x, hx, e⟩ := h2
    obtain ⟨θ, rfl⟩ := trace_band F.cap hk F.exact hx
    refine ⟨θ, OnePoint.coe_injective ?_⟩
    rw [← Qr_spec F hk hd h0, cl_eq h1]; exact e

/-- With short pinches the slots satisfy the hypotheses of `P482Select`. -/
theorem Qr_slots (hl : 4 * (S09.maximalPinch D.2 : ℤ) + 4 < D.1) :
    Slots (Qr F hk) D.1 (S09.maximalPinch D.2) := by
  have hz : cl 0 = 0 := cl_eq (by simp)
  have hq : ∀ {θ θ'}, Qr F hk θ 0 = Qr F hk θ' 0 → band F.cap hk θ 0 = band F.cap hk θ' 0 := by
    intro θ θ' e; have := Qr_eq F hk hd h0 e; rwa [hz] at this
  have hq' : ∀ {θ θ'}, band F.cap hk θ 0 = band F.cap hk θ' 0 → Qr F hk θ 0 = Qr F hk θ' 0 := by
    intro θ θ' e; unfold Qr; rw [hz, e]
  refine ⟨Qr_ring F hk hd h0, by positivity, hl, fun i j x hx x' hx' e => ?_, fun i j e => ?_⟩
  · push_cast at e
    rcases band_coin F.cap hk F.exact i j hx hx' (hq e) with a | ⟨a, b⟩
    · exact Or.inl a
    · right
      push_cast at a b ⊢
      exact ⟨hq' a, hq' b⟩
  · push_cast at e
    exact band_pinch F.cap hk F.exact i j (hq e)

end

/-! The labels of the limit. -/

variable {y : LoopDisk}

theorem root_mem (hy : RegularDisk y) : y.1.2 ∈ S04.boundaryCircle := mem_sphere_zero_iff_norm.1 hy.1
theorem label_cont (hy : RegularDisk y) : Continuous y.label := P91.label_cont one_pos hy.2.1 (root_mem hy)
theorem label_norm (hy : RegularDisk y) (t : ℝ) : ‖y.label t‖ = 1 := P91.label_mem _ (root_mem hy) t
theorem label_per (t : ℝ) : y.label (t + 1) = y.label t := P91.label_add_one _ _ t
theorem label_perZ (t : ℝ) (n : ℤ) : y.label (t + n) = y.label t := by
  have hp : Function.Periodic y.label 1 := label_per
  have := hp.int_mul n t
  simpa using this

theorem label_onto (hy : RegularDisk y) {u : ℂ} (hu : ‖u‖ = 1) : ∃ t, y.label t = u := by
  have h1 := (P114.runs_label one_pos hy.2.1 (root_mem hy) true).onto
  obtain ⟨t, -, e⟩ : u ∈ (fun q => S04.boundaryLabel y.length y.1.2 ((if true then q else -q) / 1)) '' Icc 0 1 := by
    rw [h1]; exact hu
  exact ⟨t, by simpa [LoopDisk.label] using e⟩

theorem label_near (hy : RegularDisk y) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a b, |a - b| < δ → dist (y.label a) (y.label b) < ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 ((isCompact_Icc (a := (-1:ℝ)) (b := 2)).uniformContinuousOn_of_continuous
    (label_cont hy).continuousOn) ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, fun a b hab => ?_⟩
  have h1 := Int.floor_le a; have h2 := Int.lt_floor_add_one a
  have h3 := abs_lt.1 (hab.trans_le (min_le_right _ _))
  have := h (a + (-⌊a⌋ : ℤ)) (by push_cast; constructor <;> linarith) (b + (-⌊a⌋ : ℤ)) (by push_cast; constructor <;> linarith)
    (by rw [Real.dist_eq, add_sub_add_right_eq_sub]; exact hab.trans_le (min_le_left _ _))
  rwa [label_perZ, label_perZ] at this

/-- **A frame with the labels of the limit on the interface.** -/
theorem labelled (hy : RegularDisk y) (F : Frame D) (hk : 0 < D.1) (hd : F.place '' capSide F.cap = closedDisc)
    (h0 : corner F.cap hk 0 ∈ capSide F.cap) : ∃ (W : ℂ ≃ₜ ℂ) (hW : W '' sphere 0 1 = sphere 0 1),
      W '' closedBall 0 1 = closedBall 0 1 ∧ ∀ θ, Qr (move F W hW) hk θ 1 = y.label θ := by
  have hR := Qr_ring F hk hd h0
  let ψ : ℂ → ℂ := fun u => y.label (ang hR u)
  have hψ : ∀ θ, ψ (Qr F hk θ 1) = y.label θ := by
    intro θ
    obtain ⟨n, hn⟩ := ang_smul hR θ one_pos
    rw [Complex.ofReal_one, one_mul] at hn
    change y.label (ang hR (Qr F hk θ 1)) = _
    rw [show ang hR (Qr F hk θ 1) = θ + n by linarith, label_perZ]
  have hon : ∀ u ∈ sphere (0:ℂ) 1, ∃ θ, Qr F hk θ 1 = u := fun u hu => hR.onto u (mem_sphere_zero_iff_norm.1 hu)
  have hc : ContinuousOn ψ (sphere 0 1) := by
    refine continuousOn_of_param (K := Icc (0:ℝ) 1) (q := fun θ => Qr F hk θ 1) isCompact_Icc
      (hR.cont.comp (by fun_prop : Continuous fun θ : ℝ => (θ, (1:ℝ)))).continuousOn ?_
      ((label_cont hy).continuousOn.congr fun θ _ => hψ θ)
    ext u
    constructor
    · rintro ⟨θ, -, rfl⟩; exact mem_sphere_zero_iff_norm.2 (hR.top θ)
    · intro hu
      obtain ⟨θ, rfl⟩ := hon u hu
      exact ⟨Int.fract θ, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hR.fract θ 1⟩
  obtain ⟨W, hW1, hW2⟩ := IGBlueprint.Lib.N30_1Arc.homeo_of_radial hc
    (fun u _ => mem_sphere_zero_iff_norm.2 (label_norm hy _)) (by
      intro u hu v hv e
      obtain ⟨θ, rfl⟩ := hon u hu
      obtain ⟨θ', rfl⟩ := hon v hv
      rw [hψ, hψ] at e
      obtain ⟨n, hn⟩ := P114.label_eq_int one_pos hy.2.1 (root_mem hy) e
      rw [show θ = θ' + n by linarith, hR.per_int]) (by
      intro v hv
      obtain ⟨t, rfl⟩ := label_onto hy (mem_sphere_zero_iff_norm.1 hv)
      exact ⟨_, mem_sphere_zero_iff_norm.2 (hR.top t), hψ t⟩)
  have hWS : W '' sphere 0 1 = sphere 0 1 := by
    refine Subset.antisymm ?_ fun v hv => ?_
    · rintro _ ⟨u, hu, rfl⟩; rw [hW1 u hu]; exact mem_sphere_zero_iff_norm.2 (label_norm hy _)
    · obtain ⟨t, rfl⟩ := label_onto hy (mem_sphere_zero_iff_norm.1 hv)
      have h1 := mem_sphere_zero_iff_norm.2 (hR.top t)
      exact ⟨_, h1, by rw [hW1 _ h1, hψ]⟩
  refine ⟨W, hWS, ?_, fun θ => ?_⟩
  · rw [← ball_union_sphere, image_union, hW2, hWS]
  · have h1 := move_place F W hWS (Qr_spec F hk hd h0 θ 1)
    change toC ((move F W hWS).place (band F.cap hk θ (cl 1))) = _
    rw [h1]
    change W (Qr F hk θ 1) = _
    rw [hW1 _ (mem_sphere_zero_iff_norm.2 (hR.top θ)), hψ]

#print axioms Qr_slots
#print axioms labelled
end CriticalFK.P482
