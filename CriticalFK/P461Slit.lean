import CriticalFK.P461Land
import CriticalFK.P461Rect
import InteractingSLE.Foundations.Loewner.YuanCharacterisationArc

/-! P461, part 9: the slit along the last radius of a disk which touches the real line at one point. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open QuantumZipper (H Hbar)
open InteractingSLE InteractingSLE.YuanCharacterisation
namespace CriticalFK.P461

/-- The image of the closed disk touches the line at `0 = Φ 1`; the open disk goes into the half-plane. -/
structure Hang (Φ : ℂ → ℂ) : Prop where
  cont : ContinuousOn Φ (closedBall 0 1)
  inj : InjOn Φ (closedBall 0 1)
  diff : DifferentiableOn ℂ Φ (ball 0 1)
  maps : MapsTo Φ (ball 0 1) H
  one : Φ 1 = 0

/-- The half of the disk above (`σ = 1`) or below (`σ = -1`) the real line. -/
def halfDisk (σ : ℝ) : Set ℂ := {ζ | ‖ζ‖ < 1 ∧ 0 < σ * ζ.im}

theorem convex_side (σ : ℝ) : Convex ℝ {ζ : ℂ | 0 < σ * ζ.im} :=
  convex_halfSpace_gt (f := fun ζ : ℂ => σ * ζ.im) ⟨fun x y => by simp; ring, fun c x => by simp; ring⟩ 0

theorem convex_halfDisk (σ : ℝ) : Convex ℝ (halfDisk σ) := by
  have : halfDisk σ = ball (0 : ℂ) 1 ∩ {ζ : ℂ | 0 < σ * ζ.im} := by ext; simp [halfDisk]
  rw [this]; exact (convex_ball _ _).inter (convex_side σ)

theorem isOpen_halfDisk (σ : ℝ) : IsOpen (halfDisk σ) :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const (continuous_const.mul continuous_im))

/-- The points of the disk off the radius. -/
def offRadius : Set ℂ := {ζ | ‖ζ‖ < 1 ∧ ¬ (ζ.im = 0 ∧ 1 / 2 ≤ ζ.re)}

theorem halfDisk_sub {σ : ℝ} : halfDisk σ ⊆ offRadius := fun ζ hζ => ⟨hζ.1, fun h => by
  have := hζ.2; rw [h.1, mul_zero] at this; exact lt_irrefl _ this⟩

theorem mem_closure_halfDisk {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {ζ : ℂ} (hζ : ‖ζ‖ < 1) (h0 : 0 ≤ σ * ζ.im) : ζ ∈ closure (halfDisk σ) := by
  have hc : Continuous fun t : ℝ => ζ + (σ * t : ℝ) * I := by fun_prop
  have h1 : Tendsto (fun t : ℝ => ζ + (σ * t : ℝ) * I) (𝓝[>] 0) (𝓝 ζ) := by
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [h1 (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hζ)), self_mem_nhdsWithin] with t ht ht0
  refine ⟨mem_ball_zero_iff.1 ht, ?_⟩
  have ht0 : 0 < t := ht0
  rcases hσ with rfl | rfl <;> simp at h0 ⊢ <;> linarith

theorem isPreconnected_slitBall {r : ℝ} (hr : 0 < r) : IsPreconnected (ball (1 / 2 : ℂ) r ∩ {ζ | ¬ (ζ.im = 0 ∧ 1 / 2 ≤ ζ.re)}) := by
  have e : ball (1 / 2 : ℂ) r ∩ {ζ | ¬ (ζ.im = 0 ∧ 1 / 2 ≤ ζ.re)} =
      ((ball (1 / 2 : ℂ) r ∩ {ζ : ℂ | 0 < (1 : ℝ) * ζ.im}) ∪ (ball (1 / 2 : ℂ) r ∩ {ζ : ℂ | ζ.re < 1 / 2})) ∪
        (ball (1 / 2 : ℂ) r ∩ {ζ : ℂ | 0 < (-1 : ℝ) * ζ.im}) := by
    ext ζ
    simp only [mem_inter_iff, mem_setOf_eq, mem_union, not_and_or, not_le, ← and_or_left]
    refine and_congr_right fun _ => ?_
    rcases lt_trichotomy ζ.im 0 with h | h | h
    · simp [h, h.ne]
    · simp [h]
    · simp [h, h.ne']
  have hcb := convex_ball (1 / 2 : ℂ) r
  have hre : Convex ℝ {ζ : ℂ | ζ.re < 1 / 2} := convex_halfSpace_re_lt _
  have hb : ∀ y : ℝ, |y| ≤ r / 4 → (1 / 2 : ℂ) + ((-(r / 4) : ℝ) + y * I) ∈ ball (1 / 2 : ℂ) r := fun y hy => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_real, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith : 0 < r / 4)]
    linarith
  rw [e]
  have hp : 0 < r / 4 := by linarith
  have hab : |r / 4| ≤ r / 4 := (abs_of_pos hp).le
  have hab' : |-(r / 4)| ≤ r / 4 := by rw [abs_neg]; exact hab
  refine IsPreconnected.union' ⟨_, Or.inr ⟨hb _ hab', ?_⟩, hb _ hab', ?_⟩ (IsPreconnected.union' ⟨_, ⟨hb _ hab, ?_⟩, hb _ hab, ?_⟩
    (hcb.inter (convex_side 1)).isPreconnected (hcb.inter hre).isPreconnected) (hcb.inter (convex_side (-1))).isPreconnected
  all_goals simp <;> linarith

namespace Hang
variable {Φ : ℂ → ℂ} (P : Hang Φ)
include P

theorem mapsHbar : MapsTo Φ (closedBall 0 1) Hbar := by
  have h1 : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  rw [← h1]
  have h2 := MapsTo.closure_of_continuousOn (fun z hz => QuantumZipper.H_subset_Hbar (P.maps hz)) (h1 ▸ P.cont)
  rwa [QuantumZipper.isClosed_Hbar.closure_eq] at h2

omit P in
theorem radius_mem {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : ((1 - r / 2 : ℝ) : ℂ) ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith [hr.1, hr.2]

/-- The slit. -/
def slit (Φ : ℂ → ℂ) : Set ℂ := (fun t : ℝ => Φ ((1 - t / 2 : ℝ) : ℂ)) '' Icc 0 1

omit P in
theorem mem_slit {r : ℝ} (hr : r ∈ Icc (1 / 2 : ℝ) 1) : Φ r ∈ slit Φ :=
  ⟨2 * (1 - r), ⟨by linarith [hr.2], by linarith [hr.1]⟩, by simp only; congr 2; ring⟩

omit P in
theorem of_mem_slit {z : ℂ} (hz : z ∈ slit Φ) : ∃ r ∈ Icc (1 / 2 : ℝ) 1, Φ r = z := by
  obtain ⟨t, ht, rfl⟩ := hz
  exact ⟨1 - t / 2, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩

theorem slit_cont : ContinuousOn (fun t : ℝ => Φ ((1 - t / 2 : ℝ) : ℂ)) (Icc 0 1) :=
  P.cont.comp (by fun_prop) fun _ => radius_mem

theorem isCompact_slit : IsCompact (slit Φ) := isCompact_Icc.image_of_continuousOn P.slit_cont

/-- The complement of the slit in the half-plane. -/
def out (Φ : ℂ → ℂ) : Set ℂ := H \ fillH (slit Φ)

theorem out_eq : out Φ = H \ slit Φ := by
  have hH : MapsTo (fun t : ℝ => Φ ((1 - t / 2 : ℝ) : ℂ)) (Ioc 0 1) H := fun t ht => P.maps (by
    rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  have h0 : (fun t : ℝ => Φ ((1 - t / 2 : ℝ) : ℂ)) 0 = 0 := by simp [P.one]
  have hi : InjOn (fun t : ℝ => Φ ((1 - t / 2 : ℝ) : ℂ)) (Icc 0 1) := fun t ht s hs he => by
    have := ofReal_injective (P.inj (radius_mem ht) (radius_mem hs) he)
    linarith
  have h1 := fillH_image_eq zero_le_one P.slit_cont hi (by simp [P.one]) hH
  unfold out slit
  rw [h1]
  ext z
  constructor
  · rintro ⟨hz, hn⟩
    refine ⟨hz, ?_⟩
    rintro ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht.1 with rfl | h2
    · rw [h0] at hz; simp [QuantumZipper.H] at hz
    · exact hn ⟨t, ⟨h2, ht.2⟩, rfl⟩
  · exact fun ⟨hz, hn⟩ => ⟨hz, fun ⟨t, ht, he⟩ => hn ⟨t, ⟨ht.1.le, ht.2⟩, he⟩⟩

theorem ext : Ext (out Φ) (ConformalImage.mapOut (fillH (slit Φ))) (invExt (fillH (slit Φ))) :=
  ext_of_curve zero_le_one P.slit_cont (fun _ ht => P.mapsHbar (radius_mem ht)) (by simp [P.one])

theorem maps_out {ζ : ℂ} (hζ : ζ ∈ offRadius) : Φ ζ ∈ out Φ := by
  have hb : ζ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hζ.1
  rw [P.out_eq]
  refine ⟨P.maps hb, fun hs => ?_⟩
  obtain ⟨r, hr, he⟩ := of_mem_slit hs
  have h1 : (r : ℂ) = ζ := P.inj (by rw [mem_closedBall_zero_iff, norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith [hr.1, hr.2])
    (ball_subset_closedBall hb) he
  exact hζ.2 (h1 ▸ ⟨by simp, by simpa using hr.1⟩)

theorem radius_not_out {r : ℝ} (hr : r ∈ Icc (1 / 2 : ℝ) 1) : Φ r ∉ out Φ := by
  rw [P.out_eq]; exact fun h => h.2 (mem_slit hr)

end Hang
end CriticalFK.P461
