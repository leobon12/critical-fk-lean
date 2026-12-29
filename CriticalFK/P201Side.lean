import CriticalFK.P201Ray

/-! P201: charts which preserve one of the two boundary rays, in the coordinate of the left ray. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint
open IGBlueprint.Lib.N5_3Fin (shore shore_cases)
namespace CriticalFK.P201
open CriticalFK.P25

/-- The reflection which sends the ray of the side to the left ray. -/
def fl : Side → SphereMap
  | .left => id
  | .right => mirror

/-- The chart in the coordinate of the left ray. -/
def cj (σ : Side) (f : SphereMap) : SphereMap := fl σ ∘ f ∘ fl σ

theorem mirror_pt (z : ℂ) : mirror (IGBlueprint.pt z) = IGBlueprint.pt (-(star z)) := rfl

theorem mirror_mirror (z : Sph) : mirror (mirror z) = z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe w =>
    show IGBlueprint.pt (-(star (-(star w)))) = IGBlueprint.pt w
    rw [star_neg, star_star, neg_neg]

theorem fl_fl (σ : Side) (z : Sph) : fl σ (fl σ z) = z := by
  cases σ
  · rfl
  · exact mirror_mirror z

theorem fl_inj (σ : Side) : Function.Injective (fl σ) := fun a b h => by
  rw [← fl_fl σ a, h, fl_fl]

theorem fl_cont (σ : Side) : Continuous (fl σ) := by
  cases σ
  · exact continuous_id
  · exact IGBlueprint.Lib.N3_2.continuous_mirror

theorem neg_star_mem {z : ℂ} (hz : z ∈ H) : -(star z) ∈ H := by
  show 0 < (-(star z)).im
  have : 0 < z.im := hz
  simpa using this

theorem fl_half (σ : Side) : MapsTo (fl σ) half half := by
  cases σ
  · exact mapsTo_id _
  · rintro _ ⟨z, hz, rfl⟩; exact ⟨_, neg_star_mem hz, rfl⟩

theorem fl_closed (σ : Side) : MapsTo (fl σ) (closure half) (closure half) := (fl_half σ).closure (fl_cont σ)

theorem fl_real (σ : Side) (x : ℝ) : fl σ (realPt x) = realPt (-σ.sign * x) := by
  cases σ
  · show realPt x = realPt (-(-1 : ℝ) * x); congr 1; ring
  · show IGBlueprint.pt (-(star (x : ℂ))) = IGBlueprint.pt ((-(1 : ℝ) * x : ℝ) : ℂ)
    congr 1; simp

theorem fl_ray (σ : Side) : MapsTo (fl σ) (Side.left).physicalRay σ.physicalRay := by
  rintro z hz
  obtain ⟨x, hx, rfl⟩ := rayL hz
  rw [fl_real]
  refine ⟨_, ?_, rfl⟩
  show 0 < σ.sign * (-σ.sign * x)
  cases σ <;> simp [Side.sign] <;> linarith

theorem fl_ray' (σ : Side) : MapsTo (fl σ) σ.physicalRay (Side.left).physicalRay := by
  rintro _ ⟨x, hx, rfl⟩
  rw [fl_real]
  have h : 0 < σ.sign * x := hx
  exact mem_rayL (by linarith)

theorem cj_comp (σ : Side) (f g : SphereMap) : cj σ (f ∘ g) = cj σ f ∘ cj σ g := by
  funext z
  show fl σ (f (g (fl σ z))) = fl σ (f (fl σ (fl σ (g (fl σ z)))))
  rw [fl_fl]

theorem cj_id (σ : Side) : cj σ id = id := funext fun z => fl_fl σ z

theorem arg_refl {z : ℂ} (hz : z ∈ H) : (-(star z)).arg = Real.pi - z.arg := by
  have h0 : 0 < z.im := hz
  have h1 : z.arg ≠ Real.pi := (arg_mem hz).2.ne
  have h2 : (star z).arg = -z.arg := by
    rw [show star z = (starRingEnd ℂ) z from rfl, Complex.arg_conj, ite_eq_right h1]
  rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg (by simpa using h0), h2]; ring

theorem gd_mirror {f : SphereMap} (hf : Gd f) : Gd (cj .right f) ∧
    ∀ z ∈ H, localCoord (cj .right f) z = -(star (localCoord f (-(star z)))) := by
  have key : ∀ z ∈ H, localCoord (cj .right f) z = -(star (localCoord f (-(star z)))) := fun z hz => by
    show value (mirror (f (IGBlueprint.pt (-(star z))))) = _
    rw [(hf.coe (neg_star_mem hz)).2]; rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, key⟩
  · exact (fl_cont .right).comp_continuousOn (hf.cont.comp (fl_cont .right).continuousOn (fl_closed .right))
  · exact ((fl_inj .right).injOn.comp hf.inj (mapsTo_univ _ _)).comp (fl_inj .right).injOn (fl_closed .right)
  · exact ((fl_half .right).comp hf.maps).comp (fl_half .right)
  · refine DifferentiableOn.congr (f := fun z => star ((fun w => -(localCoord f (-w))) (star z))) (fun z hz => ?_)
      fun z hz => by rw [key z hz]; simp
    have h1 : DifferentiableAt ℂ (fun w => -(localCoord f (-w))) (star z) := by
      have h2 : DifferentiableAt ℂ (localCoord f) (-(star z)) :=
        hf.diff.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (neg_star_mem hz))
      exact (h2.comp (star z) differentiableAt_id.neg).neg
    have h3 := h1.star_star
    rw [star_star] at h3
    exact h3.differentiableWithinAt

/-- The children on the side `σ`. -/
theorem kd_side {l r : ℝ} {i : Ix} {c : Curve} {σ : Side} (hi : c ∈ oks l r i) (hs : i.1 = σ) :
    Lft (cj σ (kd l r i c)) ∧ ∀ z ∈ (Side.left).physicalRay, fl σ (cj σ (kd l r i c) z) ∉ c.trace := by
  have hp := hi.1.1
  have hside : (pk l r i.1 i.2 c).side = σ := hi.1.2.1.trans hs
  have hb : (pk l r i.1 i.2 c).base = kd l r i c '' σ.physicalRay := by
    rw [kd_eq hi]; unfold Pocket.base bank; rw [hside]
  have h1 := hp.2.2.2.2.2.1
  have h2 := hp.2.2.2.2.2.2.1
  rw [hb, hside] at h1
  rw [hb] at h2
  have hG := kd_gd (l := l) (r := r) i c
  refine ⟨?_, fun z hz h => ?_⟩
  · cases σ
    · exact (kd_lft hi hs).1
    · obtain ⟨g1, g2⟩ := gd_mirror hG
      refine ⟨g1, fun z hz => fl_ray' .right (h1 (mem_image_of_mem _ (fl_ray .right hz))), fun w hw => ?_⟩
      have h3 := (pocket_arg hp (neg_star_mem hw)).2 hside
      rw [← kd_eq hi, arg_refl hw] at h3
      rw [g2 w hw, arg_refl (hG.coe (neg_star_mem hw)).1]
      linarith
  · refine disjoint_left.1 h2 (mem_image_of_mem _ (fl_ray σ hz)) ?_
    rwa [show kd l r i c (fl σ z) = fl σ (cj σ (kd l r i c) z) from (fl_fl σ _).symm]

end CriticalFK.P201
