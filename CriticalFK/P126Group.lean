import QuantumZipper.Proofs.Complex.BasicsMontel
import QuantumZipper.Proofs.Complex.BasicsHurwitz
import QuantumZipper.Proofs.Complex.KoebeDistortion
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! The conformal automorphisms of a connected open set of the plane form a locally compact group with
countable base; its Haar measure gives a measure on the automorphisms which has no larger null sets after
composition with a fixed automorphism. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace CriticalFK.P126
open QuantumZipper.CA QuantumZipper.CA.Koebe

/-! ### Normal families of injective maps -/

section Seq
variable {C : Set ℂ} {F : ℕ → ℂ → ℂ} {z₀ : ℂ} {r : ℝ}

theorem loc_bdd (hC : IsOpen C) (hc : IsPreconnected C) (hd : ∀ n, DifferentiableOn ℂ (F n) C) (hi : ∀ n, InjOn (F n) C)
    (hr : 0 < r) (hb : Metric.closedBall z₀ r ⊆ C) (hF : ∀ n, ∀ z ∈ Metric.closedBall z₀ r, dist (F n z) z ≤ r / 4) :
    ∀ K ⊆ C, IsCompact K → ∃ M, ∀ n, ∀ z ∈ K, ‖F n z‖ ≤ M := by
  set S : Set ℂ := {z | ∃ ρ > 0, ∃ M, ∀ n, ∀ w ∈ Metric.ball z ρ, ‖F n w‖ ≤ M} with hS
  have hSo : IsOpen S := Metric.isOpen_iff.2 fun z ⟨ρ, hρ, M, hM⟩ => ⟨ρ / 2, half_pos hρ, fun w hw =>
    ⟨ρ / 2, half_pos hρ, M, fun n v hv => hM n v (Metric.mem_ball.2 (by
      have := dist_triangle v w z; have := Metric.mem_ball.1 hw; have := Metric.mem_ball.1 hv; linarith))⟩⟩
  have h0 : z₀ ∈ S := ⟨r, hr, ‖z₀‖ + r + r / 4, fun n w hw => by
    have h1 := hF n w (Metric.ball_subset_closedBall hw)
    have h2 := Metric.mem_ball.1 hw
    rw [dist_eq_norm] at h1 h2
    calc ‖F n w‖ = ‖(F n w - w) + (w - z₀) + z₀‖ := by congr 1; ring
      _ ≤ ‖F n w - w‖ + ‖w - z₀‖ + ‖z₀‖ := norm_add₃_le
      _ ≤ _ := by linarith⟩
  have hCS : C ⊆ S := by
    refine hc.subset_of_closure_inter_subset hSo ⟨z₀, hb (Metric.mem_closedBall_self hr.le), h0⟩ fun z ⟨hz, hzC⟩ => ?_
    obtain ⟨R, hR, hRC⟩ := Metric.isOpen_iff.1 hC z hzC
    obtain ⟨w, ⟨ρ, hρ, M, hM⟩, hw⟩ := Metric.mem_closure_iff.1 hz (R / 8) (by positivity)
    have hs : Metric.ball w (R / 2) ⊆ C := fun v hv => hRC (Metric.mem_ball.2 (by
      have := dist_triangle v w z; have := Metric.mem_ball.1 hv; rw [dist_comm] at hw; linarith))
    set σ := min ρ (R / 2) / 2 with hσ
    have hσ0 : 0 < σ := by positivity
    have hσ1 : σ < ρ := by have := min_le_left ρ (R / 2); have : 0 < min ρ (R / 2) := by positivity
                           linarith
    have hσ2 : σ < R / 2 := by have := min_le_right ρ (R / 2); have : 0 < min ρ (R / 2) := by positivity
                               linarith
    have hD : ∀ n, ‖deriv (F n) w‖ ≤ M / σ := fun n =>
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hσ0
        (((hd n).mono ((Metric.closedBall_subset_ball hσ2).trans hs)).diffContOnCl_ball subset_rfl)
        fun v hv => hM n v (Metric.closedBall_subset_ball hσ1 (Metric.sphere_subset_closedBall hv))
    refine ⟨R / 8, by positivity, koebeGrowthConst * (R / 2) * (M / σ) + M, fun n v hv => ?_⟩
    have h1 := norm_sub_le_growth (w := v) ((hd n).mono hs) ((hi n).mono hs) (half_pos hR) (by
      have := dist_triangle v z w; have := Metric.mem_ball.1 hv; linarith)
    have h2 : koebeGrowthConst * (R / 2) * ‖deriv (F n) w‖ ≤ koebeGrowthConst * (R / 2) * (M / σ) :=
      mul_le_mul_of_nonneg_left (hD n) (mul_nonneg koebeGrowthConst_pos.le (by positivity))
    have h3 := hM n w (Metric.mem_ball_self hρ)
    calc ‖F n v‖ = ‖(F n v - F n w) + F n w‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  intro K hKC hK
  refine hK.induction_on (p := fun s => ∃ M, ∀ n, ∀ z ∈ s, ‖F n z‖ ≤ M) ⟨0, fun _ _ h => absurd h (notMem_empty _)⟩
    (fun s t hst ⟨M, hM⟩ => ⟨M, fun n z hz => hM n z (hst hz)⟩) (fun s t ⟨M, hM⟩ ⟨M', hM'⟩ => ⟨max M M', fun n z hz =>
      hz.elim (fun h => (hM n z h).trans (le_max_left _ _)) fun h => (hM' n z h).trans (le_max_right _ _)⟩) fun z hz => ?_
  obtain ⟨ρ, hρ, M, hM⟩ := hCS (hKC hz)
  exact ⟨Metric.ball z ρ, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hρ), M, hM⟩

theorem seq_lim (hC : IsOpen C) (hc : IsPreconnected C) (hd : ∀ n, DifferentiableOn ℂ (F n) C) (hi : ∀ n, InjOn (F n) C)
    (hm : ∀ n, MapsTo (F n) C C)
    (hr : 0 < r) (hb : Metric.closedBall z₀ r ⊆ C) (hF : ∀ n, ∀ z ∈ Metric.closedBall z₀ r, dist (F n z) z ≤ r / 4) :
    ∃ (φ : ℕ → ℕ) (f : ℂ → ℂ), StrictMono φ ∧ DifferentiableOn ℂ f C ∧ MapsTo f C C ∧
      TendstoLocallyUniformlyOn (fun k => F (φ k)) f atTop C := by
  obtain ⟨φ, f, hφ, hf, hl⟩ := montel hC hd (loc_bdd hC hc hd hi hr hb hF)
  refine ⟨φ, f, hφ, hf, fun z hz => ?_, hl⟩
  have hcl : ∀ w ∈ Metric.closedBall z₀ r, dist (f w) w ≤ r / 4 := fun w hw =>
    le_of_tendsto ((hl.tendsto_at (hb hw)).dist tendsto_const_nhds) (Eventually.of_forall fun n => hF _ w hw)
  have hnc : ¬ ∃ c, EqOn f (fun _ => c) C := by
    rintro ⟨c, h⟩
    have m1 : z₀ ∈ Metric.closedBall z₀ r := Metric.mem_closedBall_self hr.le
    have m2 : z₀ + (r : ℂ) ∈ Metric.closedBall z₀ r := by simp [abs_of_pos hr]
    have h1 := hcl _ m1
    have h2 := hcl _ m2
    rw [h (hb m1)] at h1; rw [h (hb m2)] at h2
    have h3 : dist z₀ (z₀ + (r : ℂ)) = r := by simp [abs_of_pos hr]
    have h4 := dist_triangle_left z₀ (z₀ + (r : ℂ)) c
    rw [h3] at h4
    simp only at h1 h2
    linarith
  by_contra hw
  obtain ⟨n, z', hz', -, h⟩ := (hurwitz_eventually_exists_eq hC (fun n => hd (φ n)) hl hz rfl
    (not_eventually_eq_of_not_const hC hc hf hnc hz) one_pos).exists
  exact hw (h ▸ hm _ hz')

end Seq

/-! ### The group -/

/-- Continuous maps of `C` into itself, with composition. -/
def EndC (C : Set ℂ) : Type := C(C, C)

variable {C : Set ℂ}

instance : TopologicalSpace (EndC C) := inferInstanceAs (TopologicalSpace C(C, C))
instance : T2Space (EndC C) := inferInstanceAs (T2Space C(C, C))
instance : Monoid (EndC C) where
  mul f g := ContinuousMap.comp f g
  one := ContinuousMap.id C
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

/-- The map itself. -/
def EndC.fn (f : EndC C) : C(C, C) := f

theorem EndC.mul_fn (f g : EndC C) (z : C) : (f * g).fn z = f.fn (g.fn z) := rfl

instance [LocallyCompactSpace C] : ContinuousMul (EndC C) :=
  ⟨(ContinuousMap.continuous_comp' (X := C) (Y := C) (Z := C)).comp continuous_swap⟩
instance [LocallyCompactSpace C] : SecondCountableTopology (EndC C) := inferInstanceAs (SecondCountableTopology C(C, C))

/-- The map on the plane. -/
def EndC.ext (f : EndC C) (z : ℂ) : ℂ := by classical exact if h : z ∈ C then (f.fn ⟨z, h⟩ : ℂ) else z

theorem EndC.ext_eq (f : EndC C) {z : ℂ} (h : z ∈ C) : f.ext z = f.fn ⟨z, h⟩ := by simp [EndC.ext, h]

theorem EndC.ext_mem (f : EndC C) {z : ℂ} (h : z ∈ C) : f.ext z ∈ C := by rw [f.ext_eq h]; exact (f.fn _).2

theorem EndC.ext_mul (f g : EndC C) {z : ℂ} (h : z ∈ C) : (f * g).ext z = f.ext (g.ext z) := by
  rw [ext_eq _ h, f.ext_eq (g.ext_mem h), EndC.mul_fn]; congr 2; exact Subtype.ext (g.ext_eq h).symm

theorem EndC.ext_one {z : ℂ} (h : z ∈ C) : (1 : EndC C).ext z = z := by rw [ext_eq _ h]; rfl

/-- The conformal automorphisms. -/
def Aut (C : Set ℂ) : Subgroup (EndC C)ˣ where
  carrier := {u | DifferentiableOn ℂ u.1.ext C ∧ DifferentiableOn ℂ (u⁻¹).1.ext C}
  mul_mem' := fun {u v} hu hv => ⟨(hu.1.comp hv.1 fun _ => v.1.ext_mem).congr fun z hz => u.1.ext_mul v.1 hz, by
    rw [mul_inv_rev]
    exact (hv.2.comp hu.2 fun _ => (u⁻¹).1.ext_mem).congr fun z hz => (v⁻¹).1.ext_mul (u⁻¹).1 hz⟩
  one_mem' := ⟨differentiableOn_id.congr fun z hz => EndC.ext_one hz, by
    rw [inv_one]; exact differentiableOn_id.congr fun z hz => EndC.ext_one hz⟩
  inv_mem' := fun {u} hu => ⟨hu.2, by rw [inv_inv]; exact hu.1⟩

theorem inv_ext (u : (EndC C)ˣ) {z : ℂ} (h : z ∈ C) : (u⁻¹).1.ext (u.1.ext z) = z := by
  rw [← EndC.ext_mul _ _ h, Units.inv_mul]; exact EndC.ext_one h

theorem ext_inv (u : (EndC C)ˣ) {z : ℂ} (h : z ∈ C) : u.1.ext ((u⁻¹).1.ext z) = z := by
  rw [← EndC.ext_mul _ _ h, Units.mul_inv]; exact EndC.ext_one h

theorem inj_ext (u : (EndC C)ˣ) : InjOn u.1.ext C := fun z hz w hw h => by rw [← inv_ext u hz, h, inv_ext u hw]

/-- Locally uniform limits in `C(C, C)`. -/
theorem tendsto_end [LocallyCompactSpace C] {u : ℕ → EndC C} {f : ℂ → ℂ} (hC : IsOpen C) (hf : DifferentiableOn ℂ f C) (hm : MapsTo f C C)
    (hl : TendstoLocallyUniformlyOn (fun k => (u k).ext) f atTop C) :
    ∃ g : EndC C, Tendsto u atTop (𝓝 g) ∧ DifferentiableOn ℂ g.ext C := by
  let g : C(C, C) := ⟨fun z => ⟨f z, hm z.2⟩, (hf.continuousOn.domRestrict).subtype_mk _⟩
  refine ⟨g, ?_, hf.congr fun z hz => EndC.ext_eq (g : EndC C) hz⟩
  refine ContinuousMap.tendsto_of_tendstoLocallyUniformly (F := fun k => (u k).fn) ?_
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε x
  obtain ⟨t, ht, H⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 hl ε hε x x.2
  refine ⟨(↑) ⁻¹' t, ?_, ?_⟩
  · rw [nhdsWithin_eq_nhds.2 (hC.mem_nhds x.2)] at ht
    exact continuous_subtype_val.continuousAt.preimage_mem_nhds ht
  · filter_upwards [H] with n hn y hy
    have := hn y hy
    rwa [(u n).ext_eq y.2] at this

end CriticalFK.P126
