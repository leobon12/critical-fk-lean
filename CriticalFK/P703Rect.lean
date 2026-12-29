import CriticalFK.P703Tests
import CriticalFK.P350Main
import CriticalFK.P30Ten2
import CriticalFK.I01StatementsActualFamilies

/-! P703: `I01.ExactRectanglesConverge` (p. 149). Every subsequential limit of the coordinates is a
homeomorphism; two limits read the same rectangle, since both readings are squeezed by the
convergent rational tests. -/

noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P703
open CriticalFK.S15

section Deterministic
variable {f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere}

/-- Two subsequential limits read the same rectangle: one inequality. -/
theorem limit_le (htest : ∀ q k, ∃ c, Tendsto (fun n =>
      extremalLength (X := ST2.Sphere) roundArea (testFamily (f n) q k)) atTop (𝓝 c))
    {φ ψ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (hψ : Tendsto ψ atTop atTop)
    {g h : ST2.Sphere ≃ₜ ST2.Sphere} (hg : TendstoUniformly (fun n => f (φ n)) g atTop)
    (hh : TendstoUniformly (fun n => f (ψ n)) h atTop) (x : ℂ) {v : ℂ} (hv : v ≠ 0) {r L : ℝ}
    (hr : 0 < r) (hL : 0 < L) :
    S16.imageEL g (S16.rectangleFamily x r L v) ≤ S16.imageEL h (S16.rectangleFamily x r L v) := by
  let e : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he0 : ∀ m, 0 < e m := fun m => by positivity
  let r' : ℕ → ℝ := fun m => r * (1 + e m)
  let L' : ℕ → ℝ := fun m => L / (1 + e m) ^ 2
  have hr' : ∀ m, 0 < r' m := fun m => by have := he0 m; positivity
  have hL' : ∀ m, 0 < L' m := fun m => by have := he0 m; positivity
  have hrl : Tendsto r' atTop (𝓝 r) := by
    simpa using (he.const_add 1).const_mul r
  have hLl : Tendsto L' atTop (𝓝 L) := by
    have h2 : Tendsto (fun m => (1 + e m) ^ 2) atTop (𝓝 1) := by simpa using (he.const_add 1).pow 2
    have h3 := (tendsto_const_nhds (x := L)).div h2 one_ne_zero
    rw [div_one] at h3
    exact h3
  have key : ∀ m, S16.imageEL g (S16.rectangleFamily x (r' m) (L' m) v) ≤
      S16.imageEL h (S16.rectangleFamily x r L v) := fun m => by
    have h0 := he0 m
    obtain ⟨q, k, hqk⟩ := exists_test x hv (L := L) hr (r' := r' m) (by
      change r < r * (1 + e m); nlinarith) (hL' m) (by
      have e1 : r' m * L' m = r * L / (1 + e m) := by
        change r * (1 + e m) * (L / (1 + e m) ^ 2) = _; field_simp
      rw [e1, div_lt_iff₀ (by positivity)]
      nlinarith [mul_pos hr hL])
    obtain ⟨c, hc⟩ := htest q k
    have t1 := tendsto_imageEL hg x hv (fun _ => hr' m) (fun _ => hL' m) (hr' m) (hL' m)
      tendsto_const_nhds tendsto_const_nhds
    have t2 := tendsto_imageEL hh x hv (fun _ => hr) (fun _ => hL) hr hL
      tendsto_const_nhds tendsto_const_nhds
    exact (le_of_tendsto_of_tendsto' t1 (hc.comp hφ) fun n => (hqk _).1).trans
      (le_of_tendsto_of_tendsto' (hc.comp hψ) t2 fun n => (hqk _).2)
  exact le_of_tendsto' (tendsto_imageEL (f := fun _ => g) (g := g)
    (fun u hu => Eventually.of_forall fun _ y => refl_mem_uniformity hu) x hv hr' hL' hr hL hrl hLl)
    key

/-- **The readings of every rectangle converge.** -/
theorem rectangles_converge (hcomp : ∀ r : ℕ → ℕ, StrictMono r → ∃ s : ℕ → ℕ, StrictMono s ∧
      ∃ g : ST2.Sphere ≃ₜ ST2.Sphere, TendstoUniformly (fun n => f (r (s n))) g atTop)
    (htest : ∀ q k, ∃ c, Tendsto (fun n =>
      extremalLength (X := ST2.Sphere) roundArea (testFamily (f n) q k)) atTop (𝓝 c))
    (x : ℂ) {v : ℂ} (hv : v ≠ 0) {r L : ℝ} (hr : 0 < r) (hL : 0 < L) :
    ∃ c, Tendsto (fun n => S16.imageEL (f n) (S16.rectangleFamily x r L v)) atTop (𝓝 c) := by
  obtain ⟨s₀, hs₀, g₀, hg₀⟩ := hcomp id strictMono_id
  refine ⟨S16.imageEL g₀ (S16.rectangleFamily x r L v), tendsto_of_subseq_tendsto fun ns hns => ?_⟩
  obtain ⟨a, ha, hna⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨s, hs, g, hg⟩ := hcomp _ hna
  refine ⟨a ∘ s, ?_⟩
  have h1 := (hna.comp hs).tendsto_atTop
  have e : S16.imageEL g₀ (S16.rectangleFamily x r L v) =
      S16.imageEL g (S16.rectangleFamily x r L v) :=
    le_antisymm (limit_le htest hs₀.tendsto_atTop h1 hg₀ hg x hv hr hL)
      (limit_le htest h1 hs₀.tendsto_atTop hg hg₀ x hv hr hL)
  rw [e]
  exact tendsto_imageEL hg x hv (fun _ => hr) (fun _ => hL) hr hL
    tendsto_const_nhds tendsto_const_nhds

end Deterministic

/-- The rational tests of the exact experiment converge at almost every point. -/
theorem tests_converge {Ω : Type} [MeasurableSpace Ω] {x : I01.SpatialData Ω} {T : ℕ → ℝ}
    (hx : I01.IsEarlySpatialExtraction x T) : ∀ᵐ ω ∂x.law, ∀ q k, ∃ c, Tendsto (fun n =>
      extremalLength (X := ST2.Sphere) roundArea (testFamily (x.coordinate ω n) q k))
        atTop (𝓝 c) := by
  filter_upwards [hx.2.2.1.2.2] with ω hω q k
  exact ⟨_, (hω q k).1⟩

theorem ExactRectanglesConverge_of (hd : I01.ExactDensityBudgets)
    (hm : I01.ExactMarksOrientation) : I01.ExactRectanglesConverge := by
  intro Ω _ x T hT hx
  filter_upwards [hd Ω x T hT hx, hm Ω x T hx, tests_converge hx] with ω h1 h2 h3
  refine Eventually.of_forall fun z k N i => ?_
  have hcomp := (P350.U8_5a_of (x.coordinate ω) (x.finiteMarks ω) (x.marks ω) h1 h2.1 h2.2.1
    fun n => (h2.2.2 n).2).2.1
  have hv : S16.axis i ≠ 0 := norm_ne_zero_iff.1 (by rw [P30.norm_axis i]; exact one_ne_zero)
  obtain ⟨c, hc⟩ := rectangles_converge hcomp h3 z hv
    (r := 1 / ((k : ℝ) + 1)) (L := (N : ℝ) + 1) (by positivity) (by positivity)
  have e : S16.rectangleProfile (x.coordinate ω) z k N i = c := hc.limsup_eq
  rw [e]; exact hc

end CriticalFK.P703

#print axioms CriticalFK.P703.rectangles_converge
#print axioms CriticalFK.P703.ExactRectanglesConverge_of
