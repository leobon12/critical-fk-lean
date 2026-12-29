import CriticalFK.P201EvF

/-! P201: **if the line of a node stays near to a boundary ray with a small image, then all children on
this side have a small image** (maximum principle). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib.N5_3Fin (shore)
open IGBlueprint.Lib.N6_6Region (closed_cases)
open scoped ENNReal Classical
namespace CriticalFK.P201
open CriticalFK.P25 hiding Typed

variable {T : Tr} {τ : Nd → Ty} {B : ℝ}

theorem oo (σ : Side) : σ.opp.opp = σ := by cases σ <;> rfl

/-- The boundary of a child on the side `σ` of a line which does not touch the other side. -/
theorem kid_bdy {l r : ℝ} {i : Ix} {c : Curve} (hi : c ∈ oks l r i) {σ : Side} (hs : i.1 = σ)
    (hm : Disjoint (kd l r i c '' closure half) (shore σ.opp)) {x : Sph} (hx : x ∈ closure half) (hxh : x ∉ half) :
    (∃ w ∈ Lp c, kd l r i c x = IGBlueprint.pt w) ∨ kd l r i c x ∈ shore σ := by
  have hG := kd_gd (l := l) (r := r) i c
  have hp := hi.1.1
  have hy : kd l r i c x ∈ closure half := maps_cl hG hx
  by_cases hyh : kd l r i c x ∈ half
  · left
    obtain ⟨w, hw, e⟩ := hyh
    refine ⟨w, ⟨hw, ?_⟩, e.symm⟩
    show IGBlueprint.pt w ∈ c.trace
    rw [e]
    have hcl : kd l r i c x ∈ closure (onSphere (pk l r i.1 i.2 c).dom) := by
      rw [kd_eq hi]; exact (cl_image hp).subset (mem_image_of_mem _ hx)
    rcases closed_cases hp hcl with h | h | ⟨t, -, h⟩
    · exfalso
      rw [← IGBlueprint.Lib.N9_8.image_half hp, ← kd_eq hi] at h
      obtain ⟨x', hx', e'⟩ := h
      exact hxh (hG.inj (subset_closure hx') hx e' ▸ hx')
    · exfalso
      have h1 := hp.2.2.2.2.2.1 h
      exact MoT.S12G.shore_not_half (subset_closure h1 : _ ∈ shore _) (e ▸ ⟨w, hw, rfl⟩)
    · rw [← h]; exact IGBlueprint.Lib.N9_8.run_mem_trace c t
  · right
    rcases half_cases hy hyh σ with h | h
    · exact h
    · exact absurd h (disjoint_left.1 hm (mem_image_of_mem _ hx))

/-- The maximum principle for the image of a chart. -/
theorem max_chart {f : SphereMap} (hf : Gd f) {p : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hb : ∀ x ∈ closure half, x ∉ half → dist (cayley (f x)) p ≤ R) : ∀ z ∈ V f, dist (F0 z) p ≤ R := by
  have hc : ContinuousOn (fun x => cayley (f x)) (closure half) :=
    MoT.S26TR7.continuousOn_cayley.comp hf.cont fun _ hx => maps_cl hf hx
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  obtain ⟨x₀, hx₀, hm⟩ := hK.exists_isMaxOn ⟨_, pt_cl (show (0 : ℝ) ≤ (0 : ℂ).im by simp)⟩
    (continuous_dist.comp_continuousOn (hc.prodMk (continuousOn_const (c := p))))
  have hmax : dist (cayley (f x₀)) p ≤ R := by
    by_cases hx : x₀ ∈ half
    swap
    · exact hb x₀ hx₀ hx
    by_contra hcon
    obtain ⟨z, hz, rfl⟩ := hx
    have hO : IsOpen (F0 '' V f) := Disc.isOpen_image hf.V_open (F0_diff.mono hf.V_sub) (F0_inj.mono hf.V_sub)
    set m := cayley (f (IGBlueprint.pt z)) with hmd
    have hmO : m ∈ F0 '' V f := ⟨_, ⟨z, hz, rfl⟩, Fn_eq hf hz⟩
    have hmp : 0 < dist m p := lt_of_le_of_lt hR (not_le.1 hcon)
    have ht : Tendsto (fun ε : ℝ => m + (ε : ℂ) * (m - p)) (𝓝[>] 0) (𝓝 m) := by
      have h1 : Continuous fun ε : ℝ => m + (ε : ℂ) * (m - p) := by fun_prop
      have h2 := h1.tendsto 0
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    obtain ⟨ε, h1, h2⟩ := ((ht.eventually (hO.mem_nhds hmO)).and self_mem_nhdsWithin).exists
    have h2 : 0 < ε := h2
    obtain ⟨_, ⟨w, hw, rfl⟩, e⟩ := h1
    have h3 : dist (cayley (f (IGBlueprint.pt w))) p ≤ dist m p := hm (subset_closure ⟨w, hw, rfl⟩)
    rw [← Fn_eq hf hw, show Fn f w = _ from e, dist_eq_norm, dist_eq_norm,
      show m + (ε : ℂ) * (m - p) - p = ((1 + ε : ℝ) : ℂ) * (m - p) by push_cast; ring, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h3
    rw [dist_eq_norm] at hmp
    nlinarith
  rintro _ ⟨z, hz, rfl⟩
  have h1 : dist (cayley (f (IGBlueprint.pt z))) p ≤ dist (cayley (f x₀)) p := hm (subset_closure ⟨z, hz, rfl⟩)
  rw [← Fn_eq hf hz] at h1
  exact h1.trans hmax

/-- **The children on the side of the ray are small.** -/
theorem pocket_small (h : T.Ok B) {ω : Om} {ν : Nd} {l r : ℝ} (hok : ∀ i, (T.S ν).ok i = oks l r i)
    (hkid : ∀ i, (T.S ν).kid i = kd l r i) {σ : Side} (hm : Miss (T.S ν) σ.opp (ω ν)) {i : Ix} (hi : i.1 = σ)
    (hex : ω ∈ T.ex (i :: ν)) {ρ δ : ℝ} (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ) (hfar : ¬ FarE T σ ρ ω ν)
    (hray : ∀ u u' : ℝ, 0 < σ.sign * u → 0 < σ.sign * u' → dist (Gb (T.ch ν ω) u) (Gb (T.ch ν ω) u') ≤ δ) :
    ∀ z ∈ V (T.ch (i :: ν) ω), ∀ z' ∈ V (T.ch (i :: ν) ω), ‖F0 z - F0 z'‖ ≤ 2 * (ρ + δ) := by
  have hσ : 0 < σ.sign * σ.sign := by cases σ <;> simp [Side.sign]
  set p₀ := Gb (T.ch ν ω) σ.sign with hp0
  have hc : ω ν ∈ oks l r i := by rw [← hok]; exact hex.2
  have hm' : Disjoint (kd l r i (ω ν) '' closure half) (shore σ.opp) := by
    rw [← hkid]; exact hm i hex.2 (by rw [hi, oo])
  have hG := h.gd ν ω
  have key : ∀ x ∈ closure half, x ∉ half → dist (cayley (T.ch (i :: ν) ω x)) p₀ ≤ ρ + δ := by
    intro x hx hxh
    show dist (cayley (T.ch ν ω ((T.S ν).kid i (ω ν) x))) p₀ ≤ ρ + δ
    rw [hkid]
    rcases kid_bdy hc hi hm' hx hxh with ⟨w, hw, e⟩ | hs
    · rw [e]
      unfold FarE at hfar
      push Not at hfar
      obtain ⟨u, hu, h1⟩ := hfar w hw
      have h2 := hray u σ.sign hu hσ
      rw [← dist_eq_norm] at h1
      exact (dist_triangle _ (Gb (T.ch ν ω) u) _).trans (add_le_add h1.le h2)
    · have hcont : ContinuousOn (fun y => cayley (T.ch ν ω y)) (closure σ.physicalRay) :=
        (MoT.S26TR7.continuousOn_cayley.comp hG.cont fun _ hx => maps_cl hG hx).mono
          (IGBlueprint.Lib.N5_3Fin.shore_subset (σ := σ))
      have h1 : (fun y => cayley (T.ch ν ω y)) '' σ.physicalRay ⊆ closedBall p₀ δ := by
        rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact hray u σ.sign hu hσ
      have h2 := closure_minimal h1 isClosed_closedBall (hcont.image_closure (mem_image_of_mem _ hs))
      exact (mem_closedBall.1 h2).trans (by linarith)
  have hmax := max_chart (h.gd (i :: ν) ω) (by linarith : 0 ≤ ρ + δ) key
  intro z hz z' hz'
  rw [← dist_eq_norm]
  have := dist_triangle_right (F0 z) (F0 z') p₀
  linarith [hmax z hz, hmax z' hz']

end CriticalFK.P201
