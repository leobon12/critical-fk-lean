import CriticalFK.P209Sides
import CriticalFK.S08DefsCuts
import IGBlueprint.Lib.N54_1FinMatch
import IGBlueprint.Lib.N77_3FinWide
import IGBlueprint.Lib.N11_4Access

/-! P639, part 3: topology of a welded sphere. Two closed disks are embedded with a common rim; the rim is the loop, and a simple arc
of the loop without its ends is open in the loop. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped Classical

namespace CriticalFK.P639
open S08

/-- An embedded closed disk with rim `S` and inner part `D`. -/
structure Cell (E : ℂ → Sph) (D S : Set Sph) : Prop where
  cont : ContinuousOn E (closedBall 0 1)
  inj : InjOn E (closedBall 0 1)
  inner : E '' ball 0 1 = D
  rim : E '' sphere 0 1 = S

variable {E E₀ E₁ : ℂ → Sph} {D D₀ D₁ S : Set Sph}

namespace Cell

theorem closed (h : Cell E D S) : E '' closedBall 0 1 = D ∪ S := by
  rw [← h.inner, ← h.rim, ← image_union, ball_union_sphere]

theorem isClosed (h : Cell E D S) : IsClosed (D ∪ S) := by
  rw [← h.closed]; exact ((isCompact_closedBall _ _).image_of_continuousOn h.cont).isClosed

theorem closure_sub (h : Cell E D S) : closure D ⊆ D ∪ S := closure_minimal subset_union_left h.isClosed

theorem disj (h : Cell E D S) : Disjoint D S := by
  rw [← h.inner, ← h.rim, Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
  have := h.inj (sphere_subset_closedBall hw) (ball_subset_closedBall hz) e
  subst this
  exact absurd (mem_sphere_zero_iff_norm.1 hw) (ne_of_lt (mem_ball_zero_iff.1 hz))

theorem conn (h : Cell E D S) : IsConnected D := by
  rw [← h.inner]
  exact ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩).image _ (h.cont.mono ball_subset_closedBall)

/-- The coordinate in the disk. -/
def inv (E : ℂ → Sph) : Sph → ℂ := Function.invFunOn E (closedBall 0 1)

theorem inv_cont (h : Cell E D S) : ContinuousOn (inv E) (D ∪ S) := by
  rw [← h.closed]
  exact Lib.N54_1Fin.inverse_cont (isCompact_closedBall _ _) h.cont h.inj

theorem inv_left (h : Cell E D S) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : inv E (E z) = z :=
  h.inj (Function.invFunOn_mem ⟨z, hz, rfl⟩) hz (Function.invFunOn_eq ⟨z, hz, rfl⟩)

theorem inv_right (h : Cell E D S) {q : Sph} (hq : q ∈ D ∪ S) : E (inv E q) = q := by
  rw [← h.closed] at hq; exact Function.invFunOn_eq hq

theorem inv_rim (h : Cell E D S) {q : Sph} (hq : q ∈ S) : ‖inv E q‖ = 1 := by
  rw [← h.rim] at hq
  obtain ⟨z, hz, rfl⟩ := hq
  rw [h.inv_left (sphere_subset_closedBall hz)]; exact mem_sphere_zero_iff_norm.1 hz

theorem inv_inner (h : Cell E D S) {q : Sph} (hq : q ∈ D) : inv E q ∈ ball (0 : ℂ) 1 := by
  rw [← h.inner] at hq
  obtain ⟨z, hz, rfl⟩ := hq
  rwa [h.inv_left (ball_subset_closedBall hz)]

end Cell

/-- The rim as a simple loop. -/
theorem rim_loop (h : Cell E D S) : ∃ a : ST3.Loop, a.IsSimple ∧ a.trace = S := by
  let k : ST3.LoopCircle → Circle := AddCircle.toCircle
  have hk : Function.Injective k := AddCircle.injective_toCircle one_ne_zero
  have hc : Continuous k := AddCircle.continuous_toCircle
  have hm : ∀ t, ((k t : Circle) : ℂ) ∈ sphere (0 : ℂ) 1 := fun t => mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)
  let η : ST3.ParametrizedLoop := ⟨fun t => E (k t : ℂ), h.cont.comp_continuous (continuous_subtype_val.comp hc)
    fun t => sphere_subset_closedBall (hm t)⟩
  have hη : Function.Injective η := fun s t e => hk (Circle.coe_injective
    (h.inj (sphere_subset_closedBall (hm s)) (sphere_subset_closedBall (hm t)) e))
  refine ⟨ST3.loopOf η, ⟨η, rfl, hη⟩, ?_⟩
  rw [ST3.trace_loopOf, ← h.rim]
  ext q
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨_, hm t, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨t, ht⟩ := (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).surjective ⟨z, mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 hz)⟩
    refine ⟨t, ?_⟩
    have : ((k t : Circle) : ℂ) = z := by
      have h1 := congrArg (fun c : Circle => (c : ℂ)) ht
      rwa [AddCircle.homeomorphCircle_apply] at h1
    show E (k t : ℂ) = E z
    rw [this]

/-- Two disjoint open cells with a common rim fill the sphere. -/
theorem fill (h₀ : Cell E₀ D₀ S) (h₁ : Cell E₁ D₁ S) (o₀ : IsOpen D₀) (o₁ : IsOpen D₁) (hd : Disjoint D₀ D₁) :
    D₀ ∪ D₁ = Sᶜ := by
  obtain ⟨a, ha, rfl⟩ := rim_loop h₀
  obtain ⟨x, hx⟩ := h₀.conn.nonempty
  obtain ⟨A, B, hAB⟩ := P209.exists_twoSides ha (x := x) fun hs => h₀.disj.le_bot ⟨hx, hs⟩
  -- an open cell in a side is the side
  have fullside : ∀ {E : ℂ → Sph} {D A : Set Sph}, Cell E D a.trace → IsOpen D → IsPreconnected A → Disjoint A a.trace → D ⊆ A → D = A := by
    intro E D A h ho hA hAS hDA
    refine hDA.antisymm (hA.subset_of_closure_inter_subset ho ?_ ?_)
    · obtain ⟨y, hy⟩ := h.conn.nonempty; exact ⟨y, hDA hy, hy⟩
    · rintro y ⟨h1, h2⟩
      exact (h.closure_sub h1).resolve_right fun h3 => hAS.le_bot ⟨h2, h3⟩
  have key : ∀ {E : ℂ → Sph} {D : Set Sph}, Cell E D a.trace → IsOpen D → D = A ∨ D = B := fun h ho =>
    (hAB.side_of h.conn.isPreconnected h.disj).imp (fullside h ho hAB.connA.isPreconnected hAB.disjA)
      (fullside h ho hAB.connB.isPreconnected hAB.symm.disjA)
  have ne : ∀ {C : Set Sph}, C.Nonempty → ¬ Disjoint C C := fun ⟨y, hy⟩ hh => hh.le_bot ⟨hy, hy⟩
  rw [← hAB.union]
  rcases key h₀ o₀ with rfl | rfl <;> rcases key h₁ o₁ with rfl | rfl
  · exact absurd hd (ne h₀.conn.nonempty)
  · rfl
  · exact union_comm _ _
  · exact absurd hd (ne h₀.conn.nonempty)

/-- The two sides of a loop: the rim is the trace. -/
theorem rim_eq {η : ST3.Loop} {E : Bool → ℂ → Sph} (h : ∀ b, Cell (E b) (sideDomain η b) S) (ho : ∀ b, IsOpen (sideDomain η b)) :
    S = η.trace ∧ sideDomain η false ∪ sideDomain η true = η.traceᶜ := by
  have hu : sideDomain η false ∪ sideDomain η true = η.traceᶜ := by
    have h1 := connectedComponentIn_subset η.traceᶜ (OnePoint.infty : ST3.Sphere)
    ext q
    simp only [sideDomain, ST3.loopInterior, mem_union, mem_compl_iff, Bool.false_eq_true, ite_false, ite_true]
    by_cases hq : q ∈ connectedComponentIn η.traceᶜ (OnePoint.infty : ST3.Sphere)
    · have := h1 hq; tauto
    · tauto
  have hd : Disjoint (sideDomain η false) (sideDomain η true) := by
    rw [Set.disjoint_left]
    intro q h1 h2
    simp only [sideDomain, ST3.loopInterior, mem_compl_iff, mem_union, Bool.false_eq_true, ite_false, ite_true] at h1 h2
    exact h1 (Or.inr h2)
  have hf := fill (h false) (h true) (ho _) (ho _) hd
  exact ⟨compl_injective (hf.symm.trans hu), hu⟩

/-! ## An arc without its ends is open in the rim -/

theorem uncayley_im {z : ℂ} (hz : z ≠ 1) : (S04.uncayley z).im = (1 - Complex.normSq z) / Complex.normSq (1 - z) :=
  Lib.N11_4.cayleyI_im hz

theorem uncayley_real {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) : S04.uncayley z = ((S04.uncayley z).re : ℂ) := by
  refine Complex.ext (by simp) ?_
  rw [uncayley_im h1, Complex.normSq_eq_norm_sq, hz]; simp

theorem uncayley_inj {z w : ℂ} (hz : z ≠ 1) (hw : w ≠ 1) (h : S04.uncayley z = S04.uncayley w) : z = w := by
  have e : ∀ {u : ℂ}, u ≠ 1 → S04.cayley (S04.uncayley u) = u := fun hu => QuantumZipper.CA.cayley_cayleyInv hu
  rw [← e hz, ← e hw, h]

theorem uncayley_contAt {z : ℂ} (hz : z ≠ 1) : ContinuousAt S04.uncayley z := by
  unfold S04.uncayley
  exact ContinuousAt.div (by fun_prop) (by fun_prop) (sub_ne_zero.2 hz.symm)

theorem arc_open (h : Cell E D S) {c : Curve} (hc : c.Simple) (hS : c.trace ⊆ S) {q : Sph} (hq : q ∈ c.openTrace) :
    ∃ O, IsOpen O ∧ q ∈ O ∧ O ∩ S ⊆ c.openTrace := by
  obtain ⟨t, ht, rfl⟩ := hq
  have mem : ∀ {s : ℝ}, s ∈ unitInterval → c.run s ∈ S := fun hs => hS ⟨_, hs, rfl⟩
  have h01 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  set u : ℝ → ℂ := fun s => Cell.inv E (c.run s) with hu
  have hun : ∀ {s : ℝ}, s ∈ unitInterval → ‖u s‖ = 1 := fun hs => h.inv_rim (mem hs)
  have hEu : ∀ {s : ℝ}, s ∈ unitInterval → E (u s) = c.run s := fun hs => h.inv_right (Or.inr (mem hs))
  have huc : ContinuousOn u unitInterval :=
    h.inv_cont.comp (Lib.N17_2Window.continuous_run c).continuousOn fun s hs => Or.inr (mem hs)
  have hui : InjOn u unitInterval := fun a ha b hb e => hc ha hb (by rw [← hEu ha, ← hEu hb, e])
  set ω : ℂ := (u 0)⁻¹ with hω
  have hu0 : u 0 ≠ 0 := norm_ne_zero_iff.1 (by rw [hun h01]; exact one_ne_zero)
  have hω1 : ‖ω‖ = 1 := by rw [hω, norm_inv, hun h01, inv_one]
  have hωne : ∀ {z : ℂ}, ω * z = 1 → z = u 0 := fun {z} hz => by
    rw [hω] at hz; field_simp at hz; exact hz
  set θ : ℂ → ℝ := fun z => (S04.uncayley (ω * z)).re with hθ
  have hθc : ContinuousOn θ {z | ω * z ≠ 1} := fun z hz =>
    (Complex.continuous_re.continuousAt.comp ((uncayley_contAt hz).comp (f := fun z => ω * z) (by fun_prop))).continuousWithinAt
  have hθi : ∀ {z w : ℂ}, ‖z‖ = 1 → ‖w‖ = 1 → ω * z ≠ 1 → ω * w ≠ 1 → θ z = θ w → z = w := fun {z w} hz hw h1 h2 e => by
    have e1 : S04.uncayley (ω * z) = S04.uncayley (ω * w) := by
      rw [uncayley_real (by rw [norm_mul, hω1, hz, one_mul]) h1, uncayley_real (by rw [norm_mul, hω1, hw, one_mul]) h2]
      exact congrArg _ e
    exact mul_left_cancel₀ (inv_ne_zero hu0) (uncayley_inj h1 h2 e1)
  obtain ⟨a, ha0, hat⟩ := exists_between ht.1
  obtain ⟨b, htb, hb1⟩ := exists_between ht.2
  have hI : Icc a b ⊆ unitInterval := fun s hs => ⟨ha0.le.trans hs.1, hs.2.trans hb1.le⟩
  have hne : ∀ s ∈ Icc a b, ω * u s ≠ 1 := fun s hs e =>
    absurd (hui (hI hs) h01 (hωne e)) (ne_of_gt (ha0.trans_le hs.1))
  have hβc : ContinuousOn (θ ∘ u) (Icc a b) := hθc.comp (huc.mono hI) hne
  have hβi : InjOn (θ ∘ u) (Icc a b) := fun s hs r hr e =>
    hui (hI hs) (hI hr) (hθi (hun (hI hs)) (hun (hI hr)) (hne s hs) (hne r hr) e)
  have hab : a ≤ b := (hat.trans htb).le
  have haI : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hbI : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have htI : t ∈ Icc a b := ⟨hat.le, htb.le⟩
  obtain ⟨p, r, hpr, hsub⟩ : ∃ p r : ℝ, θ (u t) ∈ Ioo p r ∧ Ioo p r ⊆ (θ ∘ u) '' Ioo a b := by
    rcases hβc.strictMonoOn_of_injOn_Icc' hab hβi with hm | hm
    · exact ⟨_, _, ⟨hm haI htI hat, hm htI hbI htb⟩, intermediate_value_Ioo hab hβc⟩
    · exact ⟨_, _, ⟨hm htI hbI htb, hm haI htI hat⟩, intermediate_value_Ioo' hab hβc⟩
  have hWo : IsOpen ({z : ℂ | ω * z ≠ 1} ∩ θ ⁻¹' Ioo p r) :=
    hθc.isOpen_inter_preimage (isOpen_ne_fun (by fun_prop) continuous_const) isOpen_Ioo
  set W := {z : ℂ | ω * z ≠ 1} ∩ θ ⁻¹' Ioo p r
  have hC : IsClosed (E '' (closedBall 0 1 \ W)) :=
    (((isCompact_closedBall _ _).diff hWo).image_of_continuousOn (h.cont.mono sdiff_subset)).isClosed
  refine ⟨(E '' (closedBall 0 1 \ W))ᶜ, hC.isOpen_compl, ?_, ?_⟩
  · rintro ⟨z, ⟨hz, hzW⟩, e⟩
    rw [← hEu (hI htI)] at e
    have := h.inj hz (by rw [mem_closedBall_zero_iff, hun (hI htI)]) e
    exact hzW (this ▸ ⟨hne t htI, hpr⟩)
  · rintro q ⟨hq, hqS⟩
    have e := h.inv_right (Or.inr hqS)
    have hn := h.inv_rim hqS
    have hzW : Cell.inv E q ∈ W := by
      by_contra hn'
      exact hq ⟨_, ⟨by rw [mem_closedBall_zero_iff, hn], hn'⟩, e⟩
    obtain ⟨s, hs, hse⟩ := hsub hzW.2
    have hs' := Ioo_subset_Icc_self hs
    have := hθi (hun (hI hs')) hn (hne s hs') hzW.1 hse
    refine ⟨s, ⟨ha0.trans hs.1, hs.2.trans hb1⟩, ?_⟩
    rw [← hEu (hI hs'), this, e]

end CriticalFK.P639
