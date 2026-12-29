import CriticalFK.P112Cut
import CriticalFK.P112Count

/-! P112: two accesses of one point make a Jordan curve; its two sides. -/
noncomputable section
open Set Filter Topology IGBlueprint
open QuantumZipper.CA.Topo (HasLogOn)
open InteractingSLE.WangWu Lib.N78_Dec
namespace CriticalFK.P112
open CriticalFK.S05

variable {U : Set ℂ} {F : ℂ → ℂ} {x₁ x₂ : ℝ} {P : ℂ}

theorem Cht.near (h : Cht U F) {a b y : ℝ} (hy : y ∈ Ioo a b) {O : Set ℂ} (hO : IsOpen O)
    (hyO : F (cis y) ∈ O) : ∃ z ∈ sector a b, F z ∈ O := by
  have ht : Tendsto (fun r : ℝ => (r : ℂ) * cis y) (𝓝[<] 1) (𝓝[Metric.closedBall 0 1] (cis y)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h3 : Tendsto (fun r : ℝ => (r : ℂ) * cis y) (𝓝 1) (𝓝 (((1 : ℝ) : ℂ) * cis y)) :=
        (Continuous.tendsto (by fun_prop) 1)
      rw [Complex.ofReal_one, one_mul] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with r hr
      exact Metric.ball_subset_closedBall (rad_mem ⟨hr.1.le, hr.2⟩)
  have h4 := ((h.cont (cis y) (by simp [norm_cis])).tendsto.comp ht).eventually (hO.mem_nhds hyO)
  obtain ⟨r, hr, hr'⟩ := (h4.and (Ioo_mem_nhdsLT (zero_lt_one (α := ℝ)))).exists
  exact ⟨_, ⟨(r, y), ⟨hr', hy⟩, rfl⟩, hr⟩

/-- Two accesses of the point `P`. -/
structure Two (U : Set ℂ) (F : ℂ → ℂ) (x₁ x₂ : ℝ) (P : ℂ) : Prop where
  h : Cht U F
  h12 : x₁ < x₂
  h21 : x₂ < x₁ + 2 * Real.pi
  e1 : F (cis x₁) = P
  e2 : F (cis x₂) = P

def loop (F : ℂ → ℂ) (x₁ x₂ : ℝ) : Set ℂ := range (rad F x₁) ∪ range (rad F x₂)

theorem Cht.rc (h : Cht U F) (x : ℝ) : Continuous (rad F x) :=
  rad_cont (h.cont.mono Metric.ball_subset_closedBall) (h.cont _ (by simp [norm_cis]))

namespace Two
variable (w : Two U F x₁ x₂ P)
include w

theorem offP : P ∉ F '' Metric.ball 0 1 := by
  rw [w.h.bij.image_eq, ← w.e1]; exact w.h.off (norm_cis _)

theorem swap : Two U F x₂ (x₁ + 2 * Real.pi) P :=
  ⟨w.h, w.h21, by linarith [w.h12], w.e2, by rw [cis_add_turn, w.e1]⟩

theorem cpt : IsCompact (loop F x₁ x₂) := (isCompact_range (w.h.rc _)).union (isCompact_range (w.h.rc _))

theorem sub {z : ℂ} (hz : z ∈ loop F x₁ x₂) : z = P ∨ z ∈ U := by
  have key : ∀ x, F (cis x) = P → ∀ z ∈ range (rad F x), z = P ∨ z ∈ U := by
    rintro x hx _ ⟨s, rfl⟩
    rcases s.2.2.eq_or_lt with h | h
    · have h1 : s = 1 := Subtype.ext h
      exact Or.inl (by rw [h1, rad_one, hx])
    · exact Or.inr (w.h.bij.mapsTo (rad_mem ⟨s.2.1, h⟩))
  exact hz.elim (key x₁ w.e1 z) (key x₂ w.e2 z)

theorem off_loop {S : Set ℂ} (hS : Disjoint S U) (hP : P ∉ S) : S ⊆ (loop F x₁ x₂)ᶜ := fun _ hz hz' =>
  (w.sub hz').elim (fun k => hP (k ▸ hz)) fun k => disjoint_left.1 hS hz k

theorem offA : F '' sector x₁ x₂ ⊆ (loop F x₁ x₂)ᶜ :=
  subset_compl_iff_disjoint_right.2 (sector_off w.h.bij.injOn w.h12 w.h21 w.e1 w.e2 w.offP).1
theorem offB : F '' sector x₂ (x₁ + 2 * Real.pi) ⊆ (loop F x₁ x₂)ᶜ :=
  subset_compl_iff_disjoint_right.2 (sector_off w.h.bij.injOn w.h12 w.h21 w.e1 w.e2 w.offP).2

theorem secConn (a b : ℝ) : IsPreconnected (F '' sector a b) :=
  (sector_conn a b).image _ ((w.h.cont.mono Metric.ball_subset_closedBall).mono (sector_ball a b))

/-- **The two sectors lie on different sides.** -/
theorem sides {C : Set ℂ} (hC : IsPreconnected C) (hCo : C ⊆ (loop F x₁ x₂)ᶜ) {a b : ℂ}
    (ha : a ∈ sector x₁ x₂) (hb : b ∈ sector x₂ (x₁ + 2 * Real.pi)) (haC : F a ∈ C) (hbC : F b ∈ C) :
    False := by
  have hjor : LQGMetric.JordanMap.IsJordanCurve (loop F x₁ x₂) :=
    jordan_rad (w.h.cont.mono Metric.ball_subset_closedBall) w.h.bij.injOn w.h12 w.h21
      (w.h.cont _ (by simp [norm_cis])) (w.h.cont _ (by simp [norm_cis])) w.e1 w.e2 w.offP
  set J := loop F x₁ x₂
  set E := (F '' sector x₁ x₂ ∪ C) ∪ F '' sector x₂ (x₁ + 2 * Real.pi) with hE
  have hEc : IsPreconnected E :=
    ((w.secConn _ _).union (F a) (mem_image_of_mem F ha) haC hC).union (F b) (Or.inr hbC)
      (mem_image_of_mem F hb) (w.secConn _ _)
  have hEJ : E ⊆ Jᶜ := union_subset (union_subset w.offA hCo) w.offB
  have hball : F '' Metric.ball 0 1 ⊆ E ∪ J := by
    rintro _ ⟨z, hz, rfl⟩
    rcases ball_cover (x₁ := x₁) (x₂ := x₂) hz with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | h | h
    · exact Or.inr (Or.inl ⟨⟨s, hs.1, hs.2.le⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨⟨s, hs.1, hs.2.le⟩, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨z, h, rfl⟩))
    · exact Or.inl (Or.inr ⟨z, h, rfl⟩)
  have key : ∀ A B : Set ℂ, Disjoint A B → Jᶜ = A ∪ B → frontier B = J → E ⊆ A → False := by
    intro A B hAB hun hfr hEA
    have h0 : F 0 ∈ closure B := by
      refine frontier_subset_closure ?_
      rw [hfr]
      exact Or.inl ⟨0, rad_zero F x₁⟩
    obtain ⟨z, hz, hzB⟩ := mem_closure_iff.1 h0 (F '' Metric.ball 0 1)
      (by rw [w.h.bij.image_eq]; exact w.h.uo)
      ⟨0, Metric.mem_ball_self one_pos, rfl⟩
    rcases hball hz with h | h
    · exact disjoint_left.1 hAB (hEA h) hzB
    · exact (hun ▸ (Or.inr hzB : z ∈ A ∪ B) : z ∈ Jᶜ) h
  have hun := compl_eq_jordanIn_union_jordanOut J
  have hdis := disjoint_jordanIn_jordanOut J
  have hsub : E ⊆ jordanIn J ∪ jordanOut J := hun ▸ hEJ
  have hn : F a ∈ E := Or.inl (Or.inr haC)
  rcases hsub hn with h | h
  · exact key _ _ hdis hun (frontier_jordanOut hjor)
      (hEc.subset_left_of_subset_union (isOpen_jordanIn hjor) (isOpen_jordanOut hjor) hdis hsub ⟨_, hn, h⟩)
  · exact key _ _ hdis.symm (by rw [union_comm]; exact hun) (frontier_jordanIn hjor)
      (hEc.subset_right_of_subset_union (isOpen_jordanIn hjor) (isOpen_jordanOut hjor) hdis hsub ⟨_, hn, h⟩)

end Two

/-- A function on a compact set goes down along a map if it is constant on the fibres. -/
theorem push {X : Type*} [TopologicalSpace X] [T2Space X] {Q : Set X} (hQ : IsCompact Q) {f l : X → ℂ}
    (hf : ContinuousOn f Q) (hl : ContinuousOn l Q) (h : ∀ x ∈ Q, ∀ y ∈ Q, f x = f y → l x = l y) :
    ∃ L : ℂ → ℂ, ContinuousOn L (f '' Q) ∧ ∀ x ∈ Q, L (f x) = l x := by
  classical
  set L : ℂ → ℂ := fun z => if k : ∃ x ∈ Q, f x = z then l k.choose else 0 with hL
  have h1 : ∀ x ∈ Q, L (f x) = l x := fun x hx => by
    have k : ∃ y ∈ Q, f y = f x := ⟨x, hx, rfl⟩
    simp only [hL]
    rw [dite_eq_left k]
    exact h _ k.choose_spec.1 _ hx k.choose_spec.2
  refine ⟨L, continuousOn_iff_isClosed.2 fun A hA => ⟨f '' (Q ∩ l ⁻¹' A), ?_, ?_⟩, h1⟩
  · have h2 : IsCompact (Q ∩ l ⁻¹' A) :=
      hQ.of_isClosed_subset (hl.preimage_isClosed_of_isClosed hQ.isClosed hA) inter_subset_left
    exact (h2.image_of_continuousOn (hf.mono inter_subset_left)).isClosed
  · ext z
    constructor
    · rintro ⟨hz, x, hx, rfl⟩
      exact ⟨⟨x, ⟨hx, by rw [mem_preimage, ← h1 x hx]; exact hz⟩, rfl⟩, x, hx, rfl⟩
    · rintro ⟨⟨x, ⟨hx, hxA⟩, rfl⟩, k⟩
      exact ⟨by rw [mem_preimage, h1 x hx]; exact hxA, k⟩

end CriticalFK.P112
