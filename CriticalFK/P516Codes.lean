import CriticalFK.I01StatementsRawBuffers
import Mathlib.Topology.Instances.Rat

noncomputable section
open Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P516
open S15 I01

theorem rational_centers_dense :
    DenseRange (fun p : ℚ × ℚ => (pt ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) : ST1.Sphere)) := by
  have h : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have hc := Complex.equivRealProdCLM.symm.surjective.denseRange.comp h
    Complex.equivRealProdCLM.symm.continuous
  have hp := OnePoint.denseRange_coe.comp hc OnePoint.continuous_coe
  convert hp using 1
  ext p
  congr 1
  apply Complex.ext <;> simp

theorem finite_positive_lower {α : Type*} (F : Finset α) (r : α → ℝ)
    (hr : ∀ a ∈ F, 0 < r a) : ∃ δ > 0, ∀ a ∈ F, δ ≤ r a := by
  induction F using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert a F ha ih =>
    obtain ⟨δ, hδ, hF⟩ := ih (fun b hb => hr b (Finset.mem_insert_of_mem hb))
    refine ⟨min δ (r a), lt_min hδ (hr a (Finset.mem_insert_self _ _)), ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hF b hb)

/-- Rational-ball codes cover a compact set inside an open set, with one positive
margin valid for every smaller buffer. No measurable choice is needed. -/
theorem region_sandwich {K U : Set ST1.Sphere} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ c : RegionCode, ∃ δ > 0, ∀ s : ℝ, 0 ≤ s → s ≤ δ →
      K ⊆ region c s ∧ region c s ⊆ U := by
  let B := {v : RationalBall // 0 < (v.2.2 : ℝ) ∧
    Metric.ball (rationalCenter v) (2 * (v.2.2 : ℝ)) ⊆ U}
  have hcov : K ⊆ ⋃ v : B, Metric.ball (rationalCenter v.val) (v.val.2.2 : ℝ) := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x (hKU hx)
    obtain ⟨r, hr0, hrε⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 3 by positivity)
    obtain ⟨p, hp⟩ := rational_centers_dense.exists_dist_lt x hr0
    let v : RationalBall := (p.1, p.2, r)
    have hv : 0 < (v.2.2 : ℝ) ∧ Metric.ball (rationalCenter v) (2 * (v.2.2 : ℝ)) ⊆ U := by
      refine ⟨hr0, fun y hy => hball ?_⟩
      have hh : dist x (rationalCenter v) < (r : ℝ) := hp
      have hh' := dist_triangle y (rationalCenter v) x
      rw [dist_comm (rationalCenter v) x] at hh'
      change dist y (rationalCenter v) < 2 * (r : ℝ) at hy
      change dist y x < ε
      linarith
    exact mem_iUnion.mpr ⟨⟨v, hv⟩, hp⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover
    (fun v : B => Metric.ball (rationalCenter v.val) (v.val.2.2 : ℝ))
    (fun _ => Metric.isOpen_ball) hcov
  obtain ⟨δ, hδ, hδF⟩ := finite_positive_lower F (fun v => (v.val.2.2 : ℝ))
    (fun v _ => v.property.1)
  refine ⟨F.toList.map Subtype.val, δ, hδ, fun s hs hsδ => ⟨?_, ?_⟩⟩
  · intro x hx
    obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp (hF hx)
    apply mem_iUnion₂.mpr
    refine ⟨v.val, List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hv, rfl⟩, ?_⟩
    exact Metric.ball_subset_ball (le_add_of_nonneg_right hs) hxv
  · intro x hx
    obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    apply w.property.2
    apply Metric.ball_subset_ball _ hxv
    have := hsδ.trans (hδF w (Finset.mem_toList.mp hw))
    linarith

def innerCompact : Set ST1.Sphere := pt '' Metric.sphere (10 : ℂ) (1/2)
def outerCompact : Set ST1.Sphere := pt '' Metric.sphere (10 : ℂ) 3
def bandCompact : Set ST1.Sphere := pt '' Metric.closedBall (10 : ℂ) 3
def innerOpen : Set ST1.Sphere := pt '' Metric.ball (10 : ℂ) 1
def outerOpen : Set ST1.Sphere := pt '' {z : ℂ | 2 < dist z 10 ∧ dist z 10 < 4}
def bandOpen : Set ST1.Sphere := pt '' Metric.ball (10 : ℂ) 4

/-- One test code and one buffer suffice for the fixed reference annuli. -/
theorem reference_code : ∃ q k : ℕ,
    (tests q k).ports = 2 ∧
    (∃ c₀ c₁ cU : RegionCode,
      tests q k = bufferedTest ([c₀,c₁], cU, []) k ∧
      innerCompact ⊆ region c₀ (1 / ((k : ℝ) + 1)) ∧
      region c₀ (1 / ((k : ℝ) + 1)) ⊆ innerOpen ∧
      outerCompact ⊆ region c₁ (1 / ((k : ℝ) + 1)) ∧
      region c₁ (1 / ((k : ℝ) + 1)) ⊆ outerOpen ∧
      bandCompact ⊆ region cU (1 / ((k : ℝ) + 1)) ∧
      region cU (1 / ((k : ℝ) + 1)) ⊆ bandOpen) := by
  have hopen := OnePoint.isOpenEmbedding_coe (X := ℂ)
  obtain ⟨c₀, δ₀, hδ₀, hc₀⟩ := region_sandwich
    ((isCompact_sphere (10 : ℂ) (1/2)).image OnePoint.continuous_coe)
    (hopen.isOpenMap _ Metric.isOpen_ball)
    (image_mono (Metric.sphere_subset_ball (by norm_num : (1/2 : ℝ) < 1)))
  obtain ⟨c₁, δ₁, hδ₁, hc₁⟩ := region_sandwich
    ((isCompact_sphere (10 : ℂ) 3).image OnePoint.continuous_coe)
    (hopen.isOpenMap _ ((isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
      (isOpen_lt (continuous_id.dist continuous_const) continuous_const)))
    (image_mono (show Metric.sphere (10 : ℂ) 3 ⊆ {z : ℂ | 2 < dist z 10 ∧ dist z 10 < 4} from
      fun z hz => by have := Metric.mem_sphere.mp hz; dsimp; constructor <;> linarith))
  obtain ⟨cU, δU, hδU, hcU⟩ := region_sandwich
    ((isCompact_closedBall (10 : ℂ) 3).image OnePoint.continuous_coe)
    (hopen.isOpenMap _ Metric.isOpen_ball)
    (image_mono (Metric.closedBall_subset_ball (by norm_num : (3 : ℝ) < 4)))
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min hδ₀ (lt_min hδ₁ hδU))
  have hs : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
  have h0 := hc₀ _ hs (hk.le.trans (min_le_left _ _))
  have h1 := hc₁ _ hs (hk.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hU := hcU _ hs (hk.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  let c : TestCode := ([c₀,c₁], cU, [])
  refine ⟨Encodable.encode c, k, ?_, c₀, c₁, cU, ?_, h0.1, h0.2, h1.1, h1.2, hU.1, hU.2⟩
  · simp [tests, testCode, c, bufferedTest]
  · simp [tests, testCode, c]

end CriticalFK.P516
