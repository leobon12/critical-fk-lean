import CriticalFK.P1186Star

/-! P1186: the quantitative STAR, `P1019.Gap1`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P1186
open S10 P801

variable {Ω : Type} {𝒢 𝒦 flags : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

theorem star_left (hF : S43.U6_1a) (hj : JointLocality) (hX : X6.Extremal) {U V O : Window}
    (hU : S43.BoundedDisk U) (hV : S43.BoundedDisk V) {c d : ℝ} {h : Ω → Fld U} {k : Ω → Fld V}
    {T R : Ω → Hierarchy} {G : Set Ω}
    (hp : AdmissiblePair 𝒢 𝒦 flags P U V O c d h k T R G) :
    ∀ᵐ ω ∂P, ω ∈ G → ∀ a : AlignedRealLift U V O (h ω) (k ω),
      P1019.TreeStar (T ω) (R ω) O ((a.shift : ℝ) * commonPeriod) := by
  have hall : ∀ᵐ ω ∂P, ∀ (s t : Address) (q m : ℕ) (b : Bool),
      closedBall (rationalPoint q) (1 / ((m : ℝ) + 1)) ⊆ points U →
      ω ∈ cellEvent O G T R s t → ∀ a : AlignedRealLift U V O (h ω) (k ω),
      nodeWindow (R ω) t ≤ nodeWindow (T ω) s →
      closedBall (rationalPoint q) (1 / ((m : ℝ) + 1)) ⊆ points (nodeWindow (R ω) t) →
      2 * heightGap ≤ (if b then 1 else -1) *
        (a.alignedHeight (nodeHeight (R ω) t) - nodeHeight (T ω) s) →
      ∃ i, (T ω).active (i :: s) ∧ nodeWindow (R ω) t ≤ nodeWindow (T ω) (i :: s) := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun t => ae_all_iff.2 fun q => ae_all_iff.2 fun m =>
      ae_all_iff.2 fun b => ?_
    by_cases hb : closedBall (rationalPoint q) (1 / ((m : ℝ) + 1)) ⊆ points U
    · exact (star_fixed hF hj hX hU hV hp s t (by positivity) hb
        (by cases b <;> simp)).mono fun ω hω _ => hω
    · exact ae_of_all _ fun ω h1 => absurd h1 hb
  have hdisk := P38.s43_ae_node_boundedDisk hF hV d
  rw [← P1019.fullGibbs_field_law hF hp.right] at hdisk
  filter_upwards [hall, P1019.ae_fullGibbs_sample hF hp.right,
    ae_of_ae_map hp.right.1.aemeasurable hdisk] with ω h1 h2 h3
  intro hG a s t hs ht hsO htO hsub hgap
  have hne : (points (nodeWindow (R ω) t)).Nonempty := by
    have h4 := ht
    rw [h2] at h4 ⊢
    have h5 := h3 t (by simpa only [diskHierarchy, Hierarchy.active, decide_eq_true_eq,
      P38.s43_activeNode] using h4)
    change (points (S43.nodeState V d (k ω) t).1).Nonempty
    rw [P38.s43_nodeState]
    exact (P201.dirichlet_iff1.1 h5).1.nonempty
  obtain ⟨q, m, hb⟩ := exists_rational_ball hne
  have hbU := hb.trans (htO.trans a.left_le : points (nodeWindow (R ω) t) ⊆ points U)
  rcases le_abs.1 hgap with hg | hg
  · exact h1 s t q m false hbU ⟨hG, hs, ht, hsO, htO⟩ a hsub hb (by
      simp only [AlignedRealLift.alignedHeight, Bool.false_eq_true, ite_false]; linarith)
  · exact h1 s t q m true hbU ⟨hG, hs, ht, hsO, htO⟩ a hsub hb (by
      simp only [AlignedRealLift.alignedHeight, ite_true]; linarith)

theorem Gap1_of : P1019.Gap1 := by
  intro hF hj hX Ω 𝒢 𝒦 flags mΩ P U V O hU hV c d h k T R G hp
  by_cases hO : O ≤ U ∧ O ≤ V
  · filter_upwards [star_left hF hj hX hU hV hp,
      star_left hF hj hX hV hU (admissible_swap hU.2 hO.1 hO.2 hp)] with ω h1 h2 hG a
    refine ⟨h1 hG a, ?_⟩
    have h3 := h2 hG (AlignedRealLift.swap a)
    have e : ((AlignedRealLift.swap a).shift : ℝ) * commonPeriod =
        -((a.shift : ℝ) * commonPeriod) := by
      change ((-a.shift : ℤ) : ℝ) * commonPeriod = _
      push_cast; ring
    rwa [e] at h3
  · exact ae_of_all _ fun ω _ a => absurd ⟨a.left_le, a.right_le⟩ hO

end CriticalFK.P1186
