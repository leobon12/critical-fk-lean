import CriticalFK.P1020Plan
import CriticalFK.P1019Rigidity

/-! The contained-cell case of the fresh-parent reduction. Only a height
gap of at least `2λ` is used; no same-parity assumption is needed. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1096
open S10 P801

theorem no_arc_of_closure_subset {Q E : Set ST3.Sphere}
    (hQ : IsOpen Q) (hE : closure E ⊆ Q) :
    ¬ ProperBoundaryComponent Q E := by
  rintro ⟨f, hf, _, I, _, _, _, _, _, hleft, _⟩
  have hz : (pt (cis (sInf I))) ∈ closure disc := by
    rw [Lib.N77_4Narrow.pt_closedBall_eq]
    exact ⟨cis (sInf I), mem_closedBall_zero_iff.mpr
      (Complex.norm_exp_ofReal_mul_I _).le, rfl⟩
  have hfcl : f (cis (sInf I)) ∈ closure E := by
    have hcont := (hf.2 _ hz).mono subset_closure
    exact hcont.mem_closure hz hf.1.2.2.1.mapsTo
  exact (disjoint_frontier_iff_isOpen.mpr hQ).le_bot ⟨hleft, hE hfcl⟩

def ChildrenCompact (T : Hierarchy) : Prop :=
  ∀ s i, T.active (i :: s) →
    closure (onSphere (nodeWindow T (i :: s))) ⊆ onSphere (nodeWindow T s)

theorem ae_childrenCompact (hF : S43.U6_1a)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Window} (hU : S43.BoundedDisk U) {c : ℝ}
    {h : Ω → Fld U} {T : Ω → Hierarchy}
    (hp : HasFullGibbsLaw P U c h T) : ∀ᵐ ω ∂P, ChildrenCompact (T ω) := by
  have hc := P38.ae_childClosureInside hF.1 hU c
  rw [← P1019.fullGibbs_field_law hF hp] at hc
  filter_upwards [P1019.ae_fullGibbs_sample hF hp,
    ae_of_ae_map hp.1.aemeasurable hc] with ω ht hc s i hi
  rw [ht] at hi ⊢
  simpa only [nodeWindow, Hierarchy.state, diskHierarchy, P38.s43_nodeState]
    using hc s i (by simpa only [diskHierarchy, Hierarchy.active,
      decide_eq_true_eq, P38.s43_activeNode] using hi)

theorem not_contained_of_star {T R : Hierarchy} {O : Window} {d : ℝ}
    (hc : ChildrenCompact T)
    (hs : ∀ s t, T.active s → R.active t → nodeWindow T s ≤ O →
      nodeWindow R t ≤ O → nodeWindow R t ≤ nodeWindow T s →
      2 * heightGap ≤ |nodeHeight T s - (nodeHeight R t - d)| →
      ∃ i, T.active (i :: s) ∧ nodeWindow R t ≤ nodeWindow T (i :: s))
    {s t : Address} (hsa : T.active s) (hta : R.active t)
    (hso : nodeWindow T s ≤ O) (hto : nodeWindow R t ≤ O)
    (hgap : 2 * heightGap ≤ |nodeHeight T s - (nodeHeight R t - d)|)
    (harc : ProperBoundaryComponent (onSphere (nodeWindow T s))
      (onSphere (nodeWindow R t))) : ¬ nodeWindow R t ≤ nodeWindow T s := by
  intro hsub
  obtain ⟨i, hi, he⟩ := hs s t hsa hta hso hto hsub hgap
  exact no_arc_of_closure_subset (P38.sphereWindow_isOpen _)
    ((closure_mono (image_mono he)).trans (hc s i hi)) harc

theorem signed_gap {q e : ℝ} (h : 2 * heightGap ≤ |q - e|) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 2 * heightGap ≤ σ * (e - q) := by
  rcases le_total q e with he | he
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr he)] at h
    linarith
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr he)] at h
    linarith

theorem signed_bounds {q e x σ : ℝ} (hs : σ = 1 ∨ σ = -1)
    (hg : 2 * heightGap ≤ σ * (e - q))
    (hx : min q e ≤ x ∧ x ≤ max q e) :
    0 ≤ σ * (x - q) ∧ σ * (x - q) ≤ σ * (e - q) := by
  have hp := P201.gap_pos
  rcases hs with rfl | rfl
  · have hqe : q ≤ e := by linarith
    rw [min_eq_left hqe, max_eq_right hqe] at hx
    constructor <;> linarith [hx.1, hx.2]
  · have heq : e ≤ q := by linarith
    rw [min_eq_right heq, max_eq_left heq] at hx
    constructor <;> linarith [hx.1, hx.2]

/-- The installed quantitative STAR interface agrees with the repaired one. -/
theorem boundaryComparison_weaken (hb : P801.BoundaryComparison) :
    P1019.BoundaryComparison := hb

theorem ae_not_contained (hF : S43.U6_1a) (hb : P1019.BoundaryComparison)
    {Ω : Type} (𝒢 𝒦 flags : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (U V O : Window) (hU : S43.BoundedDisk U)
    (hV : S43.BoundedDisk V) (c d : ℝ) (h : Ω → Fld U) (k : Ω → Fld V)
    (T R : Ω → Hierarchy) (G : Set Ω)
    (hp : AdmissiblePair 𝒢 𝒦 flags P U V O c d h k T R G) :
    ∀ᵐ ω ∂P, ω ∈ G → ∀ a : AlignedRealLift U V O (h ω) (k ω),
      ∀ s t, (T ω).active s → (R ω).active t →
      nodeWindow (T ω) s ≤ O → nodeWindow (R ω) t ≤ O →
      2 * heightGap ≤ |nodeHeight (T ω) s - a.alignedHeight (nodeHeight (R ω) t)| →
      ProperBoundaryComponent (onSphere (nodeWindow (T ω) s))
        (onSphere (nodeWindow (R ω) t)) →
      ¬ nodeWindow (R ω) t ≤ nodeWindow (T ω) s := by
  have hstar := (hb.2 Ω 𝒢 𝒦 flags P U V O hU hV c d h k T R G hp).1
  filter_upwards [ae_childrenCompact hF hU hp.left, hstar] with ω hc hs hG a
  intro s t hsa hta hso hto hgap harc
  exact not_contained_of_star hc (hs hG a).1 hsa hta hso hto hgap harc

def orientation (b : Bool) : ℝ := if b then 1 else -1

theorem orientation_sign (b : Bool) : orientation b = 1 ∨ orientation b = -1 := by
  cases b <;> simp [orientation]

theorem exists_orientation {q e : ℝ} (hg : 2 * heightGap ≤ |q - e|) :
    ∃ b : Bool, 2 * heightGap ≤ orientation b * (e - q) := by
  obtain ⟨σ, hs, hg⟩ := signed_gap hg
  rcases hs with rfl | rfl
  · exact ⟨true, hg⟩
  · exact ⟨false, hg⟩

/-- No measurability is asserted for this raw event. It is used only for
countable positive-outer-measure selection, before measurable coding. -/
def badEvent {Ω : Type} (U V O : Window) (h : Ω → Fld U) (k : Ω → Fld V)
    (T R : Ω → Hierarchy) (G : Set Ω) (s t : Address) (j : ℤ) (b : Bool) : Set Ω :=
  {ω | ω ∈ cellEvent O G T R s t ∧
    ∃ a : AlignedRealLift U V O (h ω) (k ω), a.shift = j ∧
      2 * heightGap ≤ orientation b *
        (a.alignedHeight (nodeHeight (R ω) t) - nodeHeight (T ω) s) ∧
      ProperBoundaryComponent (onSphere (nodeWindow (T ω) s))
        (onSphere (nodeWindow (R ω) t)) ∧
      ¬ nodeWindow (R ω) t ≤ nodeWindow (T ω) s}

theorem exists_positive_badEvent (hF : S43.U6_1a) (hb : P1019.BoundaryComparison)
    {Ω : Type} (𝒢 𝒦 flags : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (U V O : Window) (hU : S43.BoundedDisk U)
    (hV : S43.BoundedDisk V) (c d : ℝ) (h : Ω → Fld U) (k : Ω → Fld V)
    (T R : Ω → Hierarchy) (G : Set Ω)
    (hp : AdmissiblePair 𝒢 𝒦 flags P U V O c d h k T R G)
    (hn : ¬ ∀ᵐ ω ∂P, ω ∈ G → ∀ a : AlignedRealLift U V O (h ω) (k ω),
      ∀ s t, (T ω).active s → (R ω).active t →
      nodeWindow (T ω) s ≤ O → nodeWindow (R ω) t ≤ O →
      2 * heightGap ≤ |nodeHeight (T ω) s - a.alignedHeight (nodeHeight (R ω) t)| →
      ¬ ProperBoundaryComponent (onSphere (nodeWindow (T ω) s))
        (onSphere (nodeWindow (R ω) t))) :
    ∃ s t j b, 0 < P (badEvent U V O h k T R G s t j b) := by
  by_contra hzero
  have hz : ∀ s t j b, P (badEvent U V O h k T R G s t j b) = 0 := by
    intro s t j b
    exact nonpos_iff_eq_zero.mp (not_lt.mp (fun hp => hzero ⟨s, t, j, b, hp⟩))
  have ha : ∀ᵐ ω ∂P, ∀ s t j b, ω ∉ badEvent U V O h k T R G s t j b :=
    ae_all_iff.mpr fun s => ae_all_iff.mpr fun t => ae_all_iff.mpr fun j =>
      ae_all_iff.mpr fun b => measure_eq_zero_iff_ae_notMem.mp (hz s t j b)
  apply hn
  filter_upwards [ha, ae_not_contained hF hb 𝒢 𝒦 flags P U V O hU hV c d h k T R G hp]
    with ω hnone hnot hG a s t hs ht hso hto hg harc
  obtain ⟨b, hbg⟩ := exists_orientation hg
  exact hnone s t a.shift b ⟨⟨hG, hs, ht, hso, hto⟩,
    a, rfl, hbg, harc, hnot hG a s t hs ht hso hto hg harc⟩

#print axioms no_arc_of_closure_subset
#print axioms exists_positive_badEvent

end CriticalFK.P1096
