import CriticalFK.P210Branch
import CriticalFK.P210Exh
import IGBlueprint.Lib.N29_5Root

/-! P210 (Lemma 6.5): the tree of a root in the domain. The branch, which is the image of the curve of
the root, has the properties used in the planar arguments. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_3 IGBlueprint.Lib.N3_2

/-- The tree `z`, seen in the domain `Ω` through the chart `f` with `0 ↦ x`, `∞ ↦ y`, has the cells `K`
with the values `V`; `g` is the position on the boundary seen from `x`. -/
structure Rt (Ω K : Set Sph) (V g : Sph → ℝ) (x y : Sph) (z : Cvs) (f : SphereMap) : Prop where
  nice : Nice z
  opn : IsOpen Ω
  cont : ContinuousOn f (closure half)
  inj : InjOn f (closure half)
  im : f '' half = Ω
  zero : f (pt 0) = x
  pol : f pole = y
  cells : f '' (pt '' cls z) = K
  val : ∀ w ∈ cls z, V (f (pt w)) = mlim z w
  ord : ∀ r : ℝ, g (f (exh r)) = r + g y

/-- The curve of the root. -/
abbrev rtc (z : Cvs) : Curve := z 0 ()

variable {Ω K : Set Sph} {V g : Sph → ℝ} {x y : Sph} {z : Cvs} {f : SphereMap}

theorem Nice.rfit (h : Nice z) : Fit (rtc z) := h.fit (n := 0) (i := ()) trivial

theorem Nice.rtouch (h : Nice z) : ∀ s, Near (rtc z) s := h.touch 0 ()

theorem Nice.rslim (h : Nice z) : Slim (rtc z) := h.slim 0 () trivial

theorem inv_cont {f : SphereMap} (hf : ContinuousOn f (closure half)) (hi : InjOn f (closure half)) :
    ContinuousOn (Function.invFunOn f (closure half)) (f '' closure half) := by
  have hs : IsCompact (closure half) := isClosed_closure.isCompact
  refine continuousOn_iff_isClosed.2 fun t ht => ⟨f '' (t ∩ closure half),
    ((hs.inter_left ht).image_of_continuousOn (hf.mono inter_subset_right)).isClosed, ?_⟩
  ext w
  constructor
  · rintro ⟨h1, v, hv, rfl⟩
    refine ⟨⟨v, ⟨?_, hv⟩, rfl⟩, v, hv, rfl⟩
    rwa [mem_preimage, hi.leftInvOn_invFunOn hv] at h1
  · rintro ⟨⟨v, ⟨h1, hv⟩, rfl⟩, h2⟩
    exact ⟨by rw [mem_preimage, hi.leftInvOn_invFunOn hv]; exact h1, h2⟩

namespace Rt
variable (h : Rt Ω K V g x y z f)
include h

theorem im_cl : f '' closure half = closure Ω := by
  rw [← h.im]
  exact Subset.antisymm h.cont.image_closure
    (closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn h.cont).isClosed)

theorem mem_iff {v : Sph} (hv : v ∈ closure half) : f v ∈ Ω ↔ v ∈ half := by
  rw [← h.im]
  constructor
  · rintro ⟨w, hw, e⟩; exact h.inj (subset_closure hw) hv e ▸ hw
  · exact mem_image_of_mem _

theorem img_open {O : Set Sph} (hO : IsOpen O) (hs : O ⊆ half) : IsOpen (f '' O) := by
  have h1 : f '' O = Ω ∩ (f '' (closure half \ O))ᶜ := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨(h.mem_iff (subset_closure (hs hv))).2 (hs hv), ?_⟩
      rintro ⟨u, hu, e⟩
      exact hu.2 (h.inj hu.1 (subset_closure (hs hv)) e ▸ hv)
    · rintro ⟨hw, hn⟩
      rw [← h.im] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      exact ⟨v, by_contra fun hvO => hn ⟨v, ⟨subset_closure hv, hvO⟩, rfl⟩, rfl⟩
  rw [h1]
  exact h.opn.inter ((isClosed_closure.sdiff hO).isCompact.image_of_continuousOn (h.cont.mono sdiff_subset)).isClosed.isOpen_compl

theorem img_cl {S : Set Sph} (hs : S ⊆ closure half) : closure (f '' S) = f '' closure S := by
  have h1 : closure S ⊆ closure half := closure_minimal hs isClosed_closure
  exact Subset.antisymm (closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn (h.cont.mono h1)).isClosed)
    (h.cont.mono h1).image_closure

/-- Neighbourhoods go to neighbourhoods. -/
theorem push {U : Set Sph} (hU : IsOpen U) {v : Sph} (hv : v ∈ closure half) (hvU : v ∈ U) :
    ∃ N, IsOpen N ∧ f v ∈ N ∧ ∀ u ∈ closure half, f u ∈ N → u ∈ U := by
  refine ⟨(f '' (closure half \ U))ᶜ, ((isClosed_closure.sdiff hU).isCompact.image_of_continuousOn (h.cont.mono sdiff_subset)).isClosed.isOpen_compl, ?_,
    fun u hu hn => by_contra fun h' => hn ⟨u, ⟨hu, h'⟩, rfl⟩⟩
  rintro ⟨u, hu, e⟩
  exact hu.2 (h.inj hu.1 hv e ▸ hvU)

theorem pull_conn {S : Set Sph} (hS : IsPreconnected S) (hs : S ⊆ closure Ω) : ∃ T ⊆ closure half, IsPreconnected T ∧ f '' T = S := by
  rw [← h.im_cl] at hs
  refine ⟨Function.invFunOn f (closure half) '' S, ?_, hS.image _ ((inv_cont h.cont h.inj).mono hs), ?_⟩
  · rintro _ ⟨w, hw, rfl⟩; exact Function.invFunOn_mem (hs hw)
  · rw [image_image]
    exact (image_congr fun w hw => Function.invFunOn_eq (hs hw)).trans (image_id' S)

theorem rim {w : Sph} (hw : w ∈ closure Ω) (hn : w ∉ Ω) (hx : w ≠ x) : ∃ r, w = f (exh r) := by
  rw [← h.im_cl] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  obtain ⟨r, rfl⟩ := exists_exh hv (fun h' => hn ((h.mem_iff hv).2 h')) fun e => hx (by rw [e, h.zero])
  exact ⟨r, rfl⟩

theorem rim_mem (r : ℝ) : f (exh r) ∈ closure Ω ∧ f (exh r) ∉ Ω ∧ f (exh r) ≠ x := by
  refine ⟨h.im_cl ▸ mem_image_of_mem _ (exh_cl r), fun h' => exh_off r ((h.mem_iff (exh_cl r)).1 h'), fun e => exh_ne_zero r ?_⟩
  exact h.inj (exh_cl r) N17_2Chart.pt_zero_mem (e.trans h.zero.symm)

/-- The clock of the branch. -/
theorem clock : ∃ φ : ℝ → ℝ, StrictMonoOn φ (Icc 0 1) ∧ MapsTo φ (Icc 0 1) (Icc 0 1) ∧ SurjOn φ (Icc 0 1) (Icc 0 1) ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
    ∀ u ∈ Icc (0 : ℝ) 1, ((rtc z).map f).run (φ u) = f ((rtc z).run u) := by
  have hc := h.nice.rfit.1
  have hne : ¬ (rtc z).trace.Subsingleton := fun hs => by
    have h1 := hs ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    exact zero_ne_one (hc.1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h1)
  obtain ⟨h1, -, h2, h3, h4, h5, -⟩ := N5_4.mapped_prefix_clock isClosed_closure.isCompact hc.2.2.2 h.cont h.inj hne
  set Φ := N4_3Rep.Phi _ with hΦ
  refine ⟨fun t => Φ (projIcc 0 1 zero_le_one t), fun a ha b hb hab => ?_, fun a _ => (Φ _).2, fun b hb => ?_, ?_, ?_, fun u hu => ?_⟩
  · exact h1 (by rw [projIcc_of_mem _ ha, projIcc_of_mem _ hb]; exact hab)
  · obtain ⟨a, ha⟩ := h2 ⟨b, hb⟩
    exact ⟨a, a.2, by show ((Φ (projIcc 0 1 zero_le_one a) : unitInterval) : ℝ) = b; rw [projIcc_val, ha]⟩
  · show ((Φ (projIcc 0 1 zero_le_one 0) : unitInterval) : ℝ) = 0
    rw [projIcc_left]; exact congrArg Subtype.val h3
  · show ((Φ (projIcc 0 1 zero_le_one 1) : unitInterval) : ℝ) = 1
    rw [projIcc_right]; exact congrArg Subtype.val h4
  · show ((rtc z).map f).run (Φ (projIcc 0 1 zero_le_one u)) = _
    rw [projIcc_of_mem _ hu]; exact h5 ⟨u, hu⟩

end Rt
end CriticalFK.P210
