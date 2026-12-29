import CriticalFK.P302WeldLocal
import Mathlib.Analysis.Complex.CauchyIntegral

/-! P614: local welding, with a countable exceptional set of joining points. -/

set_option autoImplicit false
noncomputable section
open Set Metric Filter Topology
open scoped NNReal

namespace CriticalFK.P614

/-- A closed trace which is locally mild outside a countable set. -/
def Regular (c : Set ℂ) : Prop :=
  IsClosed c ∧ ∃ e : Set ℂ, e.Countable ∧
    ∀ x ∈ c \ e, ∃ U : Set ℂ, IsOpen U ∧ x ∈ U ∧ P302.Mild U c

/-- Continuity removes a countable set of possible singularities. -/
theorem differentiableOn_off_countable {U e : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (he : e.Countable) (hc : ContinuousOn f U)
    (hd : ∀ z ∈ U \ e, DifferentiableAt ℂ f z) : DifferentiableOn ℂ f U := by
  intro z hz
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz)
  lift r to ℝ≥0 using hr.le
  exact (Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable he
    (hc.mono hball) (fun w hw => hd w ⟨hball (ball_subset_closedBall hw.1), hw.2⟩)
    hr).analyticAt.differentiableAt.differentiableWithinAt

/-- Local mildness of both traces is sufficient for pair removability. -/
theorem Regular.pairRem {c c' : Set ℂ} (hc : Regular c) (hc' : Regular c') :
    S41.PairRem univ c c' := by
  obtain ⟨hclosed, e, he, hlocal⟩ := hc
  obtain ⟨_, e', he', hlocal'⟩ := hc'
  intro U _ hU S hS hi hm hd
  have hpre : (U ∩ S ⁻¹' e').Countable :=
    (show MapsTo S (U ∩ S ⁻¹' e') e' from fun _ hx => hx.2).countable_of_injOn
      (hi.mono inter_subset_left) he'
  apply differentiableOn_off_countable hU (he.union hpre) hS
  intro x hx
  by_cases hxc : x ∈ c
  · have hxe : x ∉ e := fun h => hx.2 (Or.inl h)
    have hxS : S x ∈ c' := hm ⟨hx.1, hxc⟩
    have hxSe : S x ∉ e' := fun h => hx.2 (Or.inr ⟨hx.1, h⟩)
    obtain ⟨V, hV, hxV, hcV⟩ := hlocal x ⟨hxc, hxe⟩
    obtain ⟨W, _, hxW, hcW⟩ := hlocal' (S x) ⟨hxS, hxSe⟩
    exact hcV.pair_at hcW inter_subset_right (hU.inter hV)
      (hS.mono inter_subset_left) (hi.mono inter_subset_left)
      (hm.mono_left (inter_subset_inter_left _ inter_subset_left))
      (hd.mono (sdiff_subset_sdiff_left inter_subset_left))
      ⟨hxc, hx.1, hxV⟩ hxW
  · exact hd.differentiableAt ((hU.inter hclosed.isOpen_compl).mem_nhds ⟨hx.1, hxc⟩)

theorem regular_pairwise :
    ∀ c ∈ {c : Set ℂ | Regular c}, ∀ c' ∈ {c : Set ℂ | Regular c},
      S41.PairRem univ c c' := fun _ hc _ hc' => hc.pairRem hc'

/-- Mildness depends only on the trace in its domain. -/
theorem mild_congr {U c d : Set ℂ} (hc : P302.Mild U c)
    (he : c ∩ U = d ∩ U) : P302.Mild U d := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have hdiff : U \ d = U \ c := by
      ext x
      have hx := Set.ext_iff.1 he x
      simp only [mem_inter_iff, Set.mem_sdiff] at hx ⊢
      tauto
    rw [hdiff]
    exact hc.arcs.closed
  · intro x hx
    rw [← he] at hx
    obtain ⟨V, hVU, hV, hxV, g, hg, hr⟩ := hc.arcs.arc x hx
    exact ⟨V, hVU, hV, hxV, g, hg, hr.trans (P295.inter_congr he hVU)⟩
  · rw [← he]
    exact hc.area
  · apply hc.count.mono subset_rfl
    rw [← he]
    exact inter_subset_left

/-- A single open mild domain suffices when its omitted trace is countable. -/
theorem regular_of_mild {U c : Set ℂ} (hc : IsClosed c) (hU : IsOpen U)
    (hm : P302.Mild U c) (he : (c \ U).Countable) : Regular c := by
  refine ⟨hc, c \ U, he, fun x hx => ⟨U, hU, ?_, hm⟩⟩
  exact not_not.1 fun h => hx.2 ⟨hx.1, h⟩

/-- A closed subarc is regular if its joining points outside the mild domain are countable. -/
theorem regular_part {U c a : Set ℂ} (hm : P302.Mild U c)
    (ha : a ⊆ c) (hclosed : IsClosed a) (hU : IsOpen U)
    (hpart : IsOpen (U \ (c \ a))) (he : (a \ U).Countable) : Regular a :=
  regular_of_mild hclosed hU
    (hm.part ha (hU.inter hclosed.isOpen_compl) hpart) he

/-- Two regular closed arcs can be joined at countably many points. -/
theorem Regular.union {c d : Set ℂ} (hc : Regular c) (hd : Regular d)
    (hcd : (c ∩ d).Countable) : Regular (c ∪ d) := by
  obtain ⟨hcc, e, he, hc⟩ := hc
  obtain ⟨hdc, e', he', hd⟩ := hd
  refine ⟨hcc.union hdc, e ∪ e' ∪ (c ∩ d), (he.union he').union hcd, ?_⟩
  intro x hx
  have hxe : x ∉ e := fun h => hx.2 (Or.inl (Or.inl h))
  have hxe' : x ∉ e' := fun h => hx.2 (Or.inl (Or.inr h))
  have hxint : x ∉ c ∩ d := fun h => hx.2 (Or.inr h)
  rcases hx.1 with hxc | hxd
  · obtain ⟨U, hU, hxU, hm⟩ := hc x ⟨hxc, hxe⟩
    have ho : IsOpen (U \ d) := hU.inter hdc.isOpen_compl
    refine ⟨U \ d, ho, ⟨hxU, fun h => hxint ⟨hxc, h⟩⟩,
      mild_congr (hm.mono sdiff_subset ho) ?_⟩
    ext y
    simp only [mem_inter_iff, mem_union, Set.mem_sdiff]
    tauto
  · obtain ⟨U, hU, hxU, hm⟩ := hd x ⟨hxd, hxe'⟩
    have ho : IsOpen (U \ c) := hU.inter hcc.isOpen_compl
    refine ⟨U \ c, ho, ⟨hxU, fun h => hxint ⟨h, hxd⟩⟩,
      mild_congr (hm.mono sdiff_subset ho) ?_⟩
    ext y
    simp only [mem_inter_iff, mem_union, Set.mem_sdiff]
    tauto

/-- Conformal transport of a regular closed trace contained in the chart domain. -/
theorem Regular.image {U c : Set ℂ} {f : ℂ → ℂ} (hc : Regular c)
    (hU : IsOpen U) (hcU : c ⊆ U) (hf : DifferentiableOn ℂ f U)
    (hi : InjOn f U) (hclosed : IsClosed (f '' c)) : Regular (f '' c) := by
  obtain ⟨_, e, he, hlocal⟩ := hc
  refine ⟨hclosed, f '' e, he.image f, ?_⟩
  rintro _ ⟨⟨x, hxc, rfl⟩, hxe⟩
  have hxe' : x ∉ e := fun hx => hxe ⟨x, hx, rfl⟩
  obtain ⟨V, hV, hxV, hm⟩ := hlocal x ⟨hxc, hxe'⟩
  have hW : IsOpen (V ∩ U) := hV.inter hU
  have hopen : IsOpen (f '' (V ∩ U)) :=
    IGBlueprint.Lib.N78_RingMap.isOpen_image hU hf hi hW inter_subset_right
  refine ⟨f '' (V ∩ U), hopen, ⟨x, ⟨hxV, hcU hxc⟩, rfl⟩, ?_⟩
  apply mild_congr ((hm.mono inter_subset_left hW).image hW
    (hf.mono inter_subset_right) (hi.mono inter_subset_right))
  rw [inter_eq_self_of_subset_left (image_mono inter_subset_right),
    ← hi.image_inter hcU inter_subset_right]

/-- In particular, compact loop traces can be transported through a conformal chart. -/
theorem Regular.image_compact {U c : Set ℂ} {f : ℂ → ℂ} (hc : Regular c)
    (hcompact : IsCompact c) (hU : IsOpen U) (hcU : c ⊆ U)
    (hf : DifferentiableOn ℂ f U) (hi : InjOn f U) : Regular (f '' c) :=
  hc.image hU hcU hf hi (hcompact.image_of_continuousOn (hf.continuousOn.mono hcU)).isClosed

end CriticalFK.P614
