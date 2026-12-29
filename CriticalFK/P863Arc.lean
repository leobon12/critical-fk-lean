import CriticalFK.P863Good
import CriticalFK.P614Local

/-! P863: arcs of a simple loop in the plane, by their parameters. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint

namespace CriticalFK.P863
open ST3

variable {η : ParametrizedLoop}

theorem coe_inj {a b s t : ℝ} (hab : b < a + 1) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (h : (s : LoopCircle) = t) : s = t :=
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := a)
    ⟨hs.1, hs.2.trans_lt hab⟩ ⟨ht.1, ht.2.trans_lt hab⟩).1 h

theorem pt_value {p : Sph} (hp : p ≠ pole) : pt (value p) = p := by
  induction p using OnePoint.rec with
  | infty => exact (hp rfl).elim
  | coe z => rfl

section arcs
variable {a b : ℝ} (hm : MapsTo η ((fun t : ℝ => (t : LoopCircle)) '' Icc a b) {pole}ᶜ)
include hm

theorem pt_vv {t : ℝ} (ht : t ∈ Icc a b) : pt (vv η t) = η (t : LoopCircle) :=
  pt_value (hm (mem_image_of_mem _ ht))

theorem piece_eq : piece η a b = vv η '' Icc a b := by
  ext z
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, he⟩
    exact ⟨t, ht, OnePoint.coe_injective ((pt_vv hm ht).trans he)⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, ⟨t, ht, rfl⟩, (pt_vv hm ht).symm⟩

theorem continuousOn_vv : ContinuousOn (vv η) (Icc a b) := by
  rw [(OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.continuousOn_iff]
  exact (η.continuous.comp (AddCircle.continuous_mk' (1 : ℝ))).continuousOn.congr
    fun t ht => pt_vv hm ht

theorem injOn_vv (hη : Function.Injective η) (hab : b < a + 1) : InjOn (vv η) (Icc a b) := by
  intro s hs t ht h
  exact coe_inj hab hs ht (hη ((pt_vv hm hs).symm.trans ((congrArg pt h).trans (pt_vv hm ht))))

end arcs

/-- The parameters of a countable set of points are countable. -/
theorem countable_params (hη : Function.Injective η) {E : Set Sph} (hE : E.Countable) :
    {t : ℝ | η (t : LoopCircle) ∈ E}.Countable := by
  have h : {t : ℝ | η (t : LoopCircle) ∈ E} =
      ⋃ n : ℤ, {t : ℝ | η (t : LoopCircle) ∈ E} ∩ Ico (n : ℝ) (n + 1) := by
    ext t
    simp only [mem_iUnion, mem_inter_iff, exists_and_left]
    exact ⟨fun ht => ⟨ht, ⌊t⌋, Int.floor_le t, Int.lt_floor_add_one t⟩, fun ht => ht.1⟩
  rw [h]
  refine countable_iUnion fun n => ?_
  refine MapsTo.countable_of_injOn (f := fun t : ℝ => η (t : LoopCircle))
    (fun t ht => ht.1) ?_ hE
  intro s hs t ht he
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := (n : ℝ)) hs.2 ht.2).1 (hη he)

end CriticalFK.P863
