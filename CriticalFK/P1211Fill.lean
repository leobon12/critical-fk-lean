import CriticalFK.P1211Geo

/-! P1211, 6: the free part of the first layer in the bounded chart. The window of the plane
does not know whether the pole lies in a cell; a punctured neighbourhood decides it. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1211
open S10 P801 P1065 P1183 P209 IGBlueprint.Lib IGBlueprint.Lib.SphereTopology

def bb (n : ℕ) : Set ℂ := ball 0 ((1 / 2 : ℝ) ^ n)

theorem bb_zero (n : ℕ) : (0 : ℂ) ∈ bb n := mem_ball_self (by positivity)

theorem bb_small {O : Set ℂ} (hO : IsOpen O) (h : (0 : ℂ) ∈ O) : ∃ n, bb n ⊆ O := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hO 0 h
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (show (1 / 2 : ℝ) < 1 by norm_num)
  exact ⟨n, (ball_subset_ball hn.le).trans hb⟩

/-- The window in the new chart, off the origin. -/
def pre (a : ℂ) (O : Window) : Window :=
  ⟨{w | w ≠ 0 ∧ bk a w ∈ points O}, by
    have h : ContinuousOn (bk a) {w : ℂ | w ≠ 0} :=
      (continuousOn_id.inv₀ fun _ h => h).add continuousOn_const
    exact h.isOpen_inter_preimage isOpen_ne O.isOpen⟩

/-- The origin is added when a punctured disk around it is there. -/
def fil (O : Window) : Window :=
  ⟨points O ∪ ⋃ n, ⋃ (_ : bb n \ {0} ⊆ points O), bb n,
    O.isOpen.union (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball)⟩

theorem mem_fil {O : Window} {w : ℂ} (hw : w ≠ 0) : w ∈ points (fil O) ↔ w ∈ points O := by
  refine ⟨fun h => ?_, Or.inl⟩
  rcases h with h | h
  · exact h
  · simp only [mem_iUnion] at h
    obtain ⟨n, hn, h⟩ := h
    exact hn ⟨h, hw⟩

theorem zero_fil {O : Window} : (0 : ℂ) ∈ points (fil O) ↔
    (0 : ℂ) ∈ points O ∨ ∃ n, bb n \ {0} ⊆ points O := by
  show (0 : ℂ) ∈ points O ∪ ⋃ n, ⋃ (_ : bb n \ {0} ⊆ points O), bb n ↔ _
  simp only [mem_union, mem_iUnion, exists_prop]
  exact or_congr Iff.rfl ⟨fun ⟨n, h, _⟩ => ⟨n, h⟩, fun ⟨n, h⟩ => ⟨n, h, bb_zero n⟩⟩

theorem gen_meas {A : Set ℂ} (hA : IsOpen A) :
    MeasurableSet {V : Window | (A \ points V).Nonempty} :=
  MeasurableSpace.measurableSet_generateFrom ⟨A, hA, rfl⟩

theorem measurable_fil : Measurable fil := by
  refine @measurable_generateFrom Window Window _ _ _ ?_
  rintro _ ⟨A, hA, rfl⟩
  have hbm : ∀ n, MeasurableSet {V : Window | ¬ bb n \ {0} ⊆ points V} := fun n => by
    have := gen_meas (isOpen_ball.sdiff isClosed_singleton : IsOpen (bb n \ {0}))
    simp only [sdiff_nonempty] at this
    exact this
  have e : fil ⁻¹' {V : Window | (A \ points V).Nonempty} =
      {V | ((A \ {0}) \ points V).Nonempty} ∪ ({_V | (0 : ℂ) ∈ A} ∩
        ({V | (0 : ℂ) ∈ points V}ᶜ ∩ ⋂ n, {V : Window | ¬ bb n \ {0} ⊆ points V})) := by
    ext V
    simp only [mem_preimage, mem_ofPred, mem_union, mem_inter_iff, mem_compl_iff, mem_iInter]
    constructor
    · rintro ⟨w, hw, hn⟩
      by_cases h0 : w = 0
      · subst h0
        rw [zero_fil, not_or, not_exists] at hn
        exact Or.inr ⟨hw, hn⟩
      · exact Or.inl ⟨w, ⟨hw, h0⟩, fun h => hn ((mem_fil h0).2 h)⟩
    · rintro (⟨w, ⟨hw, h0⟩, hn⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨w, hw, fun h => hn ((mem_fil h0).1 h)⟩
      · exact ⟨0, h1, fun h => (zero_fil.1 h).elim h2 fun ⟨n, hn⟩ => h3 n hn⟩
  rw [e]
  exact (gen_meas (hA.sdiff isClosed_singleton)).union ((MeasurableSet.const _).inter
    ((P201.meas_mem 0).compl.inter (MeasurableSet.iInter hbm)))

theorem measurable_pre (a : ℂ) : Measurable (pre a) := by
  refine @measurable_generateFrom Window Window _ _ _ ?_
  rintro _ ⟨A, hA, rfl⟩
  by_cases h0 : (0 : ℂ) ∈ A
  · have e : pre a ⁻¹' {V : Window | (A \ points V).Nonempty} = univ :=
      eq_univ_of_forall fun V => ⟨0, h0, fun h => h.1 rfl⟩
    rw [e]; exact MeasurableSet.univ
  · have ho : IsOpen {z : ℂ | z ≠ a ∧ (z - a)⁻¹ ∈ A} := by
      have h : ContinuousOn (fun z : ℂ => (z - a)⁻¹) {z : ℂ | z ≠ a} :=
        (continuousOn_id.sub continuousOn_const).inv₀ fun z hz => sub_ne_zero.2 hz
      exact h.isOpen_inter_preimage isOpen_ne hA
    have e : pre a ⁻¹' {V : Window | (A \ points V).Nonempty} =
        {V : Window | ({z : ℂ | z ≠ a ∧ (z - a)⁻¹ ∈ A} \ points V).Nonempty} := by
      ext V
      constructor
      · rintro ⟨w, hw, hn⟩
        have hw0 : w ≠ 0 := fun h => h0 (h ▸ hw)
        refine ⟨bk a w, ⟨bk_ne a hw0, ?_⟩, fun h => hn ⟨hw0, h⟩⟩
        show (bk a w - a)⁻¹ ∈ A
        rw [bk, add_sub_cancel_right, inv_inv]; exact hw
      · rintro ⟨z, ⟨hz, hzA⟩, hn⟩
        refine ⟨(z - a)⁻¹, hzA, fun h => hn ?_⟩
        have := h.2
        rwa [bk_inv] at this
    rw [e]; exact gen_meas ho

section Cells
variable {p : Bool} {S : WallSystem} (hS : ValidSystem p S) {W : S10.Wall} (hW : Occurs S W)
  {s : Side} {a : ℂ} (ha : pt a ∉ closure (W.side s))
include hS hW

/-- The free part in the bounded chart is the image of the union of the cells. -/
theorem points_fil : points (fil (pre a (childWindow S W s))) =
    pt ⁻¹' (toPole a '' region S W s) := by
  have hoff : ∀ w : ℂ, w ≠ 0 → (w ∈ points (pre a (childWindow S W s)) ↔
      pt w ∈ toPole a '' region S W s) := fun w hw => by
    rw [mem_image_iff a hw]
    show (w ≠ 0 ∧ bk a w ∈ points (childWindow S W s)) ↔ _
    rw [points_child hS]
    exact and_iff_right hw
  ext w
  by_cases hw : w = 0
  · subst hw
    rw [zero_fil, mem_preimage, zero_mem_iff]
    constructor
    · rintro (h | ⟨n, hn⟩)
      · exact (h.1 rfl).elim
      · let N : Set ST3.Sphere := (toPole a).symm '' (pt '' bb n)
        have hNo : IsOpen N := (toPole a).symm.isOpenMap _
          (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball)
        have hpN : pole ∈ N := ⟨pt 0, ⟨0, bb_zero n, rfl⟩, by
          rw [Homeomorph.symm_apply_eq]; rfl⟩
        have hsub : N \ {pole} ⊆ region S W s := by
          rintro _ ⟨⟨_, ⟨w, hw, rfl⟩, rfl⟩, hne⟩
          have hw0 : w ≠ 0 := by
            rintro rfl
            exact hne (by
              show (toPole a).symm (pt 0) = pole
              rw [Homeomorph.symm_apply_eq]; rfl)
          obtain ⟨y, hy, he⟩ := (hoff w hw0).1 (hn ⟨hw, hw0⟩)
          rw [← he, Homeomorph.symm_apply_apply]; exact hy
        have hNc : IsPreconnected N := by
          refine IsPreconnected.image ?_ _ (toPole a).symm.continuous.continuousOn
          exact (convex_ball _ _).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
        obtain ⟨y, hy, hyp⟩ := ne_of_open hNo ⟨_, hpN⟩ pole
        obtain ⟨k, X, u, hX, hXs⟩ := in_one hS hW (minus_pole hNo hNc) ⟨y, hy, hyp⟩ hsub
        exact ⟨k, X, u, hX, side_regular (hS.1 X ⟨k, hX.1⟩).1 u hNo hpN hXs⟩
    · intro h
      have ho : IsOpen (pt ⁻¹' (toPole a '' region S W s)) :=
        ((toPole a).isOpenMap _ (region_open hS W s)).preimage OnePoint.continuous_coe
      obtain ⟨n, hn⟩ := bb_small ho ((zero_mem_iff a _).2 h)
      exact Or.inr ⟨n, fun w hw => (hoff w hw.2).2 (hn hw.1)⟩
  · rw [mem_fil hw]; exact hoff w hw

include ha in
/-- Every component is the bounded chart of one cell. -/
theorem fil_cells : ∀ w ∈ points (fil (pre a (childWindow S W s))),
    IsSimplyConnected (connectedComponentIn (points (fil (pre a (childWindow S W s)))) w) := by
  intro w hw
  rw [points_fil hS hW] at hw ⊢
  obtain ⟨z, ⟨n, X, u, hX, hz⟩, hzw⟩ := hw
  have hXv := (hS.1 X ⟨n, hX.1⟩).1
  have haX : pt a ∉ closure (X.side u) := fun h => ha (closure_mono hX.2.2 h)
  have hb := mv_bounded hXv haX
  have hpt : points (sideWindow (mv a X) u) = pt ⁻¹' (toPole a '' X.side u) := by
    rw [P206.points_side, mv_side a hXv]
  have hXR : X.side u ⊆ region S W s := fun y hy => ⟨n, X, u, hX, hy⟩
  have hwX : w ∈ pt ⁻¹' (toPole a '' X.side u) := ⟨z, hz, hzw⟩
  have hR : w ∈ pt ⁻¹' (toPole a '' region S W s) := ⟨z, hXR hz, hzw⟩
  have e : connectedComponentIn (pt ⁻¹' (toPole a '' region S W s)) w =
      points (sideWindow (mv a X) u) := by
    refine Subset.antisymm ?_ ?_
    · have h1 : IsPreconnected ((toPole a).symm '' (pt ''
          connectedComponentIn (pt ⁻¹' (toPole a '' region S W s)) w)) :=
        (isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn).image _
          (toPole a).symm.continuous.continuousOn
      have h2 : (toPole a).symm '' (pt ''
          connectedComponentIn (pt ⁻¹' (toPole a '' region S W s)) w) ⊆ region S W s := by
        rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        obtain ⟨q, hq, he⟩ := connectedComponentIn_subset _ _ hy
        rw [← he, Homeomorph.symm_apply_apply]; exact hq
      have h3 : z ∈ (toPole a).symm '' (pt ''
          connectedComponentIn (pt ⁻¹' (toPole a '' region S W s)) w) :=
        ⟨pt w, ⟨w, mem_connectedComponentIn hR, rfl⟩, by
          rw [← hzw, Homeomorph.symm_apply_apply]⟩
      obtain ⟨m, Y, v, hY, hsub⟩ := in_one hS hW h1 ⟨z, h3⟩ h2
      obtain ⟨rfl, rfl, -⟩ := child_unique hS hW hX hY hz (hsub h3)
      rw [hpt]
      intro y hy
      exact ⟨_, hsub ⟨pt y, ⟨y, hy, rfl⟩, rfl⟩, (toPole a).apply_symm_apply _⟩
    · refine (P724.connected_of_disk hb).isPreconnected.subset_connectedComponentIn ?_ ?_
      · rw [hpt]; exact hwX
      · rw [hpt]; exact preimage_mono (image_mono hXR)
  rw [e]
  exact P1132.simply hb.1

end Cells
end CriticalFK.P1211
