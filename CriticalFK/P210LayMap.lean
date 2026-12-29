import CriticalFK.P210Lay
import CriticalFK.P210Cells
import CriticalFK.P207Thresholds
import CriticalFK.P214Push
import Mathlib.MeasureTheory.Function.Jacobian

/-! P210 (Lemma 6.5): the layer which a tree draws in the domain is a two-valued layer with the two values
`c-1`, `c+1`, for every good tree, and it is a measurable function of the pair of ends and the tree. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib CriticalFK.S10

/-- The layer of a pair and a tree. -/
def lay {U : Window} (c : ℝ) (p : Ends U × Cvs) : Layer :=
  ⟨⟨closure {x | p.2 ∈ SA ∧ x ∈ closure (points U) \ wn p.1 p.2}, isClosed_closure⟩,
    fun n => if rationalPoint n ∈ points U then c * heightGap + mlS (p.2, Ge p.1 (rationalPoint n)) else 0⟩

theorem mean_open {z : Cvs} (hz : ∀ n, Fine z n) (v : ℝ) : IsOpen {w | w ∈ cls z ∧ mlim z w = v} := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro w ⟨hw, hv⟩
  obtain ⟨n, i, σ, hi, ht, hwp⟩ := mem_cls hw
  refine mem_of_superset ((cht_ok (hz n) hi).isOpen_reg.mem_nhds hwp) fun u hu => ?_
  have key : ∀ u ∈ pc z n i, u ∈ cls z ∧ mlim z u = σ.sign * lam 4 := fun u hu => by
    have h1 := cell_cls hi ht hu
    obtain ⟨x, hx, rfl⟩ := hu
    refine ⟨mem_iUnion.2 ⟨n, h1⟩, ?_⟩
    rw [mlim_at hz h1, mn_at (hz n) hi hx, ht]; rfl
  exact ⟨(key u hu).1, (key u hu).2.trans ((key w hwp).2.symm.trans hv)⟩

theorem two_values {z : Cvs} (hz : ∀ n, Fine z n) {w : ℂ} (hw : w ∈ cls z) : mlim z w = -lam 4 ∨ mlim z w = lam 4 := by
  obtain ⟨n, i, σ, hi, ht, hwp⟩ := mem_cls hw
  have h1 := cell_cls hi ht hwp
  obtain ⟨x, hx, rfl⟩ := hwp
  rw [mlim_at hz h1, mn_at (hz n) hi hx, ht]
  cases σ
  · left; show (-1 : ℝ) * lam 4 = _; ring
  · right; show (1 : ℝ) * lam 4 = _; ring

section
variable {U : Window} (hU : IsJordanWindow U) (c : ℝ) (e : Ends U) {z : Cvs} (hz : z ∈ SA)
include hU hz

theorem lay_trace : (lay c (e, z)).trace = closure (points U) \ wn e z := by
  show closure {x | z ∈ SA ∧ x ∈ closure (points U) \ wn e z} = _
  simp only [hz, true_and]
  exact (isClosed_closure.sdiff (wn_open hU e (SA_fine hz))).closure_eq

theorem lay_off : (P201.off U (lay c (e, z)) : Set ℂ) = wn e z := by
  show points U \ (lay c (e, z)).trace = _
  rw [lay_trace hU c e hz]
  ext x
  constructor
  · rintro ⟨h1, h2⟩; exact by_contra fun h3 => h2 ⟨subset_closure h1, h3⟩
  · exact fun h => ⟨wn_sub hU e (SA_fine hz) h, fun h1 => h1.2 h⟩

theorem ge_cls {x : ℂ} (hx : x ∈ wn e z) : Ge e x ∈ cls z := by
  obtain ⟨w, hw, rfl⟩ := hx
  rw [ge_fe hU e (cls_sub (SA_fine hz) hw)]; exact hw

theorem lay_const {C : Set ℂ} (hC : IsPreconnected C) (hs : C ⊆ wn e z) {x y : ℂ} (hx : x ∈ C) (hy : y ∈ C) :
    mlim z (Ge e x) = mlim z (Ge e y) := by
  have hF := SA_fine hz
  let A : ℝ → Set ℂ := fun v => localCoord (Fe e) '' {w | w ∈ cls z ∧ mlim z w = v}
  have h1 : ∀ v, IsOpen (A v) := fun v => fe_open hU e (mean_open hF v) fun w hw => cls_sub hF hw.1
  have h2 : ∀ {x}, x ∈ wn e z → ∀ v, x ∈ A v ↔ mlim z (Ge e x) = v := fun {x} hx v => by
    constructor
    · rintro ⟨w, ⟨hw, hv⟩, rfl⟩; rw [ge_fe hU e (cls_sub hF hw)]; exact hv
    · exact fun hv => ⟨_, ⟨ge_cls hU e hz hx, hv⟩, fe_ge hU e (wn_sub hU e hF hx)⟩
  have hl := Ty.lam_pos
  have h3 : Disjoint (A (-lam 4)) (A (lam 4)) := disjoint_left.2 fun x h4 h5 => by
    have hx : x ∈ wn e z := by obtain ⟨w, hw, rfl⟩ := h4; exact ⟨w, hw.1, rfl⟩
    have := ((h2 hx _).1 h4).symm.trans ((h2 hx _).1 h5)
    linarith
  have h4 : C ⊆ A (-lam 4) ∪ A (lam 4) := fun x hx =>
    (two_values hF (ge_cls hU e hz (hs hx))).imp (h2 (hs hx) _).2 (h2 (hs hx) _).2
  rcases hC.subset_or_subset (h1 _) (h1 _) h3 h4 with h | h
  · exact ((h2 (hs hx) _).1 (h hx)).trans ((h2 (hs hy) _).1 (h hy)).symm
  · exact ((h2 (hs hx) _).1 (h hx)).trans ((h2 (hs hy) _).1 (h hy)).symm

theorem lay_label {n : ℕ} (hn : rationalPoint n ∈ wn e z) : (lay c (e, z)).label n = c * heightGap + mlim z (Ge e (rationalPoint n)) := by
  show (if _ then _ else _) = _
  rw [ite_eq_left (wn_sub hU e (SA_fine hz) hn)]
  unfold mlS
  rw [ite_eq_left hz]

theorem lay_mean {x : ℂ} (hx : x ∈ wn e z) : layerMean U (lay c (e, z)) x = c * heightGap + mlim z (Ge e x) := by
  have ho := lay_off hU c e hz
  have hx' : x ∈ P201.off U (lay c (e, z)) := by show x ∈ (P201.off U (lay c (e, z)) : Set ℂ); rw [ho]; exact hx
  rw [P201.layerMean_eq, ite_eq_left hx']
  obtain ⟨h1, h2⟩ := P201.ix_spec hx'
  have h3 := P201.self_cmp h1.1
  have h4 : (P201.cmp (P201.off U (lay c (e, z))) (P201.ix (P201.off U (lay c (e, z))) x) : Set ℂ) ⊆ wn e z := by
    rw [← ho]; exact connectedComponentIn_subset _ _
  rw [lay_label hU c e hz (h4 h3), lay_const hU e hz isPreconnected_connectedComponentIn h4 h3 h2]

theorem lay_mean_off {x : ℂ} (hx : x ∉ wn e z) : layerMean U (lay c (e, z)) x = 0 := by
  rw [P201.layerMean_eq, ite_eq_right fun h => hx (by rw [← lay_off hU c e hz]; exact h)]

theorem lay_valid : ValidLayer U (lay c (e, z)) := by
  rw [P201.validLayer_iff, lay_trace hU c e hz]
  refine ⟨fun x hx => ?_, sdiff_subset⟩
  have hx : x ∈ closure (points U) \ points U := U.isOpen.frontier_eq ▸ hx
  exact ⟨hx.1, fun h => hx.2 (wn_sub hU e (SA_fine hz) h)⟩

theorem lay_two {n : ℕ} (hn : CellIndex U (lay c (e, z)) n) :
    (lay c (e, z)).label n = c * heightGap - heightGap ∨ (lay c (e, z)).label n = c * heightGap + heightGap := by
  have h1 : rationalPoint n ∈ wn e z := by rw [← lay_off hU c e hz]; exact hn.1
  rw [lay_label hU c e hz h1]
  rcases two_values (SA_fine hz) (ge_cls hU e hz h1) with h | h
  · left; rw [h, P207.lambda_four_eq_heightGap]; ring
  · right; rw [h, P207.lambda_four_eq_heightGap]

theorem lay_null (ht : Thin z) : volume ((lay c (e, z)).trace ∩ points U) = 0 := by
  have h1 : (lay c (e, z)).trace ∩ points U = localCoord (Fe e) '' (H \ cls z) := by
    rw [lay_trace hU c e hz]
    ext x
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩
      exact ⟨Ge e x, ⟨ge_mem hU e h2, fun h => h1 ⟨_, h, fe_ge hU e h2⟩⟩, fe_ge hU e h2⟩
    · rintro ⟨w, ⟨hw, hn⟩, rfl⟩
      have h2 := (fe_conf hU e).2.mapsTo hw
      refine ⟨⟨subset_closure h2, ?_⟩, h2⟩
      rintro ⟨u, hu, h3⟩
      exact hn ((fe_conf hU e).2.injOn (cls_sub (SA_fine hz) hu) hw h3 ▸ hu)
  rw [h1]
  refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (((fe_conf hU e).1.restrictScalars ℝ).mono sdiff_subset) ?_
  refine measure_mono_null (fun w hw => ?_) (ae_iff.1 (ae_cls ht))
  exact fun h => hw.2 (h hw.1)

end

theorem meas_lay {U : Window} (hU : IsJordanWindow U) (c : ℝ) : Measurable (lay (U := U) c) := by
  refine P201.meas_layer (fun n => ?_) fun n => ?_
  · have h1 : MeasurableSet {p : Ends U × Cvs | p.2 ∈ SA} := measurable_snd SA_meas
    have e : {p : Ends U × Cvs | ((lay c p).trace ∩ P201.bl n).Nonempty} =
        {p | p.2 ∈ SA} ∩ (({p | p.2 ∈ SA ∧ (P201.bl n : Set ℂ) ⊆ wn p.1 p.2} ∪ {_p | (P201.bl n : Set ℂ) ∩ closure (points U) = ∅}))ᶜ := by
      ext ⟨e, z⟩
      simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_union, not_or]
      by_cases hz : z ∈ SA
      swap
      · refine iff_of_false ?_ fun h => hz h.1
        rintro ⟨x, hx, -⟩
        have h2 : (lay c (e, z)).trace = ∅ := by
          show closure {x | z ∈ SA ∧ _} = _
          simp only [hz, false_and]; exact closure_empty
        rw [h2] at hx; exact hx
      have hsub := wn_sub hU e (SA_fine hz)
      rw [lay_trace hU c e hz]
      constructor
      · rintro ⟨x, ⟨hx1, hx2⟩, hx3⟩
        exact ⟨hz, fun h => hx2 (h.2 hx3), fun h => (h ▸ (⟨hx3, hx1⟩ : x ∈ (P201.bl n : Set ℂ) ∩ closure (points U)) : x ∈ (∅ : Set ℂ))⟩
      · rintro ⟨-, h2, h3⟩
        by_contra h4
        have h5 : closure (points U) ∩ P201.bl n ⊆ wn e z := fun x hx => by_contra fun h => h4 ⟨x, ⟨hx.1, h⟩, hx.2⟩
        obtain ⟨x, hx1, hx2⟩ := nonempty_iff_ne_empty.2 h3
        have h6 : (P201.bl n : Set ℂ) ⊆ points U :=
          (P201.bl_conn n).subset_of_closure_inter_subset U.isOpen ⟨x, hx1, hsub (h5 ⟨hx2, hx1⟩)⟩ (h5.trans hsub)
        exact h2 ⟨hz, fun x hx => h5 ⟨subset_closure (h6 hx), hx⟩⟩
    rw [e]
    exact h1.inter ((meas_inside hU (P201.bl n).isOpen).union (MeasurableSet.const _)).compl
  · show Measurable fun p : Ends U × Cvs => if rationalPoint n ∈ points U then c * heightGap + mlS (p.2, Ge p.1 (rationalPoint n)) else 0
    split_ifs
    · exact measurable_const.add (measurable_mlS.comp (measurable_snd.prodMk ((meas_ge hU _).comp measurable_fst)))
    · exact measurable_const

end CriticalFK.P210
