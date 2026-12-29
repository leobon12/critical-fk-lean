import CriticalFK.P1348Plane
import CriticalFK.P202Measurable
import IGBlueprint.Lib.N34_2_SelectedProjection

/-! P1348, 3: the cells of an open set `O` in a fixed window, with labels which are read from a
distribution near the first rational point of every cell, as a layer of that window. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1348
open S10 MoT.S05M2 P202

/-- The cell of number `i` of an open set. -/
def cel (O : Window) (i : ℕ) : Window :=
  if Lead rationalPoint O i then cpt O (rationalPoint i) else ⊥

theorem measurable_cel (i : ℕ) : Measurable fun O : Window => cel O i :=
  Measurable.ite (measurableSet_lead rationalPoint i)
    (measurable_cpt.comp (measurable_id.prodMk measurable_const)) measurable_const

theorem cel_of {O : Window} {i : ℕ} (h : Lead rationalPoint O i) :
    cel O i = cpt O (rationalPoint i) := ite_eq_left h

theorem cel_le (O : Window) (i : ℕ) : cel O i ≤ O := by
  unfold cel
  split_ifs
  · exact cpt_sub _ _
  · exact bot_le

/-- The bump of radius `2^-k` at the rational point `i`. -/
def rbump (i k : ℕ) : ContDiffBump (rationalPoint i) :=
  ⟨(1 / 2 : ℝ) ^ (k + 1), (1 / 2 : ℝ) ^ k, by positivity,
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self k)⟩

def rtest (i k : ℕ) : PlaneTest :=
  ⟨(rbump i k).normed volume, (rbump i k).contDiff_normed, (rbump i k).hasCompactSupport_normed,
    fun _ _ => trivial⟩

theorem rtest_supp (i k : ℕ) :
    tsupport (rtest i k : ℂ → ℝ) = closedBall (rationalPoint i) ((1 / 2 : ℝ) ^ k) :=
  (rbump i k).tsupport_normed_eq

theorem rtest_mass (i k : ℕ) : ∫ z, rtest i k z = 1 := (rbump i k).integral_normed

/-- The label at the rational point `i`. -/
def lab (g : PlaneField) (i : ℕ) : ℝ := limUnder atTop fun k => g (rtest i k)

theorem measurable_lab (i : ℕ) : Measurable fun g : PlaneField => lab g i :=
  measurable_limUnder fun k => LQGMetric.measurable_distOn_apply (rtest i k)

theorem lab_eq {W O : Window} (hO : O ≤ W) {g : PlaneField} {v : ℂ → ℝ} {l : ℝ} {i : ℕ}
    (hg : ∀ φ : PlaneTest, tsupport φ ⊆ points W → g φ = ∫ z, v z * φ z)
    (hi : Lead rationalPoint O i) (hv : ∀ z ∈ points (cel O i), v z = l) : lab g i = l := by
  have hmem : rationalPoint i ∈ points (cel O i) := by
    rw [cel_of hi]; exact mem_cpt hi.1
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (cel O i).isOpen _ hmem
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (show (1 / 2 : ℝ) < 1 by norm_num)
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop n] with k hk
  have hsub : tsupport (rtest i k : ℂ → ℝ) ⊆ points (cel O i) := by
    rw [rtest_supp]
    refine (closedBall_subset_ball ?_).trans hb
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans_lt hn
  rw [hg _ (hsub.trans ((cel_le O i).trans hO))]
  have h1 : ∀ z, v z * rtest i k z = l * rtest i k z := fun z => by
    by_cases hz : z ∈ tsupport (rtest i k : ℂ → ℝ)
    · rw [hv z (hsub hz)]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]
  simp only [h1]
  rw [integral_const_mul, rtest_mass, mul_one]

/-- The layer of the open set `O` in the window `W`. -/
def lyr (W O : Window) (g : PlaneField) : Layer :=
  ⟨⟨closure (points W) \ points O, isClosed_closure.sdiff O.isOpen⟩, lab g⟩

theorem lyr_trace (W O : Window) (g : PlaneField) :
    (lyr W O g).trace = closure (points W) \ points O := rfl

/-- The part of an open set in a closed set is a countable union of compact sets. -/
theorem compacts {F G : Set ℂ} (hF : IsClosed F) (hG : IsOpen G) :
    ∃ K : ℕ → Set ℂ, (∀ n, IsCompact (K n)) ∧ ⋃ n, K n = F ∩ G := by
  obtain ⟨A, hA, hAG, hAu, -⟩ := hG.exists_iUnion_isClosed
  refine ⟨fun p => (closedBall 0 p.unpair.1 ∩ F) ∩ A p.unpair.2, fun p =>
    ((isCompact_closedBall _ _).inter_right hF).inter_right (hA _), ?_⟩
  ext z
  simp only [mem_iUnion, mem_inter_iff]
  constructor
  · rintro ⟨p, ⟨-, h1⟩, h2⟩
    exact ⟨h1, hAG _ h2⟩
  · rintro ⟨h1, h2⟩
    rw [← hAu] at h2
    obtain ⟨n, hn⟩ := mem_iUnion.1 h2
    obtain ⟨m, hm⟩ := exists_nat_ge ‖z‖
    exact ⟨Nat.pair m n, by simpa [Nat.unpair_pair] using ⟨⟨hm, h1⟩, hn⟩⟩

theorem measurable_lyr (W : Window) :
    Measurable fun p : Window × PlaneField => lyr W p.1 p.2 := by
  refine measurable_iff_comap_le.2 ?_
  show MeasurableSpace.comap _ (MeasurableSpace.comap Layer.trace planeHitting ⊔
    MeasurableSpace.comap Layer.label inferInstance) ≤ _
  rw [MeasurableSpace.comap_sup, sup_le_iff]
  constructor
  · rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
    refine @measurable_generateFrom _ _ _ _ _ ?_
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨K, hK, hKu⟩ := compacts (isClosed_closure (s := points W)) hG
    have e : (Layer.trace ∘ fun p : Window × PlaneField => lyr W p.1 p.2) ⁻¹' {A | (A ∩ G).Nonempty} =
        (⋂ n, {p : Window × PlaneField | K n ⊆ points p.1})ᶜ := by
      ext p
      simp only [mem_preimage, Function.comp_apply, lyr_trace, mem_ofPred_eq, mem_compl_iff,
        mem_iInter, ← iUnion_subset_iff, hKu]
      rw [not_subset]
      constructor
      · rintro ⟨z, ⟨h1, h2⟩, h3⟩; exact ⟨z, ⟨h1, h3⟩, h2⟩
      · rintro ⟨z, ⟨h1, h3⟩, h2⟩; exact ⟨z, ⟨h1, h2⟩, h3⟩
    rw [e]
    exact (MeasurableSet.iInter fun n =>
      measurable_fst (Lib.N34_2.measurableSet_window_subset (hK n))).compl
  · rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
    exact measurable_pi_iff.2 fun i => (measurable_lab i).comp measurable_snd

section Read
variable {W O : Window} (hO : O ≤ W) (g : PlaneField)
include hO

theorem offL_lyr : offL W (lyr W O g) = O := by
  apply TopologicalSpace.Opens.ext
  show points (offL W (lyr W O g)) = points O
  rw [points_offL, lyr_trace]
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    by_contra h
    exact h2 ⟨subset_closure h1, h⟩
  · intro h
    exact And.intro (hO h) fun h2 : z ∈ closure (points W) \ points O => h2.2 h

theorem index_lyr (i : ℕ) : CellIndex W (lyr W O g) i ↔ Lead rationalPoint O i := by
  rw [cellIndex_iff, offL_lyr hO]

theorem cell_lyr (i : ℕ) : cell W (lyr W O g) i = cel O i := by
  rw [cell_eq, cel, offL_lyr hO]
  exact if_congr (index_lyr hO g i) rfl rfl

theorem conn_lyr (h : IsConnected (points O)ᶜ) :
    IsConnected ((lyr W O g).trace ∪ (points W)ᶜ) := by
  have e : (lyr W O g).trace ∪ (points W)ᶜ = (points O)ᶜ := by
    rw [lyr_trace]
    ext z
    constructor
    · rintro (h | h)
      · exact h.2
      · exact fun h2 => h (hO h2)
    · intro h
      by_cases hz : z ∈ points W
      · exact Or.inl ⟨subset_closure hz, h⟩
      · exact Or.inr hz
  rw [e]; exact h

omit hO in
theorem null_lyr (h : volume (points W \ points O) = 0) :
    volume ((lyr W O g).trace ∩ points W) = 0 :=
  measure_mono_null (fun z (hz : z ∈ (closure (points W) \ points O) ∩ points W) =>
    And.intro hz.2 hz.1.2) h

theorem valid_lyr : ValidLayer W (lyr W O g) := by
  refine ⟨?_, sdiff_subset, fun i hi => ?_, fun z hz => ?_, fun n m hnm => ?_⟩
  · intro z hz
    exact ⟨frontier_subset_closure hz, fun h => (disjoint_frontier_iff_isOpen.2 W.isOpen).le_bot
      ⟨hz, hO h⟩⟩
  · have h1 := (index_lyr hO g i).1 hi
    rw [cell_lyr hO, cel_of h1]
    exact isConnected_connectedComponentIn_iff.2 h1.1
  · exact exists_cell hz
  · exact disjoint_left.2 fun z h1 h2 => hnm (cell_unique h1 h2)

/-- The mean of the layer is the recorded height function off the closed set. -/
theorem mean_lyr {v : ℂ → ℝ} (hg : ∀ φ : PlaneTest, tsupport φ ⊆ points W → g φ = ∫ z, v z * φ z)
    (hv : ∀ i, Lead rationalPoint O i → ∃ l, ∀ z ∈ points (cel O i), v z = l) {z : ℂ}
    (hz : z ∈ points O) : layerMean W (lyr W O g) z = v z := by
  have h1 : z ∈ points W \ (lyr W O g).trace := by
    rw [← points_offL, offL_lyr hO]; exact hz
  obtain ⟨n, hn⟩ := exists_cell h1
  have h2 := (index_lyr hO g n).1 (index_of_mem hn)
  obtain ⟨l, hl⟩ := hv n h2
  rw [layerMean_of_mem hn, show (lyr W O g).label n = lab g n from rfl, lab_eq hO hg h2 hl]
  rw [cell_lyr hO] at hn
  exact (hl z hn).symm

end Read
end CriticalFK.P1348
