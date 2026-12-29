import CriticalFK.P2033Chart
import CriticalFK.P2033Pool
import CriticalFK.P1817Pools

/-! P2033, part 3: the loops of the sphere in a window, with their weights, read from both fields in the window; the list is right almost surely (`P1758.right_of` for any window). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P2033
open CriticalFK.I01 CriticalFK.P701 CriticalFK.P1758 CriticalFK.S15 CriticalFK.P1761
open S10 (WallSample AuxiliaryField LocalAuxiliaryField Occurs walls ValidSystem Enumerates unmarked localField auxiliaryLaw selectedWall)
open ST3 (Loop LoopCollection Occurrence occurrenceLoop)

variable {U : Window}

/-- The loop with number j among the walls read in the window. -/
def loopIn (R : LocalAuxiliaryField U → AuxiliaryField) (δ : LocalPair U) (j : ℕ) : Loop := (selectedWall (walls false (R δ.2)) j).loop

def There (R : LocalAuxiliaryField U → AuxiliaryField) (δ : LocalPair U) (j : ℕ) : Prop :=
  (walls false (R δ.2) j).isSome = true ∧ (loopIn R δ j).trace ⊆ onSphere U

/-- Its weight as read, zero if it is not there. -/
def raw (R : LocalAuxiliaryField U → AuxiliaryField) (Λ : Fld U × Loop → ℝ) (g : Shape) (δ : LocalPair U) (j : ℕ) : ℝ≥0∞ :=
  if There R δ j then ENNReal.ofReal (g.weight (Λ (δ.1,loopIn R δ j))) else 0

/-- The weight, zero if the whole weight is infinite. -/
def wgt (R : LocalAuxiliaryField U → AuxiliaryField) (Λ : Fld U × Loop → ℝ) (g : Shape) (δ : LocalPair U) (j : ℕ) : ℝ≥0∞ :=
  if ∑' k, raw R Λ g δ k = ∞ then 0 else raw R Λ g δ j

variable {R : LocalAuxiliaryField U → AuxiliaryField} {Λ : Fld U × Loop → ℝ} {g : Shape} {ℓ : ST2.State × Loop → ℝ}

theorem wgt_fin (δ : LocalPair U) : ∑' j, wgt R Λ g δ j ≠ ∞ := by
  unfold wgt
  split_ifs with h
  · simp
  · exact h

theorem loopIn_measurable (hh : S10.U6_1h) (hR : Measurable R) (j : ℕ) : Measurable fun δ => loopIn R δ j :=
  P209.measurable_loop.comp ((P203.measurable_selectedWall j).comp ((hh false).1.1.comp (hR.comp measurable_snd)))

theorem raw_measurable (hh : S10.U6_1h) (hR : Measurable R) (hΛ : Measurable Λ) (j : ℕ) : Measurable fun δ => raw R Λ g δ j := by
  have h1 : Measurable fun δ : LocalPair U => walls false (R δ.2) j :=
    (measurable_pi_apply j).comp ((hh false).1.1.comp (hR.comp measurable_snd))
  have ho : IsOpen (onSphere U) := OnePoint.isOpen_image_coe.2 U.isOpen
  exact Measurable.ite ((h1 P204.measurableSet_isSome).inter (loopIn_measurable hh hR j (P606.measurableSet_trace_subset ho)))
    ((weight_measurable g).comp (hΛ.comp (measurable_fst.prodMk (loopIn_measurable hh hR j)))).ennreal_ofReal measurable_const

theorem wgt_measurable (hh : S10.U6_1h) (hR : Measurable R) (hΛ : Measurable Λ) (j : ℕ) : Measurable fun δ => wgt R Λ g δ j :=
  Measurable.ite ((Measurable.tsum fun k => raw_measurable hh hR hΛ k) (measurableSet_singleton _)) measurable_const (raw_measurable hh hR hΛ j)

/-- The list of the window is right, with the right weights. -/
structure Fits (R : LocalAuxiliaryField U → AuxiliaryField) (Λ : Fld U × Loop → ℝ) (g : Shape) (ℓ : ST2.State × Loop → ℝ) (r : Place × WallSample) : Prop where
  there : ∀ j, wgt R Λ g (S16.localFields U (fieldsOf r)) j ≠ 0 → (loopIn R (S16.localFields U (fieldsOf r)) j).trace ⊆ onSphere U ∧
    ∃ i : Occurrence r.1.1.2, occurrenceLoop i = loopIn R (S16.localFields U (fieldsOf r)) j ∧
      wgt R Λ g (S16.localFields U (fieldsOf r)) j = loopWeight g ℓ r.1 (occurrenceLoop i)
  all : ∀ i : Occurrence r.1.1.2, (occurrenceLoop i).trace ⊆ onSphere U →
    ∃ j, wgt R Λ g (S16.localFields U (fieldsOf r)) j ≠ 0 ∧ occurrenceLoop i = loopIn R (S16.localFields U (fieldsOf r)) j
  once : ∀ j k, wgt R Λ g (S16.localFields U (fieldsOf r)) j ≠ 0 → wgt R Λ g (S16.localFields U (fieldsOf r)) k ≠ 0 →
    loopIn R (S16.localFields U (fieldsOf r)) j = loopIn R (S16.localFields U (fieldsOf r)) k → j = k

/-- What the walls of J must satisfy. -/
def WallsFit (R : LocalAuxiliaryField U → AuxiliaryField) (J : AuxiliaryField) : Prop :=
  P801.SameContainedWalls (onSphere U) (walls false J) (walls false (R (localField U J))) ∧ ValidSystem false (walls false (R (localField U J)))

theorem fits_of {r : Place × WallSample} (h1 : WallsFit R r.2.1) (h2 : P1761.Fits' r.2) (h3 : r.1.1.2 = unmarked r.2.2)
    (h4 : ∀ i : Occurrence r.1.1.2, (occurrenceLoop i).trace ⊆ onSphere U →
      Λ (restrictField U (fieldsOf r).1,occurrenceLoop i) = Real.exp r.1.2 * ℓ (r.1.1.1,occurrenceLoop i))
    (hℓ : Measurable ℓ) (hpos : ∀ i : Occurrence r.1.1.2, 0 < ℓ (r.1.1.1,occurrenceLoop i)) (hfin : total g ℓ r.1 ≠ ∞) : Fits R Λ g ℓ r := by
  set δ := S16.localFields U (fieldsOf r) with hδ
  obtain ⟨m2, m3⟩ := h1
  change P801.SameContainedWalls (onSphere U) (walls false r.2.1) (walls false (R δ.2)) at m2
  change ValidSystem false (walls false (R δ.2)) at m3
  obtain ⟨g1, g2, g3⟩ := h2
  rw [← h3] at g3
  have occ : ∀ j, There R δ j → walls false (R δ.2) j = some (selectedWall (walls false (R δ.2)) j) := fun j h => by
    obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 h.1
    rw [selectedWall, hW]; rfl
  have ht : ∀ j, There R δ j → ∃ i : Occurrence r.1.1.2, occurrenceLoop i = loopIn R δ j := fun j hj => by
    obtain ⟨V, hV, hVs⟩ := m2.2 _ ⟨j, occ j hj⟩ hj.2
    obtain ⟨W, hW, hWV⟩ := g2.2 V hV
    obtain ⟨i, hi⟩ := occurs_loop g3 hW (by rw [hWV]; exact (g1.1 V hV).1.1)
    exact ⟨i, hi.trans (hWV.trans hVs.1)⟩
  have hraw : ∀ j, There R δ j → ∃ i : Occurrence r.1.1.2, occurrenceLoop i = loopIn R δ j ∧ raw R Λ g δ j = loopWeight g ℓ r.1 (occurrenceLoop i) := fun j hj => by
    obtain ⟨i, hi⟩ := ht j hj
    refine ⟨i, hi, ?_⟩
    rw [raw, ite_eq_left hj, loopWeight, ← h4 i (by rw [hi]; exact hj.2), hi]; rfl
  have honce : ∀ j k, There R δ j → There R δ k → loopIn R δ j = loopIn R δ k → j = k := fun j k hj hk hjk => by
    refine m3.2.1 j k _ _ (occ j hj) (occ k hk) ?_
    by_contra hne
    have hd := m3.2.2.2 _ _ ⟨j, occ j hj⟩ ⟨k, occ k hk⟩ hne
    have hjk' : (selectedWall (walls false (R δ.2)) j).loop = (selectedWall (walls false (R δ.2)) k).loop := hjk
    rw [hjk', disjoint_self] at hd
    exact (range_nonempty _ : (selectedWall (walls false (R δ.2)) k).loop.trace.Nonempty).ne_empty hd
  have hT : ∀ j, raw R Λ g δ j ≠ 0 → There R δ j := fun j hj => by
    by_contra h; exact hj (ite_eq_right h)
  have hsum : ∑' k, raw R Λ g δ k ≠ ∞ := by
    let J := {j | There R δ j}
    choose i hi hw using fun j : J => hraw j j.2
    have hinj : Function.Injective i := fun j k e => Subtype.ext (honce j k j.2 k.2 (by rw [← hi, ← hi, e]))
    have hs : (Function.support fun k => raw R Λ g δ k) ⊆ J := fun k hk => hT k hk
    rw [← tsum_subtype_eq_of_support_subset hs, tsum_congr hw]
    refine ne_top_of_le_ne_top hfin ((ENNReal.tsum_comp_le_tsum_of_injective hinj fun i => loopWeight g ℓ r.1 (occurrenceLoop i)).trans ?_)
    exact (counting_int (Γ := r.1.1.2) ((loopWeight_measurable g hℓ).comp (measurable_const.prodMk measurable_id))).ge
  have hwr : ∀ j, wgt R Λ g δ j = raw R Λ g δ j := fun j => ite_eq_right hsum
  refine ⟨fun j hj => ?_, fun i hi => ?_, fun j k hj hk => ?_⟩
  · rw [hwr] at hj ⊢
    exact ⟨(hT j hj).2, hraw j (hT j hj)⟩
  · obtain ⟨V, hV, hVi⟩ := P706.occurrence_wall g3 i
    obtain ⟨X, hX, hVX⟩ := g2.1 V hV
    have e2 : X.loop = occurrenceLoop i := by rw [← hVi, hVX]
    obtain ⟨Y, ⟨j, hj⟩, hYs⟩ := m2.1 X hX (by rw [e2]; exact hi)
    have e3 : loopIn R δ j = X.loop := by
      have : selectedWall (walls false (R δ.2)) j = Y := by rw [selectedWall, hj]; rfl
      rw [loopIn, this]; exact hYs.1.symm
    have hjT : There R δ j := ⟨by rw [hj]; rfl, by rw [e3, e2]; exact hi⟩
    refine ⟨j, ?_, by rw [e3, e2]⟩
    obtain ⟨i', -, hw⟩ := hraw j hjT
    rw [hwr, hw]
    exact (ENNReal.ofReal_pos.2 (weight_pos g (mul_pos (Real.exp_pos _) (hpos i')))).ne'
  · rw [hwr] at hj hk
    exact honce j k (hT j hj) (hT k hk)

/-- The lists of finitely many windows are right almost surely. -/
theorem fits_ae (H : WallInputs) {n : ℕ} {U : Fin n → Window} {R : ∀ i, LocalAuxiliaryField (U i) → AuxiliaryField}
    (hR : ∀ i, ∀ᵐ J ∂auxiliaryLaw, WallsFit (R i) J) {Λ : ∀ i, Fld (U i) × Loop → ℝ} (hℓ : Measurable ℓ)
    (hΛ : ∀ i, ∀ᵐ T ∂sphereLoops, ∀ (h : ℝ) (k : Occurrence T.2), (occurrenceLoop k).trace ⊆ onSphere (U i) →
      Λ i (restrictField (U i) (shift (ST2.localField 2 T.1.1) h),occurrenceLoop k) = Real.exp h * ℓ (T.1,occurrenceLoop k))
    (hpos : ∀ᵐ T ∂sphereLoops, ∀ i : Occurrence T.2, 0 < ℓ (T.1,occurrenceLoop i))
    {S : Measure Place} [IsProbabilityMeasure S] (hS : S ≪ sphereLoops.prod (gaussianReal 0 1)) (htot : ∀ᵐ X ∂S, total g ℓ X ≠ ∞) :
    ∀ᵐ r ∂S ⊗ₘ addedKernel, Single r.1.1.2 ∧ ∀ i, Fits (R i) (Λ i) g ℓ r := by
  have : IsMarkovKernel fieldCompanionKernel := (P513.FieldCompanionExtension_of H.cle H.six.1).1
  have h1 := added_ae H.cle H.six.1 (p := fun w => (∀ i, WallsFit (R i) w.1) ∧ P1761.Fits' w) (fun Q hQ => by
    have h2 := ae_all_iff.2 hR
    rw [← hQ.2.1] at h2
    exact (ae_of_ae_map measurable_fst.aemeasurable h2).and (P1761.coupled_fits H hQ)) hS
  have h2 : ∀ᵐ X ∂S, _ := hS.ae_le (Measure.quasiMeasurePreserving_fst.ae ((ae_all_iff.2 hΛ).and (hpos.and (single_ae H.cle H.six.1))))
  filter_upwards [h1, P599.ae_fst_compProd S addedKernel (h2.and htot)] with r k1 k2
  exact ⟨k2.1.2.2, fun i => fits_of (k1.2.1 i) k1.2.2 k1.1 (fun k hk => k2.1.1 i r.1.2 k hk) hℓ k2.1.2.1 k2.2⟩

end CriticalFK.P2033
#print axioms CriticalFK.P2033.fits_ae
