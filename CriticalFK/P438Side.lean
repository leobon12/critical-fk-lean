import CriticalFK.P438Time

/-! P438, part B: `MoT.S13V` parts C, D with the length `S41.bank` (valid at γ = 2) in place of `bankLen`.
The length on the chord is the same from both sides; it is diffuse with full support. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S13C0 MoT.S12E1 MoT.S13V
open IGBlueprint.Lib.N5_3Fin (Good shore)
open CriticalFK.S41 (bank chainPos SeamMatched)
open scoped ENNReal Classical

namespace CriticalFK.P438


variable {γ : ℝ} {r : RawChain (Dec hWin 1)} {d : Side → CutData} {s : Side}

/-- The two lists of a chain in which the inner banks match. -/
structure Seamed (γ : ℝ) (r : RawChain (Dec hWin 1)) (d : Side → CutData) : Prop where
  list : ∀ s, Listed r s (d s)
  seam : SeamMatched γ (d .left) .right (d .right) .left
  diff : ∀ s m, ((d s).out m).isSome → diffuseSupport (Ioi 0) (bank γ (fieldAt (d s).out m) s.opp)

theorem beadTime_compl {e : CutData} (hL : Listed r s e) (i : ℕ) {A : Set ℝ} (hA : MeasurableSet A)
    (h : ∀ m, (e.out m).isSome → e.idx m = i → Disjoint A (Ioo ((e.piece m).a s.opp) ((e.piece m).b s.opp))) : beadTime γ e s i A = 0 := by
  rw [beadTime_apply hL hA]
  refine ENNReal.tsum_eq_zero.2 fun m => ?_
  split_ifs with hm
  · exact bankTime_compl (hL.piece m hm.1).2 hA (h m hm.1 hm.2)
  · rfl

/-- The mass is on the times in `(0, 1)`. -/
theorem beadTime_out {e : CutData} (hL : Listed r s e) (i : ℕ) : beadTime γ e s i (Ioo 0 1)ᶜ = 0 := by
  refine beadTime_compl hL i measurableSet_Ioo.compl fun m hm _ => disjoint_left.2 fun t ht ht' => ht ?_
  obtain ⟨h0, -, h1⟩ := times (hL.piece m hm).2 s.opp
  exact ⟨h0.trans_lt ht'.1, ht'.2.trans_le h1⟩

theorem beadTime_zero {e : CutData} (hL : Listed r s e) (i : ℕ) : beadTime γ e s i (Iic 0) = 0 :=
  measure_mono_null (t := (Ioo (0 : ℝ) 1)ᶜ) (fun _ ht h => not_lt.2 (show _ ≤ (0 : ℝ) from ht) h.1) (beadTime_out hL i)

/-- The mass of the contacts with the ray `s` is zero, seen from the side `s`. -/
theorem beadTime_contacts {e : CutData} (hL : Listed r s e) {i : ℕ} (hi : (r i).isSome) : beadTime γ e s i (Off s (crv r i))ᶜ = 0 := by
  refine beadTime_compl hL i (isOpen_off s _).measurableSet.compl fun m hm h => disjoint_left.2 fun t ht ht' => ht ?_
  subst h
  exact piece_off (hL.good _ hi).1 (hL.piece m hm).2 ht'

section

variable (hS : Seamed γ r d) {i : ℕ} (hi : (r i).isSome)
include hS

/-- The position of the time `t` in the bead `i`, seen from the side `s`. -/
def pos (γ : ℝ) (r : RawChain (Dec hWin 1)) (d : Side → CutData) (s : Side) (i : ℕ) (t : ℝ) : ℝ≥0∞ :=
  start γ r (d s) s i + beadTime γ (d s) s i (Iic t)

include hi

theorem pos_off (s : Side) {t : ℝ} (ht : t ∈ Off s (crv r i)) : pos γ r d s i t < ⊤ := by
  obtain ⟨m, x, hm, rfl, hx, rfl⟩ := (hS.list s).at hi ht
  rw [pos, ← bankPos_eq (hS.list s) hm hx]
  cases s
  exacts [hS.seam.1 m x hm hx, hS.seam.2.1 m x hm hx]

theorem pos_both {t : ℝ} (ht : ∀ s, t ∈ Off s (crv r i)) : pos γ r d .left i t = pos γ r d .right i t := by
  obtain ⟨m, x, hm, h1, hx, e1⟩ := (hS.list .left).at hi (ht .left)
  obtain ⟨m', y, hm', h2, hy, e2⟩ := (hS.list .right).at hi (ht .right)
  have := (hS.seam.2.2 m m' x y hm hm' hx hy).1 ⟨h1.trans h2.symm, e1.trans e2.symm⟩
  have h3 := bankPos_eq (γ := γ) (hS.list .left) hm hx
  have h4 := bankPos_eq (γ := γ) (hS.list .right) hm' hy
  rw [h1, e1] at h3; rw [h2, e2] at h4
  exact h3.symm.trans (this.trans h4)

theorem pos_fin (s : Side) {t : ℝ} (ht : t < 1) : pos γ r d s i t < ⊤ := by
  obtain ⟨hc, h0⟩ := (hS.list s).good i hi
  obtain ⟨v, hv, hv'⟩ := off_both hc h0 (le_max_right t 0) (max_lt ht one_pos) le_rfl
  refine lt_of_le_of_lt ?_ (pos_off hS hi s (hv' s))
  exact add_le_add_right (measure_mono (Iic_subset_Iic.2 ((le_max_left _ _).trans hv.1.le))) _

theorem start_fin (s : Side) : start γ r (d s) s i < ⊤ := le_self_add.trans_lt (pos_fin hS hi s one_pos)

theorem time_fin (s : Side) {t : ℝ} (ht : t < 1) : beadTime γ (d s) s i (Iic t) < ⊤ := le_add_self.trans_lt (pos_fin hS hi s ht)

/-- The two sides give the same position at every time. -/
theorem pos_side {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : pos γ r d .left i t = pos γ r d .right i t := by
  obtain ⟨hc, hz⟩ := (hS.list .left).good i hi
  have hv : ∀ n : ℕ, ∃ v ∈ Ioo t (t + (1 - t) / (n + 1)), ∀ s, v ∈ Off s (crv r i) := fun n => by
    have hn : (0 : ℝ) < (1 - t) / (n + 1) := div_pos (by linarith) (by positivity)
    refine off_both hc hz h0 (by linarith) ?_
    have : (1 - t) / ((n : ℝ) + 1) ≤ 1 - t := div_le_self (by linarith) (by have := n.cast_nonneg (α := ℝ); linarith)
    linarith
  choose v hv1 hv2 using hv
  have hlim : Tendsto v atTop (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => (hv1 n).1.le) (fun n => (hv1 n).2.le)
    have := (tendsto_const_div_atTop_nhds_zero_nat (1 - t)).comp (tendsto_add_atTop_nat 1)
    simpa using tendsto_const_nhds (x := t) |>.add this
  have key : ∀ s, Tendsto (fun n => pos γ r d s i (v n)) atTop (𝓝 (pos γ r d s i t)) := fun s => by
    have hw : Tendsto (fun a => beadTime γ (d s) s i (Iic a)) (𝓝[>] t) (𝓝 (beadTime γ (d s) s i (Iic t))) := by
      obtain ⟨w, hw⟩ := nonempty_Ioo.2 h1
      have := tendsto_measure_biInter_gt (μ := beadTime γ (d s) s i) (s := Iic) (a := t) (fun _ _ => measurableSet_Iic.nullMeasurableSet)
        (fun _ _ _ h => Iic_subset_Iic.2 h) ⟨w, hw.1, (time_fin hS hi s hw.2).ne⟩
      rwa [show (⋂ a > t, Iic a) = Iic t from Subset.antisymm
        (fun x hx => le_of_forall_gt_imp_ge_of_dense fun a ha => mem_iInter₂.1 hx a ha) (fun x hx => mem_iInter₂.2 fun a ha => (show x ≤ t from hx).trans (le_of_lt ha))] at this
    exact tendsto_const_nhds.add (hw.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, .of_forall fun n => (hv1 n).1⟩))
  exact tendsto_nhds_unique (key .left) ((key .right).congr fun n => (pos_both hS hi (hv2 n)).symm)

theorem start_side : start γ r (d .left) .left i = start γ r (d .right) .right i := by
  have := pos_side hS hi le_rfl one_pos
  rwa [pos, pos, beadTime_zero (hS.list _), beadTime_zero (hS.list _), add_zero, add_zero] at this

/-- **The length on the chord of a bead is the same from both sides**, as a measure. -/
theorem time_eq : beadTime γ (d .left) .left i = beadTime γ (d .right) .right i := by
  have h1 : ∀ t < (1 : ℝ), beadTime γ (d .left) .left i (Iic t) = beadTime γ (d .right) .right i (Iic t) := fun t ht => by
    rcases le_or_gt 0 t with h0 | h0
    · have := pos_side hS hi h0 ht
      rw [pos, pos, start_side hS hi] at this
      exact (ENNReal.add_right_inj (start_fin hS hi .right).ne).1 this
    · rw [measure_mono_null (Iic_subset_Iic.2 h0.le) (beadTime_zero (hS.list _) i), measure_mono_null (Iic_subset_Iic.2 h0.le) (beadTime_zero (hS.list _) i)]
  have hT : ∀ n : ℕ, (1 : ℝ) - 1 / ((n : ℝ) + 1) < 1 := fun n => sub_lt_self _ (by positivity)
  have h2 : ∀ n : ℕ, (beadTime γ (d .left) .left i).restrict (Iic (1 - 1 / ((n : ℝ) + 1))) =
      (beadTime γ (d .right) .right i).restrict (Iic (1 - 1 / ((n : ℝ) + 1))) := fun n => by
    have : IsFiniteMeasure ((beadTime γ (d .left) .left i).restrict (Iic (1 - 1 / ((n : ℝ) + 1)))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact time_fin hS hi .left (hT n)⟩
    refine Measure.ext_of_Iic _ _ fun a => ?_
    rw [Measure.restrict_apply measurableSet_Iic, Measure.restrict_apply measurableSet_Iic, Iic_inter_Iic]
    exact h1 _ ((min_le_right _ _).trans_lt (hT n))
  have h3 := Measure.restrict_iUnion_congr.2 h2
  have hsub : Ioo (0 : ℝ) 1 ⊆ ⋃ n : ℕ, Iic (1 - 1 / ((n : ℝ) + 1)) := fun t ht => by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 ht.2)
    exact mem_iUnion.2 ⟨n, show t ≤ 1 - 1 / ((n : ℝ) + 1) by linarith⟩
  have h4 : ∀ s, (beadTime γ (d s) s i).restrict (⋃ n : ℕ, Iic (1 - 1 / ((n : ℝ) + 1))) = beadTime γ (d s) s i := fun s =>
    Measure.restrict_eq_self_of_ae_mem (measure_mono_null (compl_subset_compl.2 hsub) (beadTime_out (hS.list s) i))
  rwa [h4 .left, h4 .right] at h3

end


/-! ## The measure on the sphere -/


variable {i : ℕ}

/-- The length on the chord of the bead `i`, as a measure on the sphere. -/
def lenOf (γ : ℝ) (r : RawChain (Dec hWin 1)) (d : Side → CutData) (i : ℕ) : Measure Sph :=
  (beadTime γ (d .left) .left i).map (crv r i).run


variable (hS : Seamed γ r d) (hi : (r i).isSome)
include hS hi

theorem time_side (s : Side) : beadTime γ (d .left) .left i = beadTime γ (d s) s i := by
  cases s
  exacts [rfl, time_eq hS hi]

/-- Mass of an arc. -/
theorem lenOf_image {A : Set ℝ} (hA : MeasurableSet A) (hsub : A ⊆ Ioo 0 1) (s : Side) :
    lenOf γ r d i ((crv r i).run '' A) = beadTime γ (d s) s i A := by
  have hc := (hS.list .left).good i hi
  have hm := meas_run hc.1.1 hA hsub
  rw [lenOf, Measure.map_apply (cont_run _).measurable hm, time_side hS hi s]
  refine measure_congr ?_
  have h2 : ∀ᵐ t ∂beadTime γ (d s) s i, t ∈ Ioo (0 : ℝ) 1 := beadTime_out (hS.list s) i
  filter_upwards [h2] with t ht
  refine propext ⟨?_, fun h => ⟨t, h, rfl⟩⟩
  rintro ⟨u, hu, e⟩
  exact hc.1.1 (Ioo_subset_Icc_self (hsub hu)) (Ioo_subset_Icc_self ht) e ▸ hu

theorem atom (s : Side) (t : ℝ) : beadTime γ (d s) s i {t} = 0 := by
  rw [beadTime_apply (hS.list s) (measurableSet_singleton t)]
  refine ENNReal.tsum_eq_zero.2 fun m => ?_
  split_ifs with hm
  swap; · rfl
  have hp := ((hS.list s).piece m hm.1).2
  rw [bankTime_apply hp (measurableSet_singleton t)]
  by_cases h : ∃ x, 0 < x ∧ ((d s).piece m).u s.opp x = t
  · obtain ⟨x, hx, e⟩ := h
    refine measure_mono_null ?_ ((hS.diff s m hm.1).1 x)
    rintro y ⟨hy, hy'⟩
    exact (runs_in hp).2.2.2.2.1.injOn hy hx ((show _ = t from hy').trans e.symm)
  · refine measure_mono_null (t := ∅) ?_ measure_empty
    rintro y ⟨hy, hy'⟩; exact h ⟨y, hy, hy'⟩

theorem mass_pos {t u : ℝ} (h0 : 0 ≤ t) (htu : t < u) (hu : u ≤ 1) : 0 < beadTime γ (d .left) .left i (Ioo t u) := by
  obtain ⟨hc, hz⟩ := (hS.list .left).good i hi
  obtain ⟨v, hv, hv'⟩ := off_dense hc hz .left h0 htu hu
  obtain ⟨m, x, hm, rfl, hx, rfl⟩ := (hS.list .left).at hi hv'
  have hp := ((hS.list .left).piece m hm).2
  have h1 : bankTime γ (d .left) .left m (Ioo t u) ≤ beadTime γ (d .left) .left ((d .left).idx m) (Ioo t u) := by
    rw [beadTime_apply (hS.list _) measurableSet_Ioo]
    refine le_of_eq_of_le ?_ (ENNReal.le_tsum m)
    rw [ite_eq_left ⟨hm, rfl⟩]
  refine lt_of_lt_of_le ?_ h1
  rw [bankTime_apply hp measurableSet_Ioo]
  exact (hS.diff .left m hm).2 _ (fun y hy => hy.1) ((runs_in hp).2.2.2.1.isOpen_inter_preimage isOpen_Ioi isOpen_Ioo) ⟨x, hx, hv⟩

theorem arc : Arc (lenOf γ r d i) (crv r i) where
  simple := ((hS.list .left).good i hi).1.1
  atom z := by
    rw [lenOf, Measure.map_apply (cont_run _).measurable (measurableSet_singleton z)]
    have h2 : ∀ᵐ t ∂beadTime γ (d .left) .left i, t ∈ Ioo (0 : ℝ) 1 := beadTime_out (hS.list _) i
    by_cases h : ∃ t ∈ Ioo (0 : ℝ) 1, (crv r i).run t = z
    · obtain ⟨t, ht, e⟩ := h
      refine measure_mono_null (t := {t} ∪ (Ioo 0 1)ᶜ) (fun u hu => ?_) (measure_union_null (atom hS hi .left t) h2)
      by_cases h' : u ∈ Ioo (0 : ℝ) 1
      · exact Or.inl (((hS.list .left).good i hi).1.1 (Ioo_subset_Icc_self h') (Ioo_subset_Icc_self ht) ((show _ = z from hu).trans e.symm))
      · exact Or.inr h'
    · exact measure_mono_null (fun u hu h' => h ⟨u, h', hu⟩) h2
  pos t u h0 h1 h2 := by
    rw [lenOf_image hS hi measurableSet_Ioo (Ioo_subset_Ioo h0 h2) .left]; exact mass_pos hS hi h0 h1 h2
  fin u hu := by
    rcases le_or_gt u 0 with h | h
    · simp [Ioo_eq_empty (not_lt.2 h)]
    rw [lenOf_image hS hi measurableSet_Ioo (Ioo_subset_Ioo le_rfl hu.le) .left]
    exact (measure_mono fun t ht => ht.2.le).trans_lt (time_fin hS hi .left hu)

theorem len_time (s : Side) {t : ℝ} (ht : t ≤ 1) : len (lenOf γ r d i) (crv r i) t = beadTime γ (d s) s i (Iic t) := by
  rw [len, lenOf_image hS hi measurableSet_Ioo (Ioo_subset_Ioo le_rfl ht) s]
  refine le_antisymm (measure_mono fun u hu => hu.2.le) ?_
  refine (measure_mono (t := Ioo 0 t ∪ ({t} ∪ (Ioo 0 1)ᶜ)) fun u hu => ?_).trans
    ((measure_union_le _ _).trans (by rw [measure_union_null (atom hS hi s t) (beadTime_out (hS.list s) i), add_zero]))
  rcases (show u ≤ t from hu).eq_or_lt with rfl | h
  · exact Or.inr (Or.inl rfl)
  · by_cases h' : u ∈ Ioo (0 : ℝ) 1
    exacts [Or.inl ⟨h'.1, h⟩, Or.inr (Or.inr h')]

theorem len_one (s : Side) : len (lenOf γ r d i) (crv r i) 1 = beadTime γ (d s) s i univ := by
  rw [len_time hS hi s le_rfl]
  refine le_antisymm (measure_mono (subset_univ _)) ?_
  have h0 : beadTime γ (d s) s i (Iic (1 : ℝ))ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 fun t (ht : t ∈ Ioo (0 : ℝ) 1) => ht.2.le) (beadTime_out (hS.list s) i)
  rw [← measure_add_measure_compl (measurableSet_Iic (a := (1 : ℝ))) (μ := beadTime γ (d s) s i), h0, add_zero]

theorem pos_len (s : Side) {t : ℝ} (ht : t ≤ 1) : pos γ r d s i t = start γ r (d .left) .left i + len (lenOf γ r d i) (crv r i) t := by
  rw [pos, len_time hS hi s ht]
  cases s
  exacts [rfl, by rw [start_side hS hi]]

theorem total_pos : 0 < beadTime γ (d .left) .left i univ :=
  (mass_pos hS hi le_rfl one_pos le_rfl).trans_le (measure_mono (subset_univ _))


end CriticalFK.P438
