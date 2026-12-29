import CriticalFK.P2083Class
import CriticalFK.P1915Colour

/-! P2083, part 6: **`P1990.Gap2`**. The class `Q0` is kept by similarities. J and J' are pulled back; the new number is the least number of a wall of the moved J' with the moved loop. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2083
open S10 I01 P705 P1622 K13 P1018 P1990
open ST2 (Sphere)
open ST3 (LoopCollection Loop Occurrence occurrenceLoop)

/-- The least number with a property (0 if there is none) is measurable. -/
theorem least_measurable {X : Type} [MeasurableSpace X] {P : X → ℕ → Prop} (h : ∀ n, MeasurableSet {x | P x n}) : Measurable fun x => sInf {n | P x n} := by
  refine measurable_to_countable' fun k => ?_
  have e : (fun x => sInf {n | P x n}) ⁻¹' {k} = ({x | P x k} ∩ ⋂ j ∈ Iio k, {x | P x j}ᶜ) ∪ ({x | k = 0} ∩ ⋂ j, {x | P x j}ᶜ) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_compl_iff, mem_Iio]
    constructor
    · intro he
      by_cases hn : ({n | P x n} : Set ℕ).Nonempty
      · left; subst he; exact ⟨Nat.sInf_mem hn,fun j hj => Nat.notMem_of_lt_sInf hj⟩
      · right
        rw [not_nonempty_iff_eq_empty] at hn
        rw [hn, Nat.sInf_empty] at he
        exact ⟨he.symm,fun j hj => by have : j ∈ ({n | P x n} : Set ℕ) := hj; rw [hn] at this; exact this⟩
    · rintro (⟨a,b⟩ | ⟨rfl,b⟩)
      · exact le_antisymm (Nat.sInf_le a) (not_lt.1 fun hl => b _ hl (Nat.sInf_mem ⟨k,a⟩))
      · rw [show ({n | P x n} : Set ℕ) = ∅ from eq_empty_iff_forall_notMem.2 b, Nat.sInf_empty]
  rw [e]
  exact ((h k).inter (MeasurableSet.biInter (to_countable _) fun j _ => (h j).compl)).union ((MeasurableSet.const _).inter (MeasurableSet.iInter fun j => (h j).compl))

theorem loopMap_measurable (f : ST1.Sphere ≃ₜ ST1.Sphere) : Measurable fun L : Loop => L.map f := P170.measurable_loop_map f

/-- The map w ↦ a⁻¹ (w - z). -/
def back (z a : ℂ) (ha : a ≠ 0) : ST1.Sphere ≃ₜ ST1.Sphere := (P1917.aff z a ha).symm

theorem back_pole (z : ℂ) {a : ℂ} (ha : a ≠ 0) : back z a ha pole = pole := (Homeomorph.symm_apply_eq _).2 (P1917.aff_infty z ha).symm

/-- Wall n' of the moved field is the moved wall n. -/
def Match (z a : ℂ) (ha : a ≠ 0) (J' : AuxiliaryField) (n n' : ℕ) : Prop :=
  IsFirst (zoomSign z a J') n' ∧ (wallAt (zoomSign z a J') n').loop = (wallAt J' n).loop.map (back z a ha)

theorem match_measurable (h6 : S10.P6_1) (z : ℂ) {a : ℂ} (ha : a ≠ 0) (n' : ℕ) : MeasurableSet {m : P1990.Marks | Match z a ha m.2.1 m.2.2 n'} := by
  have mz := zoomSign_measurable h6 z ha
  have m1 : Measurable fun m : P1990.Marks => zoomSign z a m.2.1 := mz.comp measurable_snd.fst
  refine ((isFirst_measurable h6 n').preimage m1).inter (measurableSet_eq_fun (P209.measurable_loop.comp ((wallAt_measurable h6 n').comp m1)) ?_)
  have m2 : Measurable fun p : AuxiliaryField × ℕ => wallAt p.1 p.2 := measurable_from_prod_countable_left fun n => wallAt_measurable h6 n
  exact (loopMap_measurable _).comp (P209.measurable_loop.comp (m2.comp measurable_snd))

/-- **The move of the marks.** -/
def zeta (z a : ℂ) (ha : a ≠ 0) (m : P1990.Marks) : P1990.Marks :=
  (zoomSign z a m.1,(zoomSign z a m.2.1,if z = 0 ∧ a = 1 then m.2.2 else sInf {n' | Match z a ha m.2.1 m.2.2 n'}))

theorem zeta_measurable (h6 : S10.P6_1) (z : ℂ) {a : ℂ} (ha : a ≠ 0) : Measurable (zeta z a ha) := by
  have mz := zoomSign_measurable h6 z ha
  refine (mz.comp measurable_fst).prodMk ((mz.comp measurable_snd.fst).prodMk ?_)
  by_cases h : z = 0 ∧ a = 1
  · simp only [h]; exact measurable_snd.snd
  · simp only [h, ite_false]; exact least_measurable (match_measurable h6 z ha)

theorem zoom_one (J : AuxiliaryField) : zoomSign 0 1 J = J := by
  have h1 := zoomSign_back (z := 0) (a := 1) one_ne_zero J
  rw [neg_zero, zero_div, inv_one] at h1
  have hc : MoT.Conf (fun w : ℂ => 0 + 1 * w) ⊤ ⊤ := P1917.conf_affine 0 one_ne_zero
  have h2 : zoomSign 0 1 (zoomSign 0 1 J) = zoomSign 0 1 J := by
    unfold zoomSign
    rw [P1602.local_top (scalarPullback ⊤ ⊤ (fun w : ℂ => 0 + 1 * w) (localField ⊤ J)), P1602.pull_comp (V := ⊤) (W := ⊤) ⟨(0:ℂ),trivial⟩ ⟨(0:ℂ),trivial⟩ hc hc]
    congr 1
    funext w; simp
  exact h2.symm.trans h1

theorem match_one {J' : AuxiliaryField} {n : ℕ} (h : IsFirst J' n) : Match 0 1 one_ne_zero J' n n := by
  have e : back 0 1 one_ne_zero = Homeomorph.refl _ := by
    refine Homeomorph.ext fun w => (Homeomorph.symm_apply_eq _).2 ?_
    cases w with
    | none => exact (P1917.aff_infty 0 one_ne_zero).symm
    | some w => exact (by rw [zero_add, one_mul] : (pt w : ST1.Sphere) = pt (0 + 1 * w)).trans (P1917.aff_pt 0 one_ne_zero w).symm
  refine ⟨by rwa [zoom_one],?_⟩
  rw [zoom_one, e, P38.loop_map_refl]

/-- What is known of a signed field and of the moved one. -/
structure Moves (z a : ℂ) (ha : a ≠ 0) (J : AuxiliaryField) : Prop where
  nice : P209.Nice J
  nice' : P209.Nice (zoomSign z a J)
  same : SameSystem (mapSystem (back z a ha) (walls false J)) (walls false (zoomSign z a J))

variable {z a : ℂ} {ha : a ≠ 0} {J J' : AuxiliaryField}

theorem Moves.loops (h : Moves z a ha J) : loopsOf (zoomSign z a J) = ST3.mapCollection (back z a ha) (loopsOf J) :=
  (unmarked_same (P1063.mapSystem_valid _ (h.nice.valid false)) (h.nice'.valid false) h.same).symm.trans (P1063.unmarked_mapSystem _ (h.nice.valid false))

theorem Moves.blue (h : Moves z a ha J) (L : Loop) : P2083.blue (L.map (back z a ha)) pole (zoomSign z a J) ↔ P2083.blue L pole J := by
  have e1 := wallBlue_same (J := J) (K := zoomSign z a J) (P1063.mapSystem_valid (back z a ha) (h.nice.valid false)) (h.nice'.valid false) h.same (L.map (back z a ha)) pole
  refine e1.symm.trans ?_
  have e2 := P1915.blue_map (J := J) (J' := J) (back z a ha) (h.nice.valid false) (L := L) (p := pole)
  rwa [back_pole] at e2

/-- **The moved wall has a number.** -/
theorem match_exists (h : Moves z a ha J') {n : ℕ} (hn : IsFirst J' n) : ∃ n', Match z a ha J' n n' := by
  obtain ⟨o,-,-⟩ := first_occurs h.nice hn
  obtain ⟨V,hV,e⟩ := h.same.1 _ (P1064.occurs_mapSystem (f := back z a ha) o)
  obtain ⟨n',h1,h2⟩ := first_of h.nice' hV
  exact ⟨n',h1,by rw [h2]; exact e.1.symm⟩

theorem fit_match (h : Moves z a ha J) (h' : Moves z a ha J') {n n' : ℕ} (hn : Fit J J' n) (m : Match z a ha J' n n') : Fit (zoomSign z a J) (zoomSign z a J') n' :=
  ⟨m.1,by rw [m.2, h.blue, h'.blue]; exact hn.2⟩

theorem zeta_match (h' : Moves z a ha J') {n : ℕ} (hn : IsFirst J' n) : Match z a ha J' n (zeta z a ha (J,(J',n))).2.2 := by
  by_cases h : z = 0 ∧ a = 1
  · obtain ⟨rfl,rfl⟩ := h
    have : (zeta 0 1 ha (J,(J',n))).2.2 = n := ite_eq_left ⟨rfl,rfl⟩
    rw [this]; exact match_one hn
  · have : (zeta z a ha (J,(J',n))).2.2 = sInf {n' | Match z a ha J' n n'} := ite_eq_right h
    rw [this]; exact Nat.sInf_mem (match_exists h' hn)

theorem moves_ae (H : P1761.WallInputs) (M : P1758.MapInputs) (z : ℂ) {a : ℂ} (ha : a ≠ 0) : ∀ᵐ J ∂auxiliaryLaw, Moves z a ha J := by
  obtain ⟨m1,m2⟩ := P705.affine_field z ha
  have hn := ae_nice H.six
  have hn' := hn
  rw [← m2] at hn'
  filter_upwards [hn,ae_of_ae_map m1.aemeasurable hn',P1915.pull_walls H M z ha] with J h1 h2 h3 using ⟨h1,h2,h3⟩

theorem collection_measurable (f : ST1.Sphere ≃ₜ ST1.Sphere) : Measurable (ST3.mapCollection f) := (ST3.mapCollection_continuous f).measurable

/-- **The class is kept.** -/
theorem Q0_move (H : P1761.WallInputs) (M : P1758.MapInputs) (z : ℂ) {a : ℂ} (ha : a ≠ 0) : Q0.map (zeta z a ha) ≪ Q0 := by
  have hC := H.cle
  have h6 := H.six
  obtain ⟨m1,m2⟩ := P705.affine_field z ha
  have mζ := zeta_measurable h6 z ha
  have hm := moves_ae H M z ha
  refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
  rw [Measure.map_apply mζ hN, Q0_null h6 (mζ hN)]
  have h1 := (Q0_null h6 hN).1 h0
  have hl := hm.mono fun J hJ => hJ.loops
  have hb : ∀ Γ, ST3.mapCollection (P1917.aff z a ha) (ST3.mapCollection (back z a ha) Γ) = Γ := fun Γ => by
    unfold back; rw [← P38.mapCollection_trans, Homeomorph.symm_trans_self, P38.mapCollection_refl]
  have e := twins_move hC h6 m1 m1 m2 m2 (collection_measurable (back z a ha)) (collection_measurable (P1917.aff z a ha)) hb hl hl
  rw [← e] at h1
  have h2 := ae_of_ae_map ((collection_measurable (back z a ha)).prodMap (m1.prodMap m1)).aemeasurable h1
  filter_upwards [h2,twins_ae hC h6 hm] with t a1 a2 n hn hN'
  have hz := zeta_match (J := t.2.1) a2.2.1 hn.1
  exact a1 _ (fit_match a2.1.1 a2.2.1 hn hz) hN'

theorem trace_match {n n' : ℕ} (hn : IsFirst J' n) (m : Match z a ha J' n n') :
    S11.wallTrace (S11.comparisonWalls (zoomSign z a J')) n' = P701.affineSphere z a ⁻¹' S11.wallTrace (S11.comparisonWalls J') n := by
  have key : ∀ {K : AuxiliaryField} {k : ℕ}, IsFirst K k → S11.wallTrace (S11.comparisonWalls K) k = (wallAt K k).loop.trace := fun {K k} h => by
    obtain ⟨W,hW⟩ := Option.isSome_iff_exists.1 h.1
    unfold S11.wallTrace; rw [first_iff hW, hW]
  rw [key hn, key m.1, m.2, P38.loop_map_trace]
  have e : P701.affineSphere z a = P1917.aff z a ha := by
    funext w
    cases w with
    | none => exact (P1917.aff_infty z ha).symm
    | some w => exact (P1917.aff_pt z ha w).symm
  rw [e]
  exact (P1917.aff z a ha).symm.toEquiv.image_eq_preimage_symm _

/-- Almost every triple is moved well. -/
theorem moved_ae (H : P1761.WallInputs) (M : P1758.MapInputs) (z : ℂ) {a : ℂ} (ha : a ≠ 0) : ∀ᵐ m ∂Q0, MovedMarks z a m (zeta z a ha m) := by
  have h6 := H.six
  have mζ := zeta_measurable h6 z ha
  let D : Set P1990.Marks := ⋃ k, ⋃ n, {m | m.2.2 = n ∧ IsFirst m.2.1 n} ∩ ({m | Match z a ha m.2.1 m.2.2 k} ∩ {m | (zeta z a ha m).2.2 = k})
  have mD : MeasurableSet D := MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun n =>
    ((measurable_snd.snd (measurableSet_singleton n)).inter ((isFirst_measurable h6 n).preimage measurable_snd.fst)).inter ((match_measurable h6 z ha k).inter (mζ.snd.snd (measurableSet_singleton k)))
  have h1 : Q0 Dᶜ = 0 := by
    rw [Q0_null h6 mD.compl]
    filter_upwards [twins_ae H.cle h6 (moves_ae H M z ha)] with t a2 n hn h
    exact h (mem_iUnion.2 ⟨_,mem_iUnion.2 ⟨n,⟨rfl,hn.1⟩,zeta_match a2.2.1 hn.1,rfl⟩⟩)
  refine (show ∀ᵐ m ∂Q0, m ∈ D from h1).mono fun m hm => ?_
  obtain ⟨k,n,⟨rfl,h2⟩,h3,h4⟩ := by simpa only [D, mem_iUnion] using hm
  refine ⟨rfl,rfl,?_⟩
  split_ifs with h
  · exact ite_eq_left h
  · have h4' : (zeta z a ha m).2.2 = k := h4
    rw [h4']; exact trace_match h2 h3

/-- **`P1990.Gap2`.** -/
theorem move_core (H : P1761.WallInputs) (M : P1758.MapInputs) (h9 : S08.P5_9) : P1990.Gap2 := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' z a ha
  have e1 : ∀ {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (q : Kernel Input Data), ((standLaw x q).map signs).map Prod.snd = (standLaw x q).map marks := fun x q => Measure.map_map measurable_snd signs_measurable
  have c := (signs_below H h9 hx.1 hq).map measurable_snd
  have d := (signs_above H h9 hy.1 hq').map measurable_snd
  rw [e1, Measure.map_snd_prod, measure_univ, one_smul] at c d
  exact ⟨zeta z a ha,zeta_measurable H.six z ha,c.ae_le (moved_ae H M z ha),((c.map (zeta_measurable H.six z ha)).trans (Q0_move H M z ha)).trans d⟩

end CriticalFK.P2083
#print axioms CriticalFK.P2083.move_core
