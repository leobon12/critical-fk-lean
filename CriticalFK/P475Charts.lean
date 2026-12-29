import CriticalFK.P291Good
import CriticalFK.P88Main
import CriticalFK.P104Fine

/-! P475, part 2: **all charts at once.** If the half-plane field `k` has a critical boundary length off the mark `0` in almost every chart, then
in EVERY chart; and the lengths read in two charts agree. Mirror of `MoT.S34J1A` (two good charts give every chart) at the critical value:
the rule `P291.cg_chart` for one field and one Möbius map, and gluing over two open parts of the line. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S04 P291
open P88 (moved act autM autI okSet ofMat mob Reg)
open MoT.S03A2 (Vg)

/-- The critical length off the mark. -/
abbrev cr (k : HField) : Measure ℝ := boundaryCritical hWin {0}ᶜ k

theorem flatW {I : Set ℝ} (hI : IsOpen I) : FlatEdge hWin I := P88.half_edge_open hI
theorem open0 : IsOpen ({0}ᶜ : Set ℝ) := isOpen_compl_singleton

theorem half_cr (k : HField) : halfLength 2 k = ENNReal.ofReal (boundaryScale 2) • cr k := by
  unfold halfLength boundaryInitial; rw [ite_eq_left rfl]

/-! ## One Möbius map -/

variable {k : HField} {a b c d : ℝ}

theorem cg_mob (hdet : a * d - b * c = 1) (H : CG (U := hWin) {0}ᶜ k) :
    CG (U := hWin) (okSet a b c d) (moved 2 (ofMat hdet) k) ∧ ∀ B ⊆ okSet a b c d, MeasurableSet B →
      boundaryCritical hWin (okSet a b c d) (moved 2 (ofMat hdet) k) B = cr k ((fun x => (a * x + b) / (c * x + d)) '' B) := by
  have e : moved 2 (ofMat hdet) k = chg 2 hWin (mob a b c d) k := S03S2.chg_congr' 2 (P88.act_ofMat hdet) k
  rw [e]
  exact cg_chart (flatW open0) H (P88.mobCollar hdet P88.open_ok (fun x hx => hx.2.1) (fun x hx => hx.2.2)).edge_chart

/-- A smaller edge. -/
theorem cg_mono {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J) (h : I ⊆ J) (H : CG (U := hWin) J k) :
    CG (U := hWin) I k ∧ boundaryCritical hWin I k = (boundaryCritical hWin J k).restrict I := by
  have hc : EdgeChart (fun z : ℂ => z) hWin hWin I J (fun x => x) :=
    ⟨⟨differentiableOn_id, injOn_id _, fun _ hz => hz⟩, flatW hI, fun x hx => ⟨h hx, tendsto_id.mono_left nhdsWithin_le_nhds⟩⟩
  have e : chg 2 hWin (fun z : ℂ => z) k = k := chg_id 2 k
  obtain ⟨h1, h2⟩ := cg_chart (flatW hJ) H hc
  rw [e] at h1 h2
  refine ⟨h1, Measure.ext fun B hB => ?_⟩
  have h0 : boundaryCritical hWin I k Iᶜ = 0 := (h1.spec hI).1
  rw [Measure.restrict_apply hB, ← measure_inter_conull h0, h2 _ inter_subset_right (hB.inter hI.measurableSet), image_id']

/-! ## Two parts of the line -/

theorem good_mono {γ : ℝ} {I J : Set ℝ} (hI : IsOpen I) (hIJ : I ⊆ J) (H : Sk03.EdgeGood γ J k) :
    edgeLen γ I k = (edgeLen γ J k).restrict I := by
  have h := (S03A4.edge_restrict (W := hWin) le_rfl (flatW hI) hIJ H.lim).2
  rwa [IGBlueprint.Lib.N21_2.restrictField_self] at h

theorem good_union {γ : ℝ} {I J K : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J) (hK : IsOpen K) (hu : I ∪ J = K)
    (h1 : Sk03.EdgeGood γ I k) (h2 : Sk03.EdgeGood γ J k) : Sk03.EdgeGood γ K k := by
  have hE : S03A1B.EdgeEvent γ K k := by
    refine S03A2.edge_glue (flatW hK) (W := fun _ => hWin) (B := fun n : ℕ => if n = 0 then I else J) (fun _ => le_rfl)
      (fun n => ?_) (fun x hx => ?_) fun n => ?_
    · by_cases hn : n = 0 <;> simp only [hn, ite_true, ite_false]
      exacts [flatW hI, flatW hJ]
    · rcases (hu ▸ hx : x ∈ I ∪ J) with hx | hx
      exacts [mem_iUnion.2 ⟨0, by simpa using hx⟩, mem_iUnion.2 ⟨1, by simpa using hx⟩]
    · rw [IGBlueprint.Lib.N21_2.restrictField_self]
      by_cases hn : n = 0 <;> simp only [hn, ite_true, ite_false]
      exacts [⟨h1.lim, h1.bands⟩, ⟨h2.lim, h2.bands⟩]
  refine ⟨hE.lim, hE.bands, fun x hx => ?_⟩
  rcases (hu ▸ hx : x ∈ I ∪ J) with hx | hx
  exacts [h1.test x hx, h2.test x hx]

theorem cg_union {I J K : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J) (hK : IsOpen K) (hu : I ∪ J = K)
    (h1 : CG (U := hWin) I k) (h2 : CG (U := hWin) J k) : CG (U := hWin) K k := by
  have hG : ∀ n, Sk03.EdgeGood (sq n) K k := fun n => good_union hI hJ hK hu (h1.good n) (h2.good n)
  refine ⟨hG, S03A2.glued (fun n : ℕ => if n = 0 then I else J)
    (fun n : ℕ => if n = 0 then boundaryCritical hWin I k else boundaryCritical hWin J k), ?_⟩
  have hIK : I ⊆ K := hu ▸ subset_union_left
  have hJK : J ⊆ K := hu ▸ subset_union_right
  have part : ∀ {T : Set ℝ}, IsOpen T → T ⊆ K → CG (U := hWin) T k →
      Vg T (fun n => boundaryBelow (sq n) K k) (boundaryCritical hWin T k) := fun {T} hT hTK H => by
    refine Vg.congr (H.spec hT) fun C _ hCT => Eventually.of_forall fun n => ?_
    show (boundaryBelow (sq n) T k).restrict C = (boundaryBelow (sq n) K k).restrict C
    unfold boundaryBelow
    rw [good_mono hT hTK (hG n), Measure.restrict_smul, Measure.restrict_smul, Measure.restrict_restrict_of_subset hCT]
  exact Vg.glue (U := K) (V := fun n : ℕ => if n = 0 then I else J)
    (μ := fun n : ℕ => if n = 0 then boundaryCritical hWin I k else boundaryCritical hWin J k)
    (fun n => by by_cases hn : n = 0 <;> simp only [hn, ite_true, ite_false] <;> assumption)
    (fun n => by by_cases hn : n = 0 <;> simp only [hn, ite_true, ite_false] <;> assumption)
    (fun x hx => by
      rcases (hu ▸ hx : x ∈ I ∪ J) with hx | hx
      exacts [mem_iUnion.2 ⟨0, by simpa using hx⟩, mem_iUnion.2 ⟨1, by simpa using hx⟩])
    (fun C hC hCK => Eventually.of_forall fun n => (P62.Boundary.below_local (sq_mem n).2 K k).2 C hC hCK)
    (fun n => by
      by_cases hn : n = 0 <;> simp only [hn, ite_true, ite_false]
      exacts [part hI hIK h1, part hJ hJK h2])

/-! ## Generic automorphisms (as in P472Trans) -/

def rot (u : ℂ) (hu : ‖u‖ = 1) : DiskAut := ⟨(0, u), by simp, hu⟩

theorem rot_map (u : ℂ) (hu : ‖u‖ = 1) (z : ℂ) : autMap (rot u hu) z = u * z := by
  rw [P88.autMap_def]; simp [rot]

theorem meas_hits (a y : ℂ) : MeasurableSet {g : DiskAut | autMap g a = y} :=
  measurableSet_eq_fun (Measurable.comp (g := fun q : DiskAut × ℂ => autMap q.1 q.2) (f := fun g : DiskAut => (g, a))
    P88.measurable_autMap2 (measurable_id.prodMk measurable_const)) measurable_const

/-- Almost every automorphism does not carry one given point of the circle to another. -/
theorem generic {a y : ℂ} (ha : ‖a‖ = 1) (hy : ‖y‖ = 1) : ∀ᵐ g ∂automorphismLaw, autMap g a ≠ y := by
  have hP : IsProbabilityMeasure automorphismLaw := P88.haar_class.1
  let E : Metric.sphere (0 : ℂ) 1 → Set DiskAut := fun w => {g | autMap g a = w}
  have h1 : Set.Countable {w | 0 < automorphismLaw (E w)} :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun w => meas_hits a w) fun w w' hne => Set.disjoint_left.2 fun g g1 g2 =>
      hne (Subtype.ext ((show autMap g a = w from g1).symm.trans g2))
  have h2 : ¬ (Set.univ : Set (Metric.sphere (0 : ℂ) 1)).Countable := fun h => by
    have h3 : (Metric.sphere (0 : ℂ) 1).Countable := Set.countable_coe_iff.1 (Set.countable_univ_iff.1 h)
    refine Cardinal.not_countable_real (Set.MapsTo.countable_of_injOn (f := fun x : ℝ => S04.cayley x)
      (t := Metric.sphere (0 : ℂ) 1) (fun x _ => ?_) (fun x _ x' _ h => P91.cayley_inj h) h3)
    exact mem_sphere_zero_iff_norm.2 (P91.cayley_mem x)
  obtain ⟨w, hw⟩ : ∃ w, automorphismLaw (E w) = 0 := by
    by_contra hne
    push Not at hne
    exact h2 (h1.mono fun w _ => pos_iff_ne_zero.2 (hne w))
  have hw1 : ‖(w : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 w.2
  have hu : ‖(w : ℂ) / y‖ = 1 := by rw [norm_div, hw1, hy, div_one]
  have hy0 : y ≠ 0 := fun h => by rw [h, norm_zero] at hy; exact zero_ne_one hy
  have h5 := (P88.null_left (rot _ hu) (E w)).2 hw
  rw [ae_iff]
  refine measure_mono_null (fun g hg => ?_) h5
  have hg : autMap g a = y := not_not.1 hg
  show autMap (autM (rot _ hu) g) a = w
  rw [P88.autM_map _ _ ha.le, rot_map, hg, div_mul_cancel₀ _ hy0]

/-! ## From almost every chart to every chart -/

/-- The part of the line which the chart `g` sees. -/
theorem seen_part (g : DiskAut) (k : HField) (H : CG (U := hWin) {0}ᶜ (moved 2 g k)) :
    ∃ I : Set ℝ, IsOpen I ∧ I ⊆ {0}ᶜ ∧ CG (U := hWin) I k ∧
      (∀ x : ℝ, x ≠ 0 → S04.cayley x ≠ autMap g 1 → S04.cayley x ≠ autMap g (-1) → x ∈ I) ∧
      ((∀ x, cr (moved 2 g k) {x} = 0) → ∀ x ∈ I, boundaryCritical hWin I k {x} = 0) := by
  obtain ⟨a, b, c, d, hdet, hg⟩ := P88.exists_mat (autI g)
  obtain ⟨h1, h2⟩ := cg_mob hdet H
  rw [← hg, P104.moved_one] at h1 h2
  refine ⟨_, P88.open_ok, fun x hx => hx.1, h1, fun x hx0 hx1 hx2 => ?_, fun h0 x hx => ?_⟩
  · have hr : Reg (ofMat hdet) x := by
      have hc : ‖S04.cayley (x : ℂ)‖ ≤ 1 := le_of_eq (P91.cayley_mem x)
      rw [← hg]
      exact ⟨fun h => hx1 (by rw [← h, P88.autMap_autI g hc]), fun h => hx2 (by rw [← h, P88.autMap_autI g hc])⟩
    exact ⟨hx0, P88.reg_den hdet hr⟩
  · rw [h2 _ (singleton_subset_iff.2 hx) (measurableSet_singleton x), image_singleton]; exact h0 _

theorem own_cg (H : ∀ᵐ g ∂automorphismLaw, CG (U := hWin) {0}ᶜ (moved 2 g k)) : CG (U := hWin) {0}ᶜ k := by
  have hP : IsProbabilityMeasure automorphismLaw := P88.haar_class.1
  have n1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have n2 : ‖(-1 : ℂ)‖ = 1 := by simp
  obtain ⟨g, hg⟩ := H.exists
  obtain ⟨h, hh, a1, a2, a3, a4⟩ := (H.and ((generic n1 (P88.autMap_circle g n1)).and ((generic n1 (P88.autMap_circle g n2)).and
    ((generic n2 (P88.autMap_circle g n1)).and (generic n2 (P88.autMap_circle g n2)))))).exists
  obtain ⟨I, i1, i2, i3, i4, -⟩ := seen_part g k hg
  obtain ⟨J, j1, j2, j3, j4, -⟩ := seen_part h k hh
  refine cg_union i1 j1 open0 (subset_antisymm (union_subset i2 j2) fun x hx => ?_) i3 j3
  by_contra hn
  simp only [mem_union, not_or] at hn
  have b1 : S04.cayley x = autMap g 1 ∨ S04.cayley x = autMap g (-1) := by
    by_contra hc; push Not at hc; exact hn.1 (i4 x hx hc.1 hc.2)
  have b2 : S04.cayley x = autMap h 1 ∨ S04.cayley x = autMap h (-1) := by
    by_contra hc; push Not at hc; exact hn.2 (j4 x hx hc.1 hc.2)
  rcases b1 with b1 | b1 <;> rcases b2 with b2 | b2
  exacts [a1 (b2.symm.trans b1), a3 (b2.symm.trans b1), a2 (b2.symm.trans b1), a4 (b2.symm.trans b1)]

theorem own_atom (H : ∀ᵐ g ∂automorphismLaw, CG (U := hWin) {0}ᶜ (moved 2 g k) ∧ ∀ x, cr (moved 2 g k) {x} = 0) (x : ℝ) :
    cr k {x} = 0 := by
  have hP : IsProbabilityMeasure automorphismLaw := P88.haar_class.1
  have hc := own_cg (H.mono fun _ h => h.1)
  by_cases hx : x = 0
  · refine measure_mono_null ?_ (hc.spec open0).1
    rw [hx]; simp
  have n : ‖S04.cayley (x : ℂ)‖ = 1 := P91.cayley_mem x
  obtain ⟨g, ⟨g1, g2⟩, a1, a2⟩ := (H.and ((generic (norm_one (α := ℂ)) n).and (generic (a := -1) (by simp) n))).exists
  obtain ⟨I, i1, i2, -, i4, i5⟩ := seen_part g k g1
  have hxI := i4 x hx a1.symm a2.symm
  have h3 := i5 g2 x hxI
  rwa [(cg_mono i1 open0 i2 hc).2, Measure.restrict_apply (measurableSet_singleton x),
    inter_eq_left.2 (singleton_subset_iff.2 hxI)] at h3

/-- **A critical surface which can be read in almost every chart.** -/
def Surf (k : HField) : Prop := ∀ᵐ g ∂automorphismLaw, CG (U := hWin) {0}ᶜ (moved 2 g k) ∧ ∀ x, cr (moved 2 g k) {x} = 0

theorem Surf.moved (H : Surf k) (θ : DiskAut) : Surf (moved 2 θ k) := by
  unfold Surf at H ⊢
  filter_upwards [(P88.qmp_left θ).ae H] with g hg
  rw [P88.moved_moved]; exact hg

/-- **It can be read in every chart.** -/
theorem Surf.every (H : Surf k) (θ : DiskAut) : CG (U := hWin) {0}ᶜ (P88.moved 2 θ k) ∧ ∀ x, cr (P88.moved 2 θ k) {x} = 0 :=
  ⟨own_cg ((H.moved θ).mono fun _ h => h.1), own_atom (H.moved θ)⟩

theorem moved_unit (k : HField) : P88.moved 2 (autM (autI autIdentity) autIdentity) k = k := by
  rw [← P88.moved_moved]
  have := P104.moved_one (γ := 2) k (autI autIdentity)
  rwa [P88.autI_autI] at this

theorem Surf.own (H : Surf k) : CG (U := hWin) {0}ᶜ k ∧ ∀ x, cr k {x} = 0 := by
  have := H.every (autM (autI autIdentity) autIdentity)
  rwa [moved_unit] at this

theorem half_atom (h : ∀ x, cr k {x} = 0) (x : ℝ) : halfLength 2 k {x} = 0 := by
  rw [half_cr, Measure.smul_apply, h x, smul_zero]

/-- The length on the circle. -/
def Bd (k : HField) : Measure ℂ := (halfLength 2 k).map fun x : ℝ => S04.cayley x

/-- **All charts give the same length.** -/
theorem Surf.read (H : Surf k) (θ : DiskAut) :
    (halfLength 2 (P88.moved 2 θ k)).map (fun x : ℝ => autMap θ (S04.cayley x)) = Bd k := by
  obtain ⟨a, b, c, d, hdet, rfl⟩ := P88.exists_mat θ
  obtain ⟨h1, h2⟩ := H.every (ofMat hdet)
  obtain ⟨h3, h4⟩ := cg_mob hdet H.own.1
  refine P88.same_image hdet (half_atom H.own.2) (half_atom h2) fun p q hpq B hB mB => ?_
  have hB' := hB.trans hpq
  have h5 := (cg_mono (I := okSet a b c d) P88.open_ok open0 (fun x hx => hx.1) h1).2
  rw [half_cr, half_cr, Measure.smul_apply, Measure.smul_apply, ← h4 B hB' mB, h5, Measure.restrict_apply mB, inter_eq_left.2 hB']

theorem Surf.bd (H : Surf k) (θ : DiskAut) : Bd k = (Bd (P88.moved 2 θ k)).map (autMap θ) := by
  rw [← H.read θ, Bd, Measure.map_map (P88.measurable_autMap θ) P88.measurable_circleMap]; rfl

end CriticalFK.P475
