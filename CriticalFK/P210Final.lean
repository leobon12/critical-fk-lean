import CriticalFK.P210Real
import CriticalFK.P210Flank
import CriticalFK.P210Fin
import CriticalFK.P210Fill
import CriticalFK.P210Clauses
import CriticalFK.S10StatementsFans

/-! P210: **Lemma 6.5** (pp. 92-94), the three clauses, from the uniqueness of two-valued sets (`U6_1a`, second clause). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib CriticalFK.S10

theorem pt_inj : Function.Injective pt := OnePoint.coe_injective

theorem cl_sph {C : Set ℂ} (hC : Bornology.IsBounded C) : closure (pt '' C) = pt '' closure C :=
  Subset.antisymm (closure_minimal (image_mono subset_closure) (hC.isCompact_closure.image OnePoint.continuous_coe).isClosed)
    (OnePoint.continuous_coe.continuousOn.image_closure)

theorem fr_sph {W : Window} (hW : Bornology.IsBounded (points W)) : frontier (onSphere W) = pt '' frontier (points W) := by
  have h1 : frontier (onSphere W) = closure (onSphere W) \ onSphere W := (OnePoint.isOpenMap_coe _ W.isOpen).frontier_eq
  have h2 : frontier (points W) = closure (points W) \ points W := W.isOpen.frontier_eq
  rw [h1, h2, image_sdiff pt_inj]
  show closure (pt '' points W) \ _ = _
  rw [cl_sph hW]; rfl

variable {U : Window} (hU : IsJordanWindow U) (c : ℝ)
include hU

omit hU in
theorem pole_off_U : pole ∉ onSphere U := by rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty z e

theorem cell_bdd (A : Layer) (n : ℕ) : Bornology.IsBounded (points (cell U A n)) := hU.2.subset (P202.cell_le' U A n)

theorem Rl.trace_eq {e : Ends U} {h : Fld U} {z : Cvs} (r : Rl c e h z) :
    closure (onSphere U) \ pt '' (P201.off U (halfLayer U c h) : Set ℂ) = pt '' (halfLayer U c h).trace := by
  have h1 := lay_trace hU c e r.gd.sa
  have h2 := lay_off hU c e r.gd.sa
  have h3 : (P201.off U (halfLayer U c h) : Set ℂ) = wn e z := by
    rw [← h2]; show points U \ _ = points U \ _; rw [r.same.1]
  rw [← r.same.1, h1, h3, image_sdiff pt_inj]
  show closure (pt '' points U) \ _ = _
  rw [cl_sph hU.2]

/-- The facts about a cell. -/
theorem Rl.cell_ok {e : Ends U} {h : Fld U} {z : Cvs} (r : Rl c e h z) {n : ℕ} (hn : CellIndex U (halfLayer U c h) n) :
    IsJordanWindow (cell U (halfLayer U c h) n) ∧ (closure (points (cell U (halfLayer U c h) n)) ∩ frontier (points U)).Nonempty ∧
      e.1.1 ∉ pt '' closure (points (cell U (halfLayer U c h) n)) := by
  have hr := r.rt hU c
  have h1 := comp_eq rfl hn
  have he : pt (rationalPoint n) ∈ pt '' (P201.off U (halfLayer U c h) : Set ℂ) := mem_image_of_mem _ hn.1
  have h2 := hr.cell_facts (fe_strip hU e) pole_off_U he
  have h3 := hr.cell_x he
  rw [← h1] at h2 h3
  have hb := cell_bdd hU (halfLayer U c h) n
  refine ⟨⟨h2.1, hb⟩, ?_, ?_⟩
  · obtain ⟨v, hv1, hv2⟩ := h2.2
    rw [show closure (onSphere (cell U (halfLayer U c h) n)) = pt '' closure (points (cell U (halfLayer U c h) n)) from cl_sph hb] at hv1
    rw [fr_sph hU.2] at hv2
    obtain ⟨a, ha, rfl⟩ := hv1
    obtain ⟨b, hb, e1⟩ := hv2
    exact ⟨a, ha, OnePoint.coe_injective e1 ▸ hb⟩
  · rw [← cl_sph hb]; exact h3

/-- A family of trees for one field. -/
structure Fam {U : Window} (c : ℝ) (h : Fld U) (x : Sph) (y : ℕ → Sph) : Prop where
  ord : OrdinaryTargets U x y
  tree : ∀ i, ∃ z, Bar z ∧ Good (rtc z) ∧ branch U c x (y i) h = (rtc z).map (chordChart U x (y i)) ∧ StripChart (chordChart U x (y i)) (onSphere U) x (y i) ∧
    Rt (onSphere U) (pt '' (P201.off U (halfLayer U c h) : Set ℂ)) (fun q => layerMean U (halfLayer U c h) (value q) - c * heightGap)
      (pos U x) x (y i) z (chordChart U x (y i))

variable {c} {h : Fld U} {x x' : Sph} {y y' : ℕ → Sph}

omit hU in
theorem Fam.brs (F : Fam c h x y) (i : ℕ) : Br (onSphere U) (pt '' (P201.off U (halfLayer U c h) : Set ℂ))
    (fun q => layerMean U (halfLayer U c h) (value q) - c * heightGap) (pos U x) x (y i) (fan U c x y h i).run := by
  obtain ⟨z, -, -, e, -, r⟩ := F.tree i
  show Br _ _ _ _ _ _ (branch U c x (y i) h).run
  rw [e]; exact r.br

omit hU in
theorem Fam.dens (F : Fam c h x y) : Dens (pos U x) y := by
  obtain ⟨z, -, -, -, -, r⟩ := F.tree 0
  exact r.dens F.ord.2.2.2 fun i => (F.ord.2.2.1 i).2

omit hU in
/-- The crosscut clause. -/
theorem Fam.cross (F : Fam c h x y) : FanCrosscuts U (fan U c x y h) ∧
    (∀ i j, MeetsOnlyOnCommonPrefix (branch U c x (y i) h) (branch U c x (y j) h)) ∧
    (∀ i j, i ≠ j → TargetSeparation U (branch U c x (y i) h) (branch U c x (y j) h)) ∧
    (∀ i, FlankMonotone (branch U c x (y i) h) (chordChart U x (y i))) ∧ DenseBoundaryCrosscuts U (fan U c x y h) := by
  choose z hb hg e hs r using F.tree
  have h1 := fan_sep (p := fan U c x y h) F.ord r e
  refine ⟨fan_fin (r 0) (hb 0) F.brs F.dens, h1.1, h1.2, fun i => ?_, fan_dense F.ord r e⟩
  rw [e i]
  exact flank (hs i).1.1.2 (hs i).2 (hg i)

omit hU in
theorem Fam.same_exc (F : Fam c h x y) (F' : Fam c h x' y') :
    Curve.trace '' fanExcursions U (fan U c x y h) = Curve.trace '' fanExcursions U (fan U c x' y' h) :=
  (fan_sub F.brs F'.brs F'.dens).antisymm (fan_sub F'.brs F.brs F.dens)

theorem Fam.signs (F : Fam c h x y) {b : Curve} (hb : b ∈ fanExcursions U (fan U c x y h)) {t : ℝ} (ht : t = -1 ∨ t = 1) :
    ∃ n, CellIndex U (halfLayer U c h) n ∧ (halfLayer U c h).label n = (c + t) * heightGap ∧
      b.trace ⊆ pt '' frontier (points (cell U (halfLayer U c h) n)) := by
  obtain ⟨s, hs⟩ : ∃ s : Side, s.sign = t := by
    rcases ht with rfl | rfl
    · exact ⟨.left, rfl⟩
    · exact ⟨.right, rfl⟩
  obtain ⟨E, hEK, ⟨e0, he0⟩, hEp, -, hEV, hbE, hbK⟩ := fan_faces F.brs hb s
  obtain ⟨n, hn, h1, -, h2⟩ := exists_name rfl (hEK he0)
  refine ⟨n, hn, ?_, fun v hv => ?_⟩
  · have h3 : layerMean U (halfLayer U c h) (value e0) - c * heightGap = s.sign * lam 4 := hEV e0 he0
    rw [h2, P207.lambda_four_eq_heightGap, hs] at h3
    linear_combination h3
  · rw [← fr_sph (cell_bdd hU _ n), show frontier (onSphere (cell U (halfLayer U c h) n)) = closure (onSphere (cell U (halfLayer U c h) n)) \ onSphere (cell U (halfLayer U c h) n)
      from (OnePoint.isOpenMap_coe _ (cell U (halfLayer U c h) n).isOpen).frontier_eq, h1]
    exact ⟨closure_mono (hEp.subset_connectedComponentIn he0 hEK) (hbE hv), fun h3 => hbK v hv (connectedComponentIn_subset _ _ h3)⟩

theorem Rl.pack {c : ℝ} {x y : Sph} {h : Fld U} {z : Cvs} (hh : x ∈ frontier (onSphere U) ∧ y ∈ frontier (onSphere U) ∧ x ≠ y)
    (r : Rl (U := U) c (⟨(x, y), hh⟩ : Ends U) h z) :
    Bar z ∧ Good (rtc z) ∧ branch U c x y h = (rtc z).map (chordChart U x y) ∧ StripChart (chordChart U x y) (onSphere U) x y ∧
    Rt (onSphere U) (pt '' (P201.off U (halfLayer U c h) : Set ℂ)) (fun q => layerMean U (halfLayer U c h) (value q) - c * heightGap)
      (pos U x) x y z (chordChart U x y) := by
  have h1 := r.gd.nice.rfit
  have h2 := r.root
  have h3 := fe_strip hU ⟨(x, y), hh⟩
  have h4 := r.rt hU c
  exact ⟨r.gd.bar, h1.1, h2, h3, h4⟩

theorem fam_of {c : ℝ} {w : (ℕ → Sph × (ℕ → Sph)) × Fld U} (b : ∀ k, OrdinaryTargets U (w.1 k).1 (w.1 k).2)
    (a : ∀ k i (hh : (w.1 k).1 ∈ frontier (onSphere U) ∧ (w.1 k).2 i ∈ frontier (onSphere U) ∧ (w.1 k).1 ≠ (w.1 k).2 i),
      ∃ z, Rl (U := U) c (⟨((w.1 k).1, (w.1 k).2 i), hh⟩ : Ends U) w.2 z) :
    (∀ k, Fam c w.2 (w.1 k).1 (w.1 k).2) ∧ ∃ (e : Ends U) (z : Cvs), Rl c e w.2 z := by
  have hh : ∀ k i, (w.1 k).1 ∈ frontier (onSphere U) ∧ (w.1 k).2 i ∈ frontier (onSphere U) ∧ (w.1 k).1 ≠ (w.1 k).2 i := fun k i =>
    ⟨(b k).1, ((b k).2.2.1 i).1, ((b k).2.2.1 i).2.symm⟩
  refine ⟨fun k => ⟨b k, fun i => ?_⟩, _, a 0 0 (hh 0 0)⟩
  obtain ⟨z, r⟩ := a k i (hh k i)
  exact ⟨z, r.pack hU (hh k i)⟩

/-- All lists together. -/
theorem fam_ae (h1 : U6_1a) (c : ℝ) (μ : Measure (ℕ → Sph × (ℕ → Sph))) [IsProbabilityMeasure μ] (hμ : ∀ᵐ w ∂μ, ∀ k, OrdinaryTargets U (w k).1 (w k).2) :
    ∀ᵐ w ∂μ.prod (gffLaw U fun _ => c * heightGap), (∀ k, Fam c w.2 (w.1 k).1 (w.1 k).2) ∧ ∃ (e : Ends U) (z : Cvs), Rl c e w.2 z := by
  have := prob_gff hU c
  have h2 : ∀ᵐ w ∂μ.prod (gffLaw U fun _ => c * heightGap), ∀ k, OrdinaryTargets U (w.1 k).1 (w.1 k).2 :=
    Measure.quasiMeasurePreserving_fst.ae hμ
  have h3 := list_ae h1 hU c μ hμ
  filter_upwards [h2, h3] with w a b
  exact fam_of (U := U) hU (c := c) (w := w) a b

omit hU

/-- **Lemma 6.5, crosscuts and branching.** -/
theorem L6_5_crosscuts_of (h1 : CriticalFK.S10.U6_1a) : CriticalFK.S10.L6_5_crosscuts := fun U hU c μ hp hμ => by
  filter_upwards [fam_ae hU h1 c μ hμ] with w hw k using (hw.1 k).cross

/-- **Lemma 6.5, identification.** -/
theorem L6_5_identification_of (h1 : CriticalFK.S10.U6_1a) : CriticalFK.S10.L6_5_identification := fun U hU c μ hp hμ => by
  filter_upwards [fam_ae hU h1 c μ hμ] with w hw
  obtain ⟨hF, e, z, r⟩ := hw
  refine ⟨fun k => ?_, fun k l => (hF k).same_exc (hF l), fun n hn => ?_, fun k b hb t ht => (hF k).signs hU hb ht⟩
  · obtain ⟨z', -, -, -, -, r'⟩ := (hF k).tree 0
    exact (fan_fill (hF k).brs (hF k).dens r').trans (r.trace_eq hU c)
  · have h2 := r.cell_ok hU c hn
    exact ⟨h2.1, h2.2.1⟩

/-- **Lemma 6.5, ordinary points.** -/
theorem L6_5_point_of (h1 : CriticalFK.S10.U6_1a) : CriticalFK.S10.L6_5_point := fun U hU c z hz => by
  have := prob_gff hU c
  have hx : pt z ∈ frontier (onSphere U) := by rw [fr_sph hU.2]; exact mem_image_of_mem _ hz
  obtain ⟨y, hy, hne⟩ : ∃ y ∈ frontier (points U), z ≠ y := by
    obtain ⟨f, hf⟩ := P214.exists_jordanMap hU
    have h2 : ∀ w : ℂ, ‖w‖ = 1 → f w ∈ frontier (points U) := fun w hw => by
      rw [← P214.rim_image hf]; exact mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hw)
    by_cases h3 : z = f 1
    · refine ⟨f (-1), h2 _ (by simp), fun h4 => ?_⟩
      have h5 := P214.injc hf (by simp) (by simp) (h3.symm.trans h4)
      norm_num at h5
    · exact ⟨f 1, h2 _ (by simp), h3⟩
  let e : Ends U := ⟨(pt z, pt y), hx, by rw [fr_sph hU.2]; exact mem_image_of_mem _ hy, fun h => hne (OnePoint.coe_injective h)⟩
  have h2 := real_ae h1 hU c (Measure.dirac e)
  refine (ae_of_dirac e _ h2).mono fun h hh n hn hzn => ?_
  obtain ⟨t, r⟩ := hh
  exact (r.cell_ok hU c hn).2.2 (mem_image_of_mem _ hzn)

/-- **Lemma 6.5.** -/
theorem L6_5_of (h1 : CriticalFK.S10.U6_1a) : CriticalFK.S10.L6_5 :=
  ⟨L6_5_crosscuts_of h1, L6_5_identification_of h1, L6_5_point_of h1⟩

end CriticalFK.P210
