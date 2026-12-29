import CriticalFK.P210Fix
import CriticalFK.P210Root

/-! P210 (Lemma 6.5): for random ends, independent of the field, the branch of the field is the root curve of a
good tree which draws exactly the half-layer of the field (uniqueness of two-valued sets, `U6_1a`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib CriticalFK.S10

/-- The same set and the same labels. -/
def Same (U : Window) (A B : Layer) : Prop := A.trace = B.trace ∧ ∀ n, CellIndex U A n → A.label n = B.label n

theorem same_meas (U : Window) : MeasurableSet {p : Layer × Layer | Same U p.1 p.2} := by
  have e : {p : Layer × Layer | Same U p.1 p.2} = (⋂ n, {p : Layer × Layer | (p.1.trace ∩ P201.bl n).Nonempty ↔ (p.2.trace ∩ P201.bl n).Nonempty}) ∩
      ⋂ n, ({p : Layer × Layer | CellIndex U p.1 n}ᶜ ∪ {p | p.1.label n = p.2.label n}) := by
    ext ⟨A, B⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff]
    refine and_congr ?_ (forall_congr' fun n => imp_iff_not_or)
    constructor
    · intro h n; rw [h]
    · have key : ∀ A B : Layer, (∀ n, (A.trace ∩ P201.bl n).Nonempty ↔ (B.trace ∩ P201.bl n).Nonempty) → A.trace ⊆ B.trace := fun A B h x hx => by
        by_contra hn
        obtain ⟨n, h1, h2⟩ := P201.exists_bl B.closed.isClosed.isOpen_compl hn
        obtain ⟨w, hw, hw2⟩ := (h n).1 ⟨x, hx, h1⟩
        exact h2 hw2 hw
      exact fun h => (key A B h).antisymm (key B A fun n => (h n).symm)
  rw [e]
  refine (MeasurableSet.iInter fun n => ?_).inter (MeasurableSet.iInter fun n => ?_)
  · have h1 : MeasurableSet {p : Layer × Layer | (p.1.trace ∩ P201.bl n).Nonempty} := measurable_fst (P201.meas_hit (P201.bl n).isOpen)
    have h2 : MeasurableSet {p : Layer × Layer | (p.2.trace ∩ P201.bl n).Nonempty} := measurable_snd (P201.meas_hit (P201.bl n).isOpen)
    exact h1.iff h2
  · refine (MeasurableSet.compl ?_).union (measurableSet_eq_fun ((P201.meas_lab n).comp measurable_fst) ((P201.meas_lab n).comp measurable_snd))
    exact ((measurable_const (a := U)).prodMk measurable_fst) (P202.measurableSet_cellIndex n)

theorem gap_pos : 0 < heightGap := P207.lambda_four_eq_heightGap ▸ Ty.lam_pos

theorem dirichlet {U : Window} (hU : IsJordanWindow U) : IsDirichletDomain U := by
  obtain ⟨⟨f, hf, -⟩, hb⟩ := hU
  exact Or.inl ⟨⟨f, hf.1⟩, hb⟩

/-- The tree `z` belongs to the field `h` and the pair `e`. -/
structure Rl {U : Window} (c : ℝ) (e : Ends U) (h : Fld U) (z : Cvs) : Prop where
  gd : Gd z
  root : branch U c e.1.1 e.1.2 h = (z 0 ()).map (Fe e)
  same : Same U (lay c (e, z)) (halfLayer U c h)

variable {U : Window} (h1 : U6_1a) (hU : IsJordanWindow U) (c : ℝ)
include h1 hU

theorem half_meas : Measurable (halfLayer U c) := (h1.2.1 U (dirichlet hU) (c * heightGap) heightGap heightGap gap_pos gap_pos (by linarith)).1.1

/-- A fixed pair. -/
theorem fix_same (e : Ends U) : ∀ᵐ p ∂(gffLaw U fun _ => c * heightGap).prod smp, Same U (ly c ((p.1, e), p.2)) (halfLayer U c p.1) := by
  have hg := gap_pos
  have h2 := (h1.2.1 U (dirichlet hU) (c * heightGap) heightGap heightGap hg hg (by linarith)).2 _ (ly_coupling hU c e)
  have hi : Measurable fun p : Fld U × Smp => ((p.1, e), p.2) := (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  have hr : Measurable fun p : Fld U × Smp => (p.1, ly c ((p.1, e), p.2)) := measurable_fst.prodMk ((meas_ly hU c).comp hi)
  exact ae_of_ae_map hr.aemeasurable h2

/-- **Random pairs.** -/
theorem real_ae (ν : Measure (Ends U)) [IsProbabilityMeasure ν] : ∀ᵐ q ∂ν.prod (gffLaw U fun _ => c * heightGap), ∃ z, Rl c q.1 q.2 z := by
  have := prob_gff hU c
  obtain ⟨N, hN, hN1, hN2⟩ := N5_3Fin.ae_measurable_set ae_gd
  let E : Set (Ends U × (Fld U × Smp)) := {p | up c ((p.2.1, p.1), p.2.2) ∈ N ∧ Same U (ly c ((p.2.1, p.1), p.2.2)) (halfLayer U c p.2.1)}
  have hi : Measurable fun p : Ends U × (Fld U × Smp) => ((p.2.1, p.1), p.2.2) := (measurable_snd.fst.prodMk measurable_fst).prodMk measurable_snd.snd
  have hE : MeasurableSet E := (((meas_up hU c).comp hi) hN).inter
    ((((meas_ly hU c).comp hi).prodMk ((half_meas h1 hU c).comp measurable_snd.fst)) (same_meas U))
  have h2 : ∀ᵐ p ∂ν.prod ((gffLaw U fun _ => c * heightGap).prod smp), p ∈ E := by
    refine (Measure.ae_prod_iff_ae_ae hE).2 (ae_of_all _ fun e => ?_)
    have h3 : ∀ᵐ p ∂(gffLaw U fun _ => c * heightGap).prod smp, up c ((p.1, e), p.2) ∈ N :=
      ae_of_ae_map (f := fun p : Fld U × Smp => up c ((p.1, e), p.2)) ((meas_up hU c).comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aemeasurable
        (by rw [up_law hU c e]; exact hN2)
    filter_upwards [h3, fix_same h1 hU c e] with p a b using ⟨a, b⟩
  have h4 : ∀ᵐ p ∂(ν.prod (gffLaw U fun _ => c * heightGap)).prod smp, MeasurableEquiv.prodAssoc p ∈ E :=
    (measurePreserving_prodAssoc ν (gffLaw U fun _ => c * heightGap) smp).quasiMeasurePreserving.ae h2
  refine (Measure.ae_ae_of_ae_prod h4).mono fun q hq => ?_
  obtain ⟨ω, h5, h6⟩ := hq.exists
  refine ⟨cv (up c ((q.2, q.1), ω)), hN1 _ h5, ?_, h6⟩
  have h7 : cur Ty.root = graphPath 4 (Word.adjacent (-1) (-1)) := ite_eq_left trivial
  have h8 : up c ((q.2, q.1), ω) 0 = fun _ => pe c (q.2, q.1) := Function.update_self _ _ _
  show (graphPath 4 (Word.adjacent (-1) (-1)) (pe c (q.2, q.1))).map (Fe q.1) = (cur Ty.root (up c ((q.2, q.1), ω) 0 ())).map (Fe q.1)
  rw [h7, h8]

/-- **Random lists.** -/
theorem list_ae (μ : Measure (ℕ → Sph × (ℕ → Sph))) [IsProbabilityMeasure μ] (hμ : ∀ᵐ w ∂μ, ∀ k, OrdinaryTargets U (w k).1 (w k).2) :
    ∀ᵐ w ∂μ.prod (gffLaw U fun _ => c * heightGap), ∀ k i (hh : (w.1 k).1 ∈ frontier (onSphere U) ∧ (w.1 k).2 i ∈ frontier (onSphere U) ∧ (w.1 k).1 ≠ (w.1 k).2 i),
      ∃ z, Rl (U := U) c (⟨((w.1 k).1, (w.1 k).2 i), hh⟩ : Ends U) w.2 z := by
  have := prob_gff hU c
  refine ae_all_iff.2 fun k => ae_all_iff.2 fun i => ?_
  have hgood : ∀ {w : ℕ → Sph × (ℕ → Sph)}, OrdinaryTargets U (w k).1 (w k).2 →
      (w k).1 ∈ frontier (onSphere U) ∧ (w k).2 i ∈ frontier (onSphere U) ∧ (w k).1 ≠ (w k).2 i := fun h => ⟨h.1, (h.2.2.1 i).1, (h.2.2.1 i).2.symm⟩
  obtain ⟨w0, hw0⟩ := hμ.exists
  let e0 : Ends U := ⟨((w0 k).1, (w0 k).2 i), hgood (hw0 k)⟩
  let pr : (ℕ → Sph × (ℕ → Sph)) → Sph × Sph := fun w => ((w k).1, (w k).2 i)
  have hpr : Measurable pr := (measurable_pi_apply k).fst.prodMk ((measurable_pi_apply i).comp (measurable_pi_apply k).snd)
  let t : (ℕ → Sph × (ℕ → Sph)) → Ends U := fun w => if h : pr w ∈ {e : Sph × Sph | e.1 ∈ frontier (onSphere U) ∧ e.2 ∈ frontier (onSphere U) ∧ e.1 ≠ e.2} then ⟨pr w, h⟩ else e0
  have ht : Measurable t := by
    have hS := hpr (meas_ends U)
    have hf : Measurable fun w : pr ⁻¹' {e : Sph × Sph | e.1 ∈ frontier (onSphere U) ∧ e.2 ∈ frontier (onSphere U) ∧ e.1 ≠ e.2} => (⟨pr w.1, w.2⟩ : Ends U) :=
      (hpr.comp measurable_subtype_coe).subtype_mk
    have hd := Measurable.dite hf (measurable_const (a := e0)) hS
    convert hd using 1
    funext w
    exact dite_congr rfl (fun _ => rfl) (fun _ => rfl)
  have hp : IsProbabilityMeasure (μ.map t) := (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).2 inferInstance
  have h2 := real_ae h1 hU c (μ.map t)
  have h3 : (μ.map t).prod (gffLaw U fun _ => c * heightGap) = (μ.prod (gffLaw U fun _ => c * heightGap)).map (Prod.map t id) := by
    rw [← Measure.map_prod_map _ _ ht measurable_id, Measure.map_id]
  rw [h3] at h2
  refine (ae_of_ae_map (ht.prodMap measurable_id).aemeasurable h2).mono fun w hw hh => ?_
  have e : t w.1 = ⟨((w.1 k).1, (w.1 k).2 i), hh⟩ := dite_eq_left hh
  obtain ⟨z, hz⟩ := hw
  have hz' : Rl c (t w.1) w.2 z := hz
  rw [e] at hz'
  exact ⟨z, hz'⟩

omit h1 in
/-- **The tree seen in the domain.** -/
theorem Rl.rt {e : Ends U} {h : Fld U} {z : Cvs} (r : Rl c e h z) :
    Rt (onSphere U) (pt '' (P201.off U (halfLayer U c h) : Set ℂ)) (fun q => layerMean U (halfLayer U c h) (value q) - c * heightGap)
      (pos U e.1.1) e.1.1 e.1.2 z (Fe e) := by
  have hs := fe_strip hU e
  have hz := r.gd.sa
  have ho : P201.off U (lay c (e, z)) = P201.off U (halfLayer U c h) :=
    TopologicalSpace.Opens.ext (by show points U \ _ = points U \ _; rw [r.same.1])
  have hpt : ∀ {w}, w ∈ H → pt (localCoord (Fe e) w) = Fe e (pt w) := fun {w} hw =>
    (fin_pt hU (subset_closure (hs.1.1.1.2.2.1.mapsTo (mem_image_of_mem _ hw)))).1
  refine ⟨r.gd.nice, hs.1.1.1.2.1.1, hs.1.1.2, hs.2, hs.1.1.1.2.2.1.image_eq, hs.1.2.1, hs.1.2.2, ?_, fun w hw => ?_, pos_exh hU.1 e.2.1 e.2.2.1 e.2.2.2⟩
  · rw [← ho, lay_off hU c e hz]
    unfold wn
    rw [image_image, image_image]
    exact image_congr fun w hw => (hpt (cls_sub (SA_fine hz) hw)).symm
  · have hx : localCoord (Fe e) w ∈ wn e z := mem_image_of_mem _ hw
    have h2 := lay_mean hU c e hz hx
    rw [ge_fe hU e (cls_sub (SA_fine hz) hw)] at h2
    have hx' : localCoord (Fe e) w ∈ P201.off U (lay c (e, z)) := by
      show _ ∈ (P201.off U (lay c (e, z)) : Set ℂ); rw [lay_off hU c e hz]; exact hx
    have h3 : layerMean U (lay c (e, z)) (localCoord (Fe e) w) = layerMean U (halfLayer U c h) (localCoord (Fe e) w) := by
      rw [P201.layerMean_eq, P201.layerMean_eq, ← ho, ite_eq_left hx', ite_eq_left hx']
      exact r.same.2 _ (P201.ix_spec hx').1
    show layerMean U (halfLayer U c h) (localCoord (Fe e) w) - _ = _
    rw [← h3, h2]; ring

end CriticalFK.P210
