import CriticalFK.P467Nrm
import CriticalFK.P38NearIdentity
import CriticalFK.P38Dilation
import CriticalFK.P38CollectionEvents
import CriticalFK.P612Loops
import CriticalFK.S49DefsTree

/-! P609: a reader of loops from ψ alone becomes an exactly covariant reader of the pair: ψ is read in the canonical chart of the field `h`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P609
open ST3 (LoopCollection Loop Occurrence occurrenceLoop mapCollection mapCollection_spec)
open P467 (dl dp dd md G0 md_pos md_dl dl_G0 dd_comp dp_one meas_G0 measurable_md measurable_dp measurable_dl)
open S49 P38

/-- The dilation of the sphere by `a` (`1` for junk values of `a`). -/
def ds (a : ℝ) : Sph ≃ₜ Sph := if h : 0 < a then dilationSphere a h else Homeomorph.refl _

theorem ds_pos {a : ℝ} (h : 0 < a) : ds a = dilationSphere a h := dite_eq_left h

theorem ds_eq {a : ℝ} (h : 0 < a) : (ds a : Sph → Sph) = dilation a := by
  rw [ds_pos h]
  funext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => exact dilationSphere_some a h z

theorem ds_one : ds 1 = Homeomorph.refl _ := by
  refine Homeomorph.ext fun x => ?_
  rw [ds_eq one_pos]
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => show pt (((1 : ℝ) : ℂ) * z) = pt z; simp

theorem ds_trans {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : (ds a).trans (ds b) = ds (b * a) := by
  refine Homeomorph.ext fun x => ?_
  show ds b (ds a x) = _
  rw [ds_eq ha, ds_eq hb, ds_eq (mul_pos hb ha)]
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt ((b : ℂ) * ((a : ℂ) * z)) = pt (((b * a : ℝ) : ℂ) * z)
    push_cast; rw [mul_assoc]

/-- The loops `Γ` enlarged by `a`. -/
def big (a : ℝ) (Γ : LoopCollection) : LoopCollection := mapCollection (ds a) Γ

theorem big_one (Γ : LoopCollection) : big 1 Γ = Γ := by unfold big; rw [ds_one]; exact mapCollection_refl Γ

theorem big_big {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (Γ : LoopCollection) : big b (big a Γ) = big (b * a) Γ := by
  unfold big; rw [← mapCollection_trans, ds_trans ha hb]

theorem big_dist {a : ℝ} (ha : 0 < a) (Γ : LoopCollection) : dist Γ (big a Γ) ≤ 2 * Real.arcsin |1 - a| := by
  unfold big; rw [ds_pos ha]
  exact mapCollection_dist_le _ (dilation_error_nonneg a) (dilationSphere_dist_le a ha) Γ

theorem big_cont (Γ : LoopCollection) : Continuous fun t : ℝ => big (Real.exp t) Γ := by
  refine continuous_iff_continuousAt.2 fun t => tendsto_iff_dist_tendsto_zero.2 ?_
  have h1 : Tendsto (fun u : ℝ => 2 * Real.arcsin |1 - Real.exp (u - t)|) (𝓝 t) (𝓝 0) := by
    have hc : Continuous fun u : ℝ => 2 * Real.arcsin |1 - Real.exp (u - t)| := by fun_prop
    simpa using hc.tendsto t
  refine squeeze_zero (fun _ => dist_nonneg) (fun u => ?_) h1
  have e : big (Real.exp u) Γ = big (Real.exp (u - t)) (big (Real.exp t) Γ) := by
    rw [big_big (Real.exp_pos _) (Real.exp_pos _), ← Real.exp_add, sub_add_cancel]
  rw [e, dist_comm]
  exact big_dist (Real.exp_pos _) _

theorem big_meas : Measurable fun q : ℝ × LoopCollection => big (Real.exp q.1) q.2 :=
  haveI := ST3.collection_secondCountable
  measurable_uncurry_of_continuous_of_measurable (u := fun t Γ => big (Real.exp t) Γ) big_cont
    fun t => (ST3.mapCollection_continuous (ds (Real.exp t))).measurable

/-- All loops are simple. -/
def Sm (Γ : LoopCollection) : Prop := ∀ i : Occurrence Γ, (occurrenceLoop i).IsSimple

theorem big_loops {a : ℝ} (ha : 0 < a) {Γ : LoopCollection} (h : Sm Γ) : LoopsBy (dilation a) univ univ (big a Γ) Γ := by
  obtain ⟨e, he⟩ := mapCollection_spec (ds a) Γ
  refine ⟨e.trans ⟨fun i => ⟨i, subset_univ _⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩, fun i => ⟨h i, subset_univ _, ?_⟩⟩
  show (occurrenceLoop (e i)).trace = _
  rw [he, loop_map_trace, ds_eq ha]

theorem big_sm {a : ℝ} {Γ : LoopCollection} (h : Sm Γ) : Sm (big a Γ) := by
  obtain ⟨e, he⟩ := mapCollection_spec (ds a) Γ
  intro i
  obtain ⟨j, rfl⟩ := e.surjective i
  show (occurrenceLoop (Γ := mapCollection (ds a) Γ) (e j)).IsSimple
  rw [he]
  exact loop_map_simple _ (h _)

theorem sm_empty : Sm ST3.emptyCollection := fun i => absurd i.2 (Nat.not_lt_zero _)

/-- **The covariant reader** of a function `f` of the pair: `f` is read in the canonical chart. -/
def rd (f : S44.Duo → LoopCollection) (x : S44.Duo) : LoopCollection :=
  if x.1 ∈ G0 then big (md x.1) (f (dd (md x.1) x)) else ST3.emptyCollection

theorem meas_if {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {S : Set X} (hS : MeasurableSet S) {g r : X → Y}
    (hg : Measurable g) (c : Y) (h1 : ∀ x ∈ S, r x = g x) (h2 : ∀ x ∉ S, r x = c) : Measurable r := by
  have h : r = fun x => if x ∈ S then g x else c := funext fun x => by
    by_cases h : x ∈ S
    · rw [ite_eq_left h, h1 x h]
    · rw [ite_eq_right h, h2 x h]
  rw [h]
  exact Measurable.ite hS hg measurable_const

attribute [local irreducible] dl dp md G0 in
theorem log_meas : Measurable fun x : HField × HField => Real.log (md x.1) :=
  Real.measurable_log.comp (measurable_md.comp measurable_fst)

attribute [local irreducible] dl dp md G0 in
theorem dd_meas : Measurable fun x : HField × HField => dd (Real.exp (Real.log (md x.1))) x := by
  have h2 : Measurable fun x : HField × HField => (x.1, Real.log (md x.1)) := measurable_fst.prodMk log_meas
  have h3 : Measurable fun x : HField × HField => (x.2, Real.log (md x.1)) := measurable_snd.prodMk log_meas
  have h4 : Measurable fun x : HField × HField => dl (Real.exp (Real.log (md x.1))) x.1 := measurable_dl.comp h2
  have h5 : Measurable fun x : HField × HField => dp (Real.exp (Real.log (md x.1))) x.2 := measurable_dp.comp h3
  exact h4.prodMk h5

attribute [local irreducible] dl dp md G0 dd big in
theorem big_dd {f : S44.Duo → LoopCollection} (hf : Measurable f) :
    Measurable fun x : S44.Duo => big (Real.exp (Real.log (md x.1))) (f (dd (Real.exp (Real.log (md x.1))) x)) := by
  have h := hf.comp dd_meas
  have h' := Measurable.prodMk log_meas h
  exact Measurable.comp (g := fun q : ℝ × LoopCollection => big (Real.exp q.1) q.2) big_meas h'

attribute [local irreducible] dl dp md G0 dd big in
theorem rd_meas {f : S44.Duo → LoopCollection} (hf : Measurable f) : Measurable (rd f) := by
  have hS : MeasurableSet {x : S44.Duo | x.1 ∈ G0} := measurable_fst meas_G0
  refine meas_if hS (big_dd hf) ST3.emptyCollection (fun x h => ?_) fun x h => ?_
  · have h' : x.1 ∈ G0 := h
    unfold rd
    rw [Real.exp_log (md_pos h'), ite_eq_left h']
  · have h' : x.1 ∉ G0 := h
    unfold rd
    rw [ite_eq_right h']

/-- **Exact covariance.** -/
theorem rd_dil {f : S44.Duo → LoopCollection} (hf : ∀ y, Sm (f y)) (x : S44.Duo) {a : ℝ} (ha : 0 < a) :
    LoopsBy (dilation a) univ univ (rd f x) (rd f (dilDuo a x)) := by
  by_cases h : x.1 ∈ G0
  · have h1 := md_pos h
    have h2 : (dilDuo a x).1 ∈ G0 := (dl_G0 ha).2 h
    have h3 : md (dilDuo a x).1 = a⁻¹ * md x.1 := md_dl h ha
    have h4 : 0 < a⁻¹ * md x.1 := mul_pos (inv_pos.2 ha) h1
    have e : rd f (dilDuo a x) = big (a⁻¹ * md x.1) (f (dd (md x.1) x)) := by
      unfold rd
      rw [ite_eq_left h2, h3]
      show big _ (f (dd _ (dd a x))) = _
      rw [dd_comp ha h4, mul_inv_cancel_left₀ ha.ne']
    have e' : rd f x = big a (rd f (dilDuo a x)) := by
      rw [e, big_big h4 ha, mul_inv_cancel_left₀ ha.ne']; exact ite_eq_left h
    rw [e']
    exact big_loops ha (e ▸ big_sm (hf _))
  · have h2 : (dilDuo a x).1 ∉ G0 := fun h' => h ((dl_G0 ha).1 h')
    unfold rd
    rw [ite_eq_right h, ite_eq_right h2]
    exact ⟨⟨fun i => absurd i.2 (Nat.not_lt_zero _), fun i => absurd i.1.2 (Nat.not_lt_zero _),
      fun i => absurd i.2 (Nat.not_lt_zero _), fun i => absurd i.1.2 (Nat.not_lt_zero _)⟩, fun i => absurd i.2 (Nat.not_lt_zero _)⟩

/-- In a canonical chart the reader is `f`. -/
theorem rd_one {f : S44.Duo → LoopCollection} {x : S44.Duo} (h : x.1 ∈ G0) (h1 : md x.1 = 1) : rd f x = f x := by
  have e : dd 1 x = x := Prod.ext (P291.dil_one x.1) (dp_one x.2)
  unfold rd; rw [ite_eq_left h, h1, e, big_one]

end CriticalFK.P609
