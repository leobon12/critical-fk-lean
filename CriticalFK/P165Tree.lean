import CriticalFK.P165Path

/-! Measurable choices at the forks, and the finite target tree as a measurable kernel
of its start and its requests. The only input is measurability of the corner kernel. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P165
open S08 F14

/-! ### Families of measures of mass at most one -/
section Param
variable {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
  {μ : Ω → Measure E}

lemma measurable_map_param (hμ : Measurable μ) (h1 : ∀ ω, μ ω univ ≤ 1) {Ψ : Ω × E → F}
    (hΨ : Measurable Ψ) : Measurable fun ω => (μ ω).map fun e => Ψ (ω, e) := by
  let κ : Kernel Ω E := ⟨μ, hμ⟩
  have : IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, h1⟩⟩
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have he : (fun ω => (μ ω).map (fun e => Ψ (ω, e)) s) =
      fun ω => κ ω (Prod.mk ω ⁻¹' (Ψ ⁻¹' s)) :=
    funext fun ω => Measure.map_apply (hΨ.comp measurable_prodMk_left) hs
  rw [he]
  exact Kernel.measurable_kernel_prodMk_left (hΨ hs)

lemma measurable_bind_param (hμ : Measurable μ) (h1 : ∀ ω, μ ω univ ≤ 1) {κ : Ω × E → Measure F}
    (hκ : Measurable κ) : Measurable fun ω => (μ ω).bind fun e => κ (ω, e) := by
  let m : Kernel Ω E := ⟨μ, hμ⟩
  have : IsFiniteKernel m := ⟨⟨1, ENNReal.one_lt_top, h1⟩⟩
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have he : (fun ω => (μ ω).bind (fun e => κ (ω, e)) s) = fun ω => ∫⁻ e, κ (ω, e) s ∂m ω :=
    funext fun ω => Measure.bind_apply hs (hκ.comp measurable_prodMk_left).aemeasurable
  rw [he]
  exact ((Measure.measurable_coe hs).comp hκ).lintegral_kernel_prod_right'

lemma bind_mass {ν : Measure E} (h1 : ν univ ≤ 1) {κ : E → Measure F} (hκ : Measurable κ)
    (h2 : ∀ e, κ e univ ≤ 1) : ν.bind κ univ ≤ 1 := by
  rw [Measure.bind_apply .univ hκ.aemeasurable]
  calc _ ≤ ∫⁻ _, 1 ∂ν := lintegral_mono h2
    _ ≤ 1 := by simpa using h1

lemma measurable_pi_param {k : ℕ} {m : Ω → Fin k → Measure E}
    (hm : ∀ i, Measurable fun ω => m ω i) (h1 : ∀ ω i, m ω i univ ≤ 1) :
    Measurable fun ω => Measure.pi (m ω) := by
  have hf : ∀ ω i, IsFiniteMeasure (m ω i) := fun ω i => ⟨(h1 ω i).trans_lt ENNReal.one_lt_top⟩
  refine Measurable.measure_of_isPiSystem generateFrom_pi.symm isPiSystem_pi ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    simp only [Measure.pi_pi]
    exact Finset.measurable_prod _ fun i _ => (Measure.measurable_coe (hs i trivial)).comp (hm i)
  · simp only [Measure.pi_univ]
    exact Finset.measurable_prod _ fun i _ => (Measure.measurable_coe .univ).comp (hm i)

lemma pi_mass {k : ℕ} {m : Fin k → Measure E} (h1 : ∀ i, m i univ ≤ 1) :
    Measure.pi m univ ≤ 1 := by
  have hf : ∀ i, IsFiniteMeasure (m i) := fun i => ⟨(h1 i).trans_lt ENNReal.one_lt_top⟩
  rw [Measure.pi_univ]
  exact Finset.prod_le_one fun i _ => h1 i

lemma map_mass {ν : Measure E} (h1 : ν univ ≤ 1) {f : E → F} (hf : Measurable f) :
    ν.map f univ ≤ 1 := by
  rw [Measure.map_apply hf .univ]; exact h1

end Param

/-! ### Requests -/

lemma side_countable : Countable Side := by
  refine Function.Injective.countable (f := fun a : Side => decide (a = .left)) ?_
  intro a b h; cases a <;> cases b <;> simp_all

/-- Measurability in a request is checked for `none` and for each side. -/
lemma measurable_request {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (f : Ω × RealRequest → β) (h0 : Measurable fun ω => f (ω, none))
    (h1 : ∀ a, Measurable fun p : Ω × ℝ => f (p.1, some (a, p.2))) : Measurable f := by
  have := side_countable
  have hc : Measurable (fun x : RealRequest => match x with
    | none => (false, Side.left, (0 : ℝ))
    | some (a, u) => (true, a, u)) := comap_measurable _
  have hF : Measurable fun p : (Bool × Side) × (Ω × ℝ) =>
      if p.1.1 = true then f (p.2.1, some (p.1.2, p.2.2)) else f (p.2.1, none) := by
    refine measurable_from_prod_countable_right ?_
    rintro ⟨b, a⟩
    cases b
    · exact h0.comp measurable_fst
    · exact h1 a
  have he : f = (fun p : (Bool × Side) × (Ω × ℝ) =>
      if p.1.1 = true then f (p.2.1, some (p.1.2, p.2.2)) else f (p.2.1, none)) ∘
      (fun p : Ω × RealRequest => (((match p.2 with
        | none => (false, Side.left, (0 : ℝ)) | some (a, u) => (true, a, u)).1,
        (match p.2 with | none => (false, Side.left, (0 : ℝ)) | some (a, u) => (true, a, u)).2.1),
        (p.1, (match p.2 with
          | none => (false, Side.left, (0 : ℝ)) | some (a, u) => (true, a, u)).2.2))) := by
    funext ⟨ω, r⟩
    rcases r with _ | ⟨a, u⟩ <;> rfl
  rw [he]
  have hc' := hc.comp (measurable_snd : Measurable (Prod.snd : Ω × RealRequest → RealRequest))
  exact hF.comp ((hc'.fst.prodMk hc'.snd.fst).prodMk (measurable_fst.prodMk hc'.snd.snd))

lemma measurable_some (a : Side) : Measurable fun u : ℝ => (some (a, u) : RealRequest) :=
  measurable_comap_iff.2 (measurable_const.prodMk (measurable_const.prodMk measurable_id))

/-- A real code of the fork key. -/
def keyCode (p : S07.CornerPath × RealRequest) : ℝ × ℝ≥0∞ :=
  match p.2 with
  | none => (0, 0)
  | some (a, u) => if StrictSwallow p.1 (continuumSide a) u then
      (if a = .left then 1 else 2, swallowingTime p.1 (continuumSide a) u) else (0, 0)

lemma measurable_keyCode : Measurable keyCode := by
  refine measurable_request _ measurable_const fun a => ?_
  exact Measurable.ite (measurableSet_strict _)
    (measurable_const.prodMk (measurable_swallow _)) measurable_const

lemma key_eq_iff (v : S07.CornerPath) (r r' : RealRequest) :
    realForkKey v r = realForkKey v r' ↔ keyCode (v, r) = keyCode (v, r') := by
  have h12 : (1 : ℝ) ≠ 2 := by norm_num
  rcases r with _ | ⟨a, u⟩ <;> rcases r' with _ | ⟨a', u'⟩ <;> simp only [realForkKey, keyCode]
  · split_ifs <;> simp
  · split_ifs <;> simp
  · cases a <;> cases a' <;> split_ifs <;> simp_all

lemma key_isSome_iff (v : S07.CornerPath) (r : RealRequest) :
    (realForkKey v r).isSome ↔ (keyCode (v, r)).1 ≠ 0 := by
  rcases r with _ | ⟨a, u⟩ <;> simp only [realForkKey, keyCode]
  · simp
  · split_ifs <;> simp

variable {k : ℕ}

lemma measurable_req (i : Fin k) : Measurable fun p : S07.CornerPath × (Fin k → RealRequest) =>
    (p.1, p.2 i) := measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)

lemma measurableSet_key (i j : Fin k) :
    MeasurableSet {p : S07.CornerPath × (Fin k → RealRequest) |
      realForkKey p.1 (p.2 i) = realForkKey p.1 (p.2 j)} := by
  simp only [key_eq_iff]
  exact measurableSet_eq_fun (measurable_keyCode.comp (measurable_req i))
    (measurable_keyCode.comp (measurable_req j))

lemma measurable_leader (i : Fin k) :
    Measurable fun p : S07.CornerPath × (Fin k → RealRequest) => realLeader p.1 p.2 i := by
  have h : Measurable fun (p : S07.CornerPath × (Fin k → RealRequest)) (j : Fin k) =>
      decide (realForkKey p.1 (p.2 j) = realForkKey p.1 (p.2 i)) := by
    refine Measurable.of_eval fun j => measurable_to_bool ?_
    convert measurableSet_key j i using 1
    ext p; simp
  exact (measurable_of_finite fun c : Fin k → Bool =>
    ((List.finRange k).find? c).getD i).comp h

def childReq (p : RealRequest × RealRequest) : RealRequest :=
  match p.1, p.2 with
  | some (a, u), some (_, v) => if u = v then none else
      if u < v then some (a, v - u) else some (a.other, u - v)
  | _, _ => none

lemma measurable_childReq : Measurable childReq := by
  refine measurable_request _ ?_ fun a => ?_
  · have : (fun ω : RealRequest => childReq (ω, none)) = fun _ => none := by
      funext ω; rcases ω with _ | ⟨_, _⟩ <;> rfl
    rw [this]; exact measurable_const
  · have h : Measurable fun q : ℝ × RealRequest => childReq (q.2, some (a, q.1)) := by
      refine measurable_request _ measurable_const fun b => ?_
      exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_fst) measurable_const
        (Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
          ((measurable_some b).comp (measurable_fst.sub measurable_snd))
          ((measurable_some b.other).comp (measurable_snd.sub measurable_fst)))
    exact h.comp measurable_swap

lemma measurable_childRequests (l : Fin k) :
    Measurable fun p : S07.CornerPath × (Fin k → RealRequest) => childRealRequests p.1 p.2 l := by
  refine Measurable.of_eval fun i => ?_
  have h : (fun p : S07.CornerPath × (Fin k → RealRequest) => childRealRequests p.1 p.2 l i) =
      fun p => if realForkKey p.1 (p.2 i) = realForkKey p.1 (p.2 l) then
        childReq (p.2 l, p.2 i) else none := by
    funext p
    unfold childRealRequests childReq
    rfl
  rw [h]
  exact Measurable.ite (measurableSet_key i l) (measurable_childReq.comp
    (((measurable_pi_apply l).comp measurable_snd).prodMk
      ((measurable_pi_apply i).comp measurable_snd))) measurable_const

lemma measurable_childStart' :
    Measurable fun p : S07.CornerPath × RealRequest => childRealStart p.1 p.2 :=
  measurable_request _ measurable_const fun a => measurable_forkSplit a

def branchOf (p : (S07.CornerPath × S07.CornerPath) × RealRequest) : S07.CornerPath :=
  match p.2 with | none => p.1.1 | some (a, u) => redirectCorner p.1.1 p.1.2 a u

lemma measurable_branchOf : Measurable branchOf :=
  measurable_request _ measurable_fst fun a => measurable_redirectCorner a

/-- Clause 6, with the bound of the mass. -/
theorem tree_measurable (hK : Measurable S07.cornerLaw) (h1 : ∀ z, S07.cornerLaw z univ ≤ 1)
    (fuel : ℕ) : (Measurable fun x : (ℝ × ℝ) × (Fin k → RealRequest) =>
      realTargetTreeLaw fuel x.1 x.2) ∧
    ∀ z (r : Fin k → RealRequest), realTargetTreeLaw fuel z r univ ≤ 1 := by
  induction fuel with
  | zero => exact ⟨measurable_const, fun z r => by simp [realTargetTreeLaw]⟩
  | succ fuel ih =>
    let M : S07.CornerPath × (Fin k → RealRequest) → Fin k → Measure (Fin k → S07.CornerPath) :=
      fun p l => if realLeader p.1 p.2 l = l ∧ (realForkKey p.1 (p.2 l)).isSome then
        realTargetTreeLaw fuel (childRealStart p.1 (p.2 l)) (childRealRequests p.1 p.2 l)
        else Measure.dirac fun _ => emptyCorner
    have hM : ∀ l, Measurable fun p => M p l := fun l => by
      refine Measurable.ite ?_ (ih.1.comp ((measurable_childStart'.comp (measurable_req l)).prodMk
        (measurable_childRequests l))) measurable_const
      refine ((measurable_leader l) (measurableSet_singleton l)).inter ?_
      simp only [key_isSome_iff]
      exact ((measurable_keyCode.comp (measurable_req l)).fst (measurableSet_singleton 0)).compl
    have hM1 : ∀ p l, M p l univ ≤ 1 := fun p l => by
      simp only [M]
      split_ifs
      · exact ih.2 _ _
      · simp
    let Ψ : (S07.CornerPath × (Fin k → RealRequest)) × (Fin k → Fin k → S07.CornerPath) →
        Fin k → S07.CornerPath := fun q i =>
      branchOf ((q.1.1, q.2 (realLeader q.1.1 q.1.2 i) i), q.1.2 i)
    have hΨ : Measurable Ψ := by
      refine Measurable.of_eval fun i => ?_
      have h2 : Measurable fun q : Fin k × (Fin k → Fin k → S07.CornerPath) => q.2 q.1 i :=
        measurable_from_prod_countable_right fun l =>
          (measurable_pi_apply i).comp (measurable_pi_apply l)
      exact measurable_branchOf.comp ((measurable_fst.fst.prodMk (h2.comp
        (((measurable_leader i).comp measurable_fst).prodMk measurable_snd))).prodMk
          ((measurable_pi_apply i).comp measurable_fst.snd))
    let κ : S07.CornerPath × (Fin k → RealRequest) → Measure (Fin k → S07.CornerPath) :=
      fun p => (Measure.pi (M p)).map fun c => Ψ (p, c)
    have hκ : Measurable κ :=
      measurable_map_param (measurable_pi_param hM hM1) (fun p => pi_mass (hM1 p)) hΨ
    have he : ∀ z (r : Fin k → RealRequest),
        realTargetTreeLaw (fuel + 1) z r = (S07.cornerLaw z).bind fun v => κ (v, r) := by
      intro z r
      simp only [realTargetTreeLaw, κ, M]
      congr 1
    constructor
    · simp only [he]
      exact measurable_bind_param (μ := fun x : (ℝ × ℝ) × (Fin k → RealRequest) => S07.cornerLaw x.1)
        (hK.comp measurable_fst) (fun x => h1 x.1)
        (κ := fun q : ((ℝ × ℝ) × (Fin k → RealRequest)) × S07.CornerPath => κ (q.2, q.1.2))
        (hκ.comp (measurable_snd.prodMk measurable_fst.snd))
    · intro z r
      rw [he]
      exact bind_mass (h1 z) (hκ.comp (measurable_id.prodMk measurable_const))
        fun v => map_mass (pi_mass (hM1 _)) (hΨ.comp (measurable_const.prodMk measurable_id))

/-- The set of valid data. -/
theorem measurableSet_valid (k : ℕ) : MeasurableSet {x : (ℝ × ℝ) × (Fin k → RealRequest) |
    x.1 ∈ F04.positiveQuadrant ∧ ValidRequests x.1 x.2} := by
  have h : Measurable fun p : (ℝ × ℝ) × RealRequest =>
      (∀ a u, p.2 = some (a, u) → 0 < u ∧ u < S07.coordinate (continuumSide a) p.1) := by
    refine measurable_request _ ?_ fun a => ?_
    · simp only [reduceCtorEq, false_implies, implies_true]; exact measurable_const
    · have : (fun p : (ℝ × ℝ) × ℝ => (∀ (b : Side) (u : ℝ), (some (a, p.2) : RealRequest) = some (b, u) →
          0 < u ∧ u < S07.coordinate (continuumSide b) p.1)) =
          fun p => (0 < p.2 ∧ p.2 < S07.coordinate (continuumSide a) p.1) := by
        funext p
        refine propext ⟨fun H => H a p.2 rfl, fun H b u e => ?_⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
        exact H
      rw [this]
      exact measurableSet_setOfPred.1 ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd ((measurable_coord _).comp measurable_fst)))
  have : {x : (ℝ × ℝ) × (Fin k → RealRequest) | ValidRequests x.1 x.2} = ⋂ i, {x | ∀ a u,
      x.2 i = some (a, u) → 0 < u ∧ u < S07.coordinate (continuumSide a) x.1} := by
    ext x; simp [ValidRequests]
  have h2 : MeasurableSet {x : (ℝ × ℝ) × (Fin k → RealRequest) | ValidRequests x.1 x.2} := by
    rw [this]
    exact .iInter fun i => measurableSet_setOfPred.2
      (h.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
  exact (F04.measurableSet_positiveQuadrant.preimage measurable_fst).inter h2

end CriticalFK.P165
