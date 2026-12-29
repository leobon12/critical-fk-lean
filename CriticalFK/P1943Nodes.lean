import CriticalFK.P1854Plan
import CriticalFK.P1361Tight
import CriticalFK.P652Dense
import CriticalFK.P910Law

/-! P1943, last part: null sets of one sample go to all addresses of both sides. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1943
open P1854
open S44 (levelLaw)

instance germ_prob : IsProbabilityMeasure germLaw := by unfold germLaw; infer_instance
instance seed_prob : IsProbabilityMeasure P1854.seedLaw := by unfold P1854.seedLaw; infer_instance

/-- One sample is a good step. -/
def StepAE : Prop := ∀ᵐ w ∂P650.law, StepFacts w
/-- One disk with a target and a random length. -/
def RayAE : Prop := ∀ κ : Measure ℝ, IsProbabilityMeasure κ →
  ∀ᵐ x ∂P650.inpLaw.prod κ, 0 < x.2 → RayFacts x.1.1 x.1.2.2 x.1.2.1 x.2
/-- One sample with a second target. -/
def ForkAE : Prop := ∀ᵐ x ∂P650.law.prod unif, ForkFacts x.1 x.2

/-! ### Marks -/

theorem mark_ae {p : ℝ → Prop} (h : ∀ᵐ x ∂I01.seedLaw, p x) (a : List ℕ) (j : ℕ) : ∀ᵐ m ∂P660.marksLaw, p (m a j) := by
  have h1 : MeasurePreserving (fun m : P660.Marks => m a) P660.marksLaw (Measure.infinitePi fun _ : ℕ => I01.seedLaw) :=
    ⟨measurable_pi_apply a, Measure.infinitePi_map_eval _ a⟩
  have h2 : MeasurePreserving (fun v : ℕ → ℝ => v j) (Measure.infinitePi fun _ : ℕ => I01.seedLaw) I01.seedLaw :=
    ⟨measurable_pi_apply j, Measure.infinitePi_map_eval _ j⟩
  exact (h2.comp h1).quasiMeasurePreserving.ae h

theorem unit_ae : ∀ᵐ x ∂I01.seedLaw, x ∈ Ioo (0 : ℝ) 1 := by
  have h1 : ∀ᵐ t ∂I01.seedLaw, t ≠ 0 := ae_restrict_of_ae (Measure.ae_ne volume 0)
  filter_upwards [h1, ae_restrict_mem measurableSet_Ico] with t h2 h3
  exact ⟨lt_of_le_of_ne h3.1 h2.symm, h3.2⟩

theorem two_ae (a : List ℕ) {i j : ℕ} (hij : i ≠ j) : ∀ᵐ m ∂P660.marksLaw, m a i ≠ m a j := by
  have h1 : MeasurePreserving (fun m : P660.Marks => m a) P660.marksLaw (Measure.infinitePi fun _ : ℕ => I01.seedLaw) :=
    ⟨measurable_pi_apply a, Measure.infinitePi_map_eval _ a⟩
  refine h1.quasiMeasurePreserving.ae (p := fun v : ℕ → ℝ => v i ≠ v j) ?_
  have hi : iIndepFun (fun (i : ℕ) (v : ℕ → ℝ) => v i) (Measure.infinitePi fun _ : ℕ => I01.seedLaw) :=
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have h3 := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable).1 (hi.indepFun hij)
  rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval] at h3
  have h4 : ∀ᵐ x ∂I01.seedLaw.prod I01.seedLaw, x.1 ≠ x.2 := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).2 (Eventually.of_forall fun x => ?_)
    exact (ae_restrict_of_ae (Measure.ae_ne volume x)).mono fun y hy => hy.symm
  rw [← h3] at h4
  exact ae_of_ae_map ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable h4

theorem marks_ae : ∀ᵐ m ∂P660.marksLaw, (∀ a j, m a j ∈ Ioo (0 : ℝ) 1) ∧ (∀ a, Function.Injective (m a)) ∧
    ∀ a u v, 0 ≤ u → u < v → v ≤ 1 → ∃ n, m a (n + 1) ∈ Ioo u v := by
  have h1 : ∀ᵐ m ∂P660.marksLaw, ∀ a j, m a j ∈ Ioo (0 : ℝ) 1 := ae_all_iff.2 fun a => ae_all_iff.2 fun j => mark_ae unit_ae a j
  have h2 : ∀ᵐ m ∂P660.marksLaw, ∀ a i j, i ≠ j → m a i ≠ m a j :=
    ae_all_iff.2 fun a => ae_all_iff.2 fun i => ae_all_iff.2 fun j => by
      by_cases h : i = j
      · exact Eventually.of_forall fun _ k => absurd h k
      · exact (two_ae a h).mono fun _ k _ => k
  filter_upwards [h1, h2, P652.marks_dense] with m k1 k2 k3
  exact ⟨k1, fun a i j e => by_contra fun h => k2 a i j h e, k3⟩

/-! ### The law of one side -/

/-- Length, germ and tape of one side. -/
theorem side_pres {Λ : Measure Scene} (hΛ : IsScene Λ) (b : Bool) :
    MeasurePreserving (fun p : Scene × Tapes => (p.1.len,(p.1.germ b,p.2 b))) (Λ.prod tapesLaw) (S48.mixedLength.prod seedLaw) := by
  have := hΛ.prob
  have hp : IsProbabilityMeasure S48.mixedLength := P1361.mixedLength_prob
  have m1 : Measurable fun S : Scene => (S.len,fun b => (S.germ b).1) := by unfold Scene.len Scene.germ; fun_prop
  have m2 : Measurable fun S : Scene => ((S.len,(fun b => (S.germ b).1),S.side),fun b => (S.germ b).2) := by
    unfold Scene.len Scene.germ Scene.side; fun_prop
  have m3 : Measurable fun S : Scene => (S.len,(fun b => (S.germ b).1),S.side) := m2.fst
  have e1 : MeasurePreserving (fun S : Scene => ((S.len,(fun b => (S.germ b).1),S.side),fun b => (S.germ b).2)) Λ
    ((Λ.map fun S => (S.len,(fun b => (S.germ b).1),S.side)).prod (Measure.pi fun _ => levelLaw 0)) := ⟨m2,hΛ.free⟩
  have e2 : MeasurePreserving (fun x : ℝ × (Bool → S05.D) × (Bool → SideMap) => (x.1,x.2.1 b)) (Λ.map fun S => (S.len,(fun b => (S.germ b).1),S.side))
      (S48.mixedLength.prod (S05.K 2 1)) := by
    have k1 : MeasurePreserving (fun x : ℝ × (Bool → S05.D) => (x.1,x.2 b)) (S48.mixedLength.prod (Measure.pi fun _ => S05.K 2 1))
        (S48.mixedLength.prod (S05.K 2 1)) := (MeasurePreserving.id _).prod (measurePreserving_eval (fun _ : Bool => S05.K 2 1) b)
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.map_map (by fun_prop) m3, ← k1.map_eq, ← hΛ.disks, Measure.map_map k1.measurable m1]
    rfl
  have e3 := (e2.prod (measurePreserving_eval (fun _ : Bool => levelLaw 0) b)).comp e1
  have e4 := (e3.prod (measurePreserving_eval (fun _ : Bool => tapeLaw) b))
  have a1 := measurePreserving_prodAssoc S48.mixedLength (S05.K 2 1) (levelLaw 0)
  have a2 := measurePreserving_prodAssoc S48.mixedLength germLaw tapeLaw
  exact a2.comp ((a1.prod (MeasurePreserving.id tapeLaw)).comp e4)

/-- An event of the length and the reading F, which has no singular part to a product, holds almost surely. -/
theorem carry {X : Type} [MeasurableSpace X] {μ : Measure P1854.Seed} [SFinite μ] {ν : Measure X} [SFinite ν] {F : P1854.Seed → X} (hF : AEMeasurable F μ)
    (h : μ.map F ≪ ν) {m : Measure ℝ} [SFinite m] {P : ℝ → X → Prop} (hP : ∀ᵐ x ∂m.prod ν, P x.1 x.2) : ∀ᵐ x ∂m.prod μ, P x.1 (F x.2) := by
  have h1 : μ.map (hF.mk F) ≪ ν := by rwa [← Measure.map_congr hF.ae_eq_mk]
  have q : Measure.QuasiMeasurePreserving (Prod.map id (hF.mk F) : ℝ × P1854.Seed → ℝ × X) (m.prod μ) (m.prod ν) := by
    refine ⟨measurable_id.prodMap hF.measurable_mk, ?_⟩
    rw [← Measure.map_prod_map _ _ measurable_id hF.measurable_mk, Measure.map_id]
    exact Measure.AbsolutelyContinuous.rfl.prod h1
  filter_upwards [q.ae hP, Measure.quasiMeasurePreserving_snd.ae hF.ae_eq_mk] with x h2 h3
  rw [h3]; exact h2

/-! ### The events at one address -/

variable {a : List ℕ}

theorem place_aemeasurable (h : ChainAt a) (j : ℕ) : AEMeasurable (fun ζ : P1854.Seed => (gift ζ.1 ζ.2 a).place ζ.2.1 j) seedLaw := by
  have h1 : AEMeasurable (fun ζ : P1854.Seed => ((P908.toCoord (gift ζ.1 ζ.2 a).rim,ζ.2.1) : P910.State)) seedLaw :=
    (h.free.1.snd.fst.fst.fst).prodMk (measurable_snd.fst.aemeasurable)
  have m : Measurable fun s : P910.State => (s.2 s.1.1 (j+1) - s.1.2.2.2.1) * s.1.2.2.2.2 :=
    ((P910.entry_measurable (j+1)).sub measurable_fst.snd.snd.snd.fst).mul measurable_fst.snd.snd.snd.snd
  refine (m.comp_aemeasurable h1).congr (Eventually.of_forall fun ζ => ?_)
  rfl

/-- Input and length are independent. -/
theorem input_pres {m σ : Measure ℝ} [IsProbabilityMeasure m] [IsProbabilityMeasure σ] :
    MeasurePreserving (fun x : ℝ × (P650.Smp × ℝ) => (x.2.1.1,x.1 * x.2.2)) (m.prod (P650.law.prod σ))
      (P650.inpLaw.prod ((m.prod σ).map fun y => y.1 * y.2)) := by
  have h1 : MeasurePreserving (fun x : ℝ × (P650.Smp × ℝ) => (x.2.1,(x.1,x.2.2))) (m.prod (P650.law.prod σ)) (P650.law.prod (m.prod σ)) := by
    have k1 := (measurePreserving_prodAssoc m P650.law σ).symm
    have k2 := (Measure.measurePreserving_swap (μ := m) (ν := P650.law)).prod (MeasurePreserving.id σ)
    exact (measurePreserving_prodAssoc P650.law m σ).comp (k2.comp k1)
  exact (P650.pres_inp.prod (⟨by fun_prop, rfl⟩ : MeasurePreserving (fun y : ℝ × ℝ => y.1 * y.2) (m.prod σ) _)).comp h1

/-- A new target. -/
theorem redirect_pres : MeasurePreserving (fun x : P650.Smp × ℝ => ((x.1.1.1,(x.2,x.1.1.2.2)) : P650.Inp)) (P650.law.prod unif) P650.inpLaw := by
  have e : unif = P475.un := by
    show volume.restrict (Ico (0 : ℝ) 1) = volume.restrict (Ioo 0 1)
    exact Measure.restrict_congr_set Ioo_ae_eq_Ico.symm
  have h1 : MeasurePreserving (fun x : P650.Smp => (x.1.1,x.1.2.2)) P650.law ((S05.K 2 1).prod (levelLaw 0)) :=
    ((MeasurePreserving.id (S05.K 2 1)).prod measurePreserving_snd).comp P650.pres_inp
  have h2 := h1.prod (MeasurePreserving.id unif)
  have h3 := (measurePreserving_prodAssoc (S05.K 2 1) (levelLaw 0) unif).comp h2
  have h4 := ((MeasurePreserving.id (S05.K 2 1)).prod (Measure.measurePreserving_swap (μ := levelLaw 0) (ν := unif))).comp h3
  rw [e] at h4 ⊢
  exact h4

theorem redirect_len {m σ : Measure ℝ} [IsProbabilityMeasure m] [IsProbabilityMeasure σ] :
    MeasurePreserving (fun x : ℝ × ((P650.Smp × ℝ) × ℝ) => (((x.2.1.1.1.1,(x.2.1.2,x.2.1.1.1.2.2)) : P650.Inp),x.1 * x.2.2))
      (m.prod ((P650.law.prod unif).prod σ)) (P650.inpLaw.prod ((m.prod σ).map fun y => y.1 * y.2)) := by
  have h1 : MeasurePreserving (fun x : ℝ × ((P650.Smp × ℝ) × ℝ) => (x.2.1,(x.1,x.2.2))) (m.prod ((P650.law.prod unif).prod σ))
      ((P650.law.prod unif).prod (m.prod σ)) := by
    have k1 := (measurePreserving_prodAssoc m (P650.law.prod unif) σ).symm
    have k2 := (Measure.measurePreserving_swap (μ := m) (ν := P650.law.prod unif)).prod (MeasurePreserving.id σ)
    exact (measurePreserving_prodAssoc (P650.law.prod unif) m σ).comp (k2.comp k1)
  exact (redirect_pres.prod (⟨by fun_prop, rfl⟩ : MeasurePreserving (fun y : ℝ × ℝ => y.1 * y.2) (m.prod σ) _)).comp h1

/-- What holds at one address, on one side with the length l. -/
structure AtAddress (l : ℝ) (ζ : P1854.Seed) (a : List ℕ) : Prop where
  step : StepFacts (smp ζ.1 ζ.2 a)
  ray : ∀ j, (gift ζ.1 ζ.2 a).Left ζ.2.1 j → 0 < l * (gift ζ.1 ζ.2 a).size →
    RayFacts ((gift ζ.1 ζ.2 a).start ζ.2.1 a) (gift ζ.1 ζ.2 a).field ((gift ζ.1 ζ.2 a).place ζ.2.1 j) (l * (gift ζ.1 ζ.2 a).size)
  fork : ∀ j, (gift ζ.1 ζ.2 a).Left ζ.2.1 j → j ≠ (gift ζ.1 ζ.2 a).first ζ.2.1 → ForkFacts (smp ζ.1 ζ.2 a) ((gift ζ.1 ζ.2 a).place ζ.2.1 j)

theorem address_ae (h1 : StepAE) (h2 : RayAE) (h3 : ForkAE) (h : ChainAt a) {m : Measure ℝ} [IsProbabilityMeasure m] :
    ∀ᵐ x ∂m.prod seedLaw, AtAddress x.1 x.2 a := by
  set σ := seedLaw.map fun ζ => (gift ζ.1 ζ.2 a).size with hσ
  have hs : AEMeasurable (fun ζ : P1854.Seed => (gift ζ.1 ζ.2 a).size) seedLaw := h.sample.1.snd

  have i2 : IsProbabilityMeasure σ := (Measure.isProbabilityMeasure_map_iff hs).2 inferInstance
  have i3 : IsProbabilityMeasure ((m.prod σ).map fun y => y.1 * y.2) := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have a1 : ∀ᵐ x ∂m.prod seedLaw, StepFacts (smp x.2.1 x.2.2 a) :=
    carry (P := fun _ y => StepFacts y.1) h.sample.1 h.sample.2
      (Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae h1))
  have a2 := carry (P := fun l y => 0 < l * y.2 → RayFacts y.1.1.1 y.1.1.2.2 y.1.1.2.1 (l * y.2)) h.sample.1 h.sample.2
      ((input_pres (m := m) (σ := σ)).quasiMeasurePreserving.ae (h2 _ i3))
  have a3 : ∀ j, ∀ᵐ x ∂m.prod seedLaw, ((gift x.2.1 x.2.2 a).Left x.2.2.1 j ∧ j ≠ (gift x.2.1 x.2.2 a).first x.2.2.1) →
      (0 < x.1 * (gift x.2.1 x.2.2 a).size → RayFacts ((gift x.2.1 x.2.2 a).start x.2.2.1 a) (gift x.2.1 x.2.2 a).field
        ((gift x.2.1 x.2.2 a).place x.2.2.1 j) (x.1 * (gift x.2.1 x.2.2 a).size)) ∧
      ForkFacts (smp x.2.1 x.2.2 a) ((gift x.2.1 x.2.2 a).place x.2.2.1 j) := by
    intro j
    set E : Set P1854.Seed := {ζ | (gift ζ.1 ζ.2 a).Left ζ.2.1 j ∧ j ≠ (gift ζ.1 ζ.2 a).first ζ.2.1} with hE
    have b1 : AEMeasurable (fun ζ : P1854.Seed => ((smp ζ.1 ζ.2 a,(gift ζ.1 ζ.2 a).place ζ.2.1 j),(gift ζ.1 ζ.2 a).size)) (seedLaw.restrict E) :=
      ((h.sample.1.fst.prodMk (place_aemeasurable h j)).prodMk hs).restrict
    have b2 := carry (m := m) (P := fun l y => (0 < l * y.2 → RayFacts y.1.1.1.1 y.1.1.1.2.2 y.1.2 (l * y.2)) ∧ ForkFacts y.1.1 y.1.2) b1 (h.next j)
      (((redirect_len (m := m) (σ := σ)).quasiMeasurePreserving.ae (h2 _ i3)).and
        (Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae h3)))
    have e : m.prod (seedLaw.restrict E) = (m.prod seedLaw).restrict (univ ×ˢ E) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [e] at b2
    have b3 := ae_imp_of_ae_restrict b2
    filter_upwards [b3] with x hx hy
    exact hx ⟨mem_univ _, hy⟩
  filter_upwards [a1, a2, ae_all_iff.2 a3] with x c1 c2 c3
  refine ⟨c1, fun j hj hp => ?_, fun j hj hn => (c3 j ⟨hj,hn⟩).2⟩
  by_cases e : j = (gift x.2.1 x.2.2 a).first x.2.2.1
  · rw [e]; exact c2 hp
  · exact (c3 j ⟨hj,e⟩).1 hp

/-! ### All addresses -/

theorem size_pos {ζ : P1854.Seed} (h : ∀ a, StepFacts (smp ζ.1 ζ.2 a)) (a : List ℕ) : 0 < (gift ζ.1 ζ.2 a).size := by
  induction a using List.reverseRecOn with
  | nil => exact one_pos
  | append_singleton a i ih =>
    rw [gift_snoc]
    refine mul_pos ih ?_
    obtain ⟨j, hj, -⟩ := (h a).sizes i
    unfold S07.jumpSize
    rw [hj]
    exact abs_pos.2 (((P142.isJumpEnumeration.2 _).1 _).2 ⟨_, hj⟩).2.2

/-- **Nodes from one sample.** -/
theorem nodes_of (h1 : StepAE) (h2 : RayAE) (h3 : ForkAE) : CriticalFK.P1854.Gap4 := by
  intro hC Λ hΛ
  have := hΛ.prob
  have hp : IsProbabilityMeasure S48.mixedLength := P1361.mixedLength_prob
  have a1 : ∀ᵐ p ∂Λ.prod tapesLaw, ∀ b a, AtAddress p.1.len (p.1.germ b,p.2 b) a :=
    ae_all_iff.2 fun b => (side_pres hΛ b).quasiMeasurePreserving.ae (ae_all_iff.2 fun a => address_ae h1 h2 h3 (hC a))
  have a2 : ∀ᵐ p ∂Λ.prod tapesLaw, ∀ b, (∀ a j, (p.2 b).1 a j ∈ Ioo (0 : ℝ) 1) ∧ (∀ a, Function.Injective ((p.2 b).1 a)) ∧
      ∀ a u v, 0 ≤ u → u < v → v ≤ 1 → ∃ n, (p.2 b).1 a (n + 1) ∈ Ioo u v :=
    ae_all_iff.2 fun b => Measure.quasiMeasurePreserving_snd.ae
      ((measurePreserving_eval (fun _ : Bool => tapeLaw) b).quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae marks_ae))
  filter_upwards [a1, a2, Measure.quasiMeasurePreserving_fst.ae hΛ.shape] with p k1 k2 k3
  have hl : ∀ A, 0 < lenAt p.1 p.2 A := fun A => mul_pos k3.len (size_pos (fun a => (k1 A.1 a).step) A.2)
  exact ⟨fun A => (k1 A.1 A.2).step, fun A j hj => (k1 A.1 A.2).ray j hj (hl A), fun A j hj hn => (k1 A.1 A.2).fork j hj hn,
    fun b a j => (k2 b).1 a j, fun b a => (k2 b).2.1 a, fun b a u v => (k2 b).2.2 a u v⟩

end CriticalFK.P1943
#print axioms CriticalFK.P1943.nodes_of
