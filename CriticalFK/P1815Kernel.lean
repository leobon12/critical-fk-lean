import CriticalFK.P1815Place
import CriticalFK.P1815Fresh

/-! P1815, part 9: **the pool of a spot** (`pool R a`). `Reader`: Borel versions of presence, names and number of the blue root caller. The seeds of a spot are numbered by `J₀`:
source number (level k, name m), target list number (k, m), root point number k. The caller which uses a seed is the first one with this name and with length in the level. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical Topology
namespace CriticalFK.P1815
open P1759 (Spot Base level Apart)
open K13 (Data)

/-! ### Lengths and ends on the sphere -/

/-- Boundary length of caller n on the sphere. -/
def len (b : Base) (n : ℕ) : Measure Pl := (K13.rim (K13.withBase b) n).map (K13.quantum (K13.withBase b) n).embed

theorem embed_meas (b : Base) (n : ℕ) : Measurable (K13.quantum (K13.withBase b) n).embed := P227.measurable_chart_embed.comp measurable_prodMk_left

instance rim_fin (b : Base) (n : ℕ) : IsFiniteMeasure (K13.rim (K13.withBase b) n) := by unfold K13.rim; infer_instance
instance len_fin (b : Base) (n : ℕ) : IsFiniteMeasure (len b n) := by unfold len; infer_instance

theorem rim_len (b : Base) (n : ℕ) (V : Window) : P1759.rimLength b n V = (len b n).restrict (onSphere V) := rfl

theorem len_univ (b : Base) (n : ℕ) : len b n univ = K13.rim (K13.withBase b) n univ := by
  unfold len; rw [Measure.map_apply (embed_meas b n) MeasurableSet.univ, preimage_univ]

/-- Normalized length: the law of a source. -/
theorem len_nrm {b : Base} {n : ℕ} (h : len b n univ ≠ 0) : (S11.seedLaw 0 (K13.rim (K13.withBase b) n)).map (K13.quantum (K13.withBase b) n).embed = nrm pole (len b n) := by
  have e1 : S11.seedLaw 0 (K13.rim (K13.withBase b) n) = (K13.rim (K13.withBase b) n univ)⁻¹ • K13.rim (K13.withBase b) n :=
    ite_eq_left ⟨by rw [← len_univ]; exact pos_iff_ne_zero.2 h,measure_lt_top _ _⟩
  have e2 : nrm pole (len b n) = (len b n univ)⁻¹ • len b n := ite_eq_left ⟨pos_iff_ne_zero.2 h,measure_lt_top _ _⟩
  rw [e1, e2, Measure.map_smul _ (embed_meas b n).aemeasurable, len_univ]; rfl

theorem len_meas (n : ℕ) : Measurable fun b : Base => len b n := by
  have h1 := K13.rim_measurable n
  have h : (fun b : Base => len b n) = fun b => (K13.rim (K13.withBase b) n univ) • K13.pointLaw b n := by
    funext b
    unfold K13.pointLaw
    by_cases h : len b n univ = 0
    · rw [← len_univ, h, zero_smul]; exact Measure.measure_univ_eq_zero.1 h
    · rw [len_nrm h, ← len_univ]
      have e2 : nrm pole (len b n) = (len b n univ)⁻¹ • len b n := ite_eq_left ⟨pos_iff_ne_zero.2 h,measure_lt_top _ _⟩
      rw [e2, smul_smul, ENNReal.mul_inv_cancel h (measure_ne_top _ _), one_smul]
  rw [h]
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [Measure.smul_apply, smul_eq_mul]
  exact ((Measure.measurable_coe MeasurableSet.univ).comp h1).mul ((Measure.measurable_coe hs).comp (K13.point_measurable n))

/-- Sources, target lists and root point on the sphere. -/
def pts (b : Base) (s : P1990.Ends) : Pts Pl :=
  (fun n => ((K13.quantum (K13.withBase b) n).embed (s.1 n).1,fun i => (K13.quantum (K13.withBase b) n).embed ((s.1 n).2 i)),s.2)

theorem pts_meas : Measurable fun p : Base × P1990.Ends => pts p.1 p.2 := by
  have h : ∀ n (g : Base × P1990.Ends → ℂ), Measurable g → Measurable fun p : Base × P1990.Ends => (K13.quantum (K13.withBase p.1) n).embed (g p) := fun n g hg =>
    P227.measurable_chart_embed.comp (((K13.quantum_measurable n).comp measurable_fst).prodMk hg)
  refine (measurable_pi_iff.2 fun n => (h n _ ?_).prodMk (measurable_pi_iff.2 fun i => h n _ ?_)).prodMk (by fun_prop)
  · exact ((measurable_pi_apply n).comp measurable_snd.fst).fst
  · exact (measurable_pi_apply i).comp ((measurable_pi_apply n).comp measurable_snd.fst).snd

/-! ### Measurability of the laws of the seeds -/

instance : MeasurableSpace User := ⊤
instance : DiscreteMeasurableSpace User := ⟨fun _ => trivial⟩
instance : Countable User := by
  have h : Function.Injective fun c : User => (match c with | .none => (0,0) | .root => (1,0) | .src n => (2,n) | .tgt n => (3,n) : ℕ × ℕ) := by
    intro c d h; cases c <;> cases d <;> simp_all
  exact h.countable

theorem restrict_meas {D : Set Pl} (hD : MeasurableSet D) : Measurable fun μ : Measure Pl => μ.restrict D := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [Measure.restrict_apply hs]
  exact Measure.measurable_coe (hs.inter hD)

theorem plaw_joint (a : Spot) (k : ℕ) : Measurable fun p : Measure Pl × Pl => plaw (A := lev) pole sb p.1 a k p.2 := by
  unfold plaw
  refine Measurable.ite (measurable_snd (lev_meas a k)) ?_ measurable_const
  exact (sb a k).H.measurable.comp (((restrict_meas (lev_meas a k)).comp measurable_fst).prodMk measurable_snd)

theorem tlaw_joint (a : Spot) (k : ℕ) : Measurable fun p : Measure Pl × Lst Pl => tlaw (A := lev) pole tb p.1 a k p.2 := by
  unfold tlaw
  exact (tb a k).H.measurable.comp ((((restrict_meas (lev_meas a k)).comp measurable_fst).prodMk
    ((sub_meas pole (prev_measurable (lev_meas a) k)).comp measurable_snd)).prodMk ((sub_meas pole (lev_meas a k)).comp measurable_snd))

theorem slaw_joint (a : Spot) (k : ℕ) : Measurable fun p : (Base × Pts Pl) × (User × ℕ) => slaw (A := lev) pole tb sb (len p.1.1) (len p.1.1 p.2.2) (a,k) p.1.2 p.2.1 := by
  refine measurable_from_prod_countable_left fun c => ?_
  obtain ⟨c,r⟩ := c
  have m1 : ∀ n, Measurable fun p : Base × Pts Pl => (p.2.1 n) := fun n => (measurable_pi_apply n).comp measurable_snd.fst
  cases c with
  | none => exact measurable_const
  | root => exact (plaw_joint a k).comp (((len_meas r).comp measurable_fst).prodMk measurable_snd.snd)
  | src n => exact (plaw_joint a k).comp (((len_meas n).comp measurable_fst).prodMk (m1 n).fst)
  | tgt n => exact (tlaw_joint a k).comp (((len_meas n).comp measurable_fst).prodMk (code_meas.comp (m1 n).snd))

theorem slaw_prob (a : Spot) (k : ℕ) (ν : ℕ → Measure Pl) (νr : Measure Pl) (ω : Pts Pl) (c : User) : IsProbabilityMeasure (slaw (A := lev) pole tb sb ν νr (a,k) ω c) := by
  have h1 := (sb a k).markov
  have h2 := (tb a k).markov
  cases c <;> unfold slaw <;> try unfold plaw
  · infer_instance
  · split_ifs <;> infer_instance
  · split_ifs <;> infer_instance
  · unfold tlaw; infer_instance

/-! ### The reader -/

/-- Borel versions of presence, names, and number of the blue root caller. -/
structure Reader where
  pr : ℕ → Set Base
  pr_meas : ∀ n, MeasurableSet (pr n)
  nm : Spot → ℕ → ℕ → Base → ℕ
  nm_meas : ∀ a k n, Measurable (nm a k n)
  rt : Base → ℕ
  rt_meas : Measurable rt

/-- Numbers of the seeds of one spot. -/
abbrev J₀ := (ℕ × ℕ) ⊕ (ℕ × ℕ) ⊕ ℕ
/-- The level of a seed. -/
def lv : J₀ → ℕ
  | .inl p => p.1
  | .inr (.inl p) => p.1
  | .inr (.inr k) => k

namespace Reader
variable (R : Reader)

/-- Caller n has the name m in level k, and length there. -/
def Act (a : Spot) (k m : ℕ) (b : Base) (n : ℕ) : Prop := b ∈ R.pr n ∧ R.nm a k n b = m ∧ len b n (lev a k) ≠ 0

theorem act_meas (a : Spot) (k m n : ℕ) : MeasurableSet {b | R.Act a k m b n} :=
  (R.pr_meas n).inter ((R.nm_meas a k n (measurableSet_singleton m)).inter (((Measure.measurable_coe (lev_meas a k)).comp (len_meas n)) (measurableSet_singleton 0).compl))

/-- The user of a seed. -/
def cls (a : Spot) (b : Base) : J₀ → User
  | .inl p => if ∃ n, R.Act a p.1 p.2 b n then .src (P598.least (R.Act a p.1 p.2 b)) else .none
  | .inr (.inl p) => if ∃ n, R.Act a p.1 p.2 b n then .tgt (P598.least (R.Act a p.1 p.2 b)) else .none
  | .inr (.inr k) => if len b (R.rt b) (lev a k) ≠ 0 then .root else .none

theorem cls_meas (a : Spot) (j : J₀) : Measurable fun b => R.cls a b j := by
  have h1 : ∀ k m, MeasurableSet {b | ∃ n, R.Act a k m b n} := fun k m => by rw [ofPred_exists]; exact MeasurableSet.iUnion fun n => R.act_meas a k m n
  have h2 : ∀ k m, Measurable fun b => P598.least (R.Act a k m b) := fun k m => P598.measurable_least fun n => R.act_meas a k m n
  rcases j with ⟨k,m⟩ | ⟨k,m⟩ | k
  · exact Measurable.ite (h1 k m) ((measurable_of_countable User.src).comp (h2 k m)) measurable_const
  · exact Measurable.ite (h1 k m) ((measurable_of_countable User.tgt).comp (h2 k m)) measurable_const
  · have h3 : Measurable fun p : Base × ℕ => len p.1 p.2 := measurable_from_prod_countable_left fun n => len_meas n
    have h4 : MeasurableSet {b | len b (R.rt b) (lev a k) ≠ 0} :=
      ((Measure.measurable_coe (lev_meas a k)).comp (h3.comp (measurable_id.prodMk R.rt_meas))) (measurableSet_singleton 0).compl
    exact Measurable.ite h4 measurable_const measurable_const

/-- Law of the seed number j. -/
def seed (a : Spot) (b : Base) (ω : Pts Pl) (j : J₀) : Measure ℝ := slaw (A := lev) pole tb sb (len b) (len b (R.rt b)) (a,lv j) ω (R.cls a b j)

instance (a : Spot) (b : Base) (ω : Pts Pl) (j : J₀) : IsProbabilityMeasure (R.seed a b ω j) := slaw_prob a _ _ _ _ _

theorem seed_meas (a : Spot) (j : J₀) : Measurable fun p : Base × Pts Pl => R.seed a p.1 p.2 j :=
  (slaw_joint a (lv j)).comp (measurable_id.prodMk (((R.cls_meas a j).comp measurable_fst).prodMk (R.rt_meas.comp measurable_fst)))

end Reader

/-! ### The pool -/

theorem keys : Nonempty (J₀ ≃ I01.SeedKey) := by
  have : Infinite J₀ := inferInstance
  have : Infinite I01.SeedKey := inferInstance
  exact nonempty_equiv_of_countable
def key : J₀ ≃ I01.SeedKey := Classical.choice keys
/-- Seeds with the numbers of a pool. -/
def enc₀ : (J₀ → ℝ) ≃ᵐ I01.Seeds := MeasurableEquiv.piCongrLeft (fun _ => ℝ) key

theorem enc_law : (Measure.infinitePi fun _ : J₀ => lam).map enc₀ = I01.seedsLaw := Measure.infinitePi_map_piCongrLeft (μ := fun _ : I01.SeedKey => lam) key

/-- The pool of a spot, from base and ends. -/
def Reader.poolK (R : Reader) (a : Spot) : Kernel (Base × P1990.Ends) I01.Seeds where
  toFun w := (Measure.infinitePi fun j => R.seed a w.1 (pts w.1 w.2) j).map enc₀
  measurable' := by
    refine (Measure.measurable_map _ enc₀.measurable).comp ?_
    refine P227.measurable_infinitePi (ν := fun j (w : Base × P1990.Ends) => R.seed a w.1 (pts w.1 w.2) j) (fun j => ?_) fun j _ => inferInstance
    exact (R.seed_meas a j).comp (measurable_fst.prodMk pts_meas)

instance (R : Reader) (a : Spot) : IsMarkovKernel (R.poolK a) :=
  ⟨fun _ => (Measure.isProbabilityMeasure_map_iff enc₀.measurable.aemeasurable).2 inferInstance⟩

/-- Base and ends of a sample. -/
def partsOf (w : P1868.Full) : Base × P1990.Ends := (w.2.1.1,(w.2.1.2,w.2.2))
theorem partsOf_meas : Measurable partsOf := measurable_snd.fst.fst.prodMk (measurable_snd.fst.snd.prodMk measurable_snd.snd)

/-- The pool of a spot. -/
def Reader.pool (R : Reader) (a : Spot) : Kernel P1868.Full I01.Seeds := (R.poolK a).comap partsOf partsOf_meas
instance (R : Reader) (a : Spot) : IsMarkovKernel (R.pool a) := by unfold Reader.pool; infer_instance

theorem Reader.poolK_apply (R : Reader) (a : Spot) (w : Base × P1990.Ends) : R.poolK a w = (Measure.infinitePi fun j => R.seed a w.1 (pts w.1 w.2) j).map enc₀ := rfl
theorem Reader.pool_apply (R : Reader) (a : Spot) (w : P1868.Full) : R.pool a w = R.poolK a (partsOf w) := rfl

end CriticalFK.P1815
