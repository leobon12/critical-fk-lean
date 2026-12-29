import CriticalFK.P574Tape
import CriticalFK.I01StatementsActual10

/-! One helper run after its history: an event of its continued path which reads letters
from a fixed index on costs its raw probability, up to a universal factor. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
namespace CriticalFK.P574
open I01 S08

instance main_probability (p : ℕ) : IsProbabilityMeasure (rawWordLaw S03.cStar S03.f S03.gTilde p) := by
  unfold rawWordLaw; infer_instance

/-- Letters of the main trace, and all children except number `u`. -/
abbrev Others := F14.Word × List (F14.Step × S08.Filling)
instance : MeasurableSpace Others := ⊤
instance : DiscreteMeasurableSpace Others := ⟨fun _ => trivial⟩

def others (u : ℕ) (z : FiniteBalancedSample) : Others :=
  (z.word, (balancedTrace z.code).steps.eraseIdx u)

/-! ### The runs of the actual sample in terms of the array -/

lemma trace_withTapes (d : ℕ) (z : FiniteBalancedSample) (ω : Tapes) :
    (withTapes d z ω).trace = balancedTrace z.code := rfl

lemma index_lt {d u k n : ℕ} (hk : k < 2*d) (hu : u ≤ n) : u*(2*d)+k < (n+1)*(2*d) := by
  nlinarith [Nat.mul_le_mul_right (2*d) hu]

lemma tape_withTapes {d : ℕ} (z : FiniteBalancedSample) (ω : Tapes) {u k : ℕ} (hk : k < 2*d)
    (hu : u ≤ z.word.length) : runTape (withTapes d z ω) d u k =
      ⟨coinsAt ω (u*(2*d)+k) (S03.diskLoops z.disk.1),
        List.ofFn fun l : Fin (tapeLength z) => tailAt ω (u*(2*d)+k) l⟩ := by
  have := index_lt (d := d) hk hu
  simp only [runTape, withTapes, List.getElem?_ofFn, this, dite_true, Option.getD_some]

/-- The run as a function of the word of the main trace, the filling and the array. -/
def arrayRun (J : S08.Filling) (seed : ℕ → Option ℕ) (d u k : ℕ) (ω : Tapes) : Option HelperRun :=
  helperRun J seed (fun i => coinsAt ω (u*(2*d)+i) (loops J)) k

lemma run_withTapes {d : ℕ} (z : FiniteBalancedSample) (t : Fin d → ℤ) (ω : Tapes) {u k : ℕ}
    (hk : k < 2*d) (hu : u ≤ z.word.length) (ω₀ : Tapes) :
    scheduledRun (withTapes d z ω) t u k = arrayRun ((balancedTrace z.code).fillingAt u)
      (seedSlot (withTapes d z ω₀) t u) d u k ω := by
  refine helperRun_congr _ _ k fun i hi j hj => ?_
  simp only [tape_withTapes z ω (lt_of_le_of_lt hi hk) hu]
  have hj' : j < loops ((balancedTrace z.code).fillingAt u) := hj
  exact (coinsAt_get ω _ (hj'.trans_le (main_loops z u))).trans (coinsAt_get ω _ hj').symm

/-- The continued path of a run, with an infinite tape. -/
def letters (r : HelperRun) (y : ℕ → RawMove) : ℕ → RawMove :=
  splice (r.trace.steps.map fun x => forgetStep x.1) y

lemma increment_eq (r : HelperRun) (y : ℕ → RawMove) {L i : ℕ} (hi : i < L + r.trace.steps.length) :
    r.increment (List.ofFn fun l : Fin L => y l) i = letters r y i := by
  unfold HelperRun.increment letters splice
  simp only [List.length_map]
  by_cases h : i < r.trace.steps.length
  · simp [h]
  · have h1 : r.trace.steps[i]? = none := List.getElem?_eq_none (not_lt.mp h)
    have h2 : i - r.trace.steps.length < L := by omega
    simp [h1, h, h2]

lemma tapeLength_le (z : FiniteBalancedSample) : F14.segmentBudget z.1 ≤ tapeLength z :=
  Finset.le_sup (f := F14.segmentBudget) (Finset.mem_range.mpr (by omega))

lemma finite_perimeter (p : ℕ) : ∀ᵐ z ∂finiteBalancedLaw p, z.1 = p := by
  unfold finiteBalancedLaw
  rw [ae_map_iff (by
    refine Measurable.aemeasurable ?_
    refine (measurable_from_prod_countable_left fun w => ?_)
    refine measurable_from_prod_countable_right fun D => ?_
    refine (measurable_of_countable (fun b : Fin (S03.diskLoops D) → Bool =>
      (⟨p,(D,List.ofFn b),List.ofFn w⟩ : FiniteBalancedSample))).comp
      (Measurable.of_eval fun i => measurable_pi_apply i.val)) .of_discrete]
  exact Filter.Eventually.of_forall fun _ => rfl

/-! ### The history reads coins only -/

lemma history_congr {d : ℕ} (z : FiniteBalancedSample) (t : Fin d → ℤ) {u k : ℕ} (hk : k < 2*d)
    (hu : u ≤ z.word.length) {ω ω' : Tapes}
    (h : ∀ i ≤ k, ∀ c < S03.diskLoops z.disk.1,
      ω (u*(2*d)+i,false,c) = ω' (u*(2*d)+i,false,c)) :
    helperHistory (withTapes d z ω) t u k = helperHistory (withTapes d z ω') t u k ∧
    scheduledRun (withTapes d z ω) t u k = scheduledRun (withTapes d z ω') t u k := by
  have hc : ∀ i ≤ k, (runTape (withTapes d z ω) d u i).coins =
      (runTape (withTapes d z ω') d u i).coins := fun i hi => by
    rw [tape_withTapes z ω (lt_of_le_of_lt hi hk) hu, tape_withTapes z ω' (lt_of_le_of_lt hi hk) hu]
    simp only [coinsAt]
    exact congrArg List.ofFn (funext fun c => by rw [h i hi c c.isLt])
  have hr : ∀ i ≤ k, scheduledRun (withTapes d z ω) t u i = scheduledRun (withTapes d z ω') t u i :=
    fun i hi => helperRun_congr _ _ i fun j hj _ _ => by rw [hc j (hj.trans hi)]
  have hp : helperPolygons (withTapes d z ω) t u k = helperPolygons (withTapes d z ω') t u k :=
    before_congr _ _ k fun j hj _ _ => by rw [hc j hj.le]
  refine ⟨?_, hr k le_rfl⟩
  have he : ((List.range k).filterMap fun i => (scheduledRun (withTapes d z ω) t u i).map
        fun q => q.trace.steps.map Prod.fst) =
      (List.range k).filterMap fun i => (scheduledRun (withTapes d z ω') t u i).map
        fun q => q.trace.steps.map Prod.fst :=
    List.filterMap_congr fun i hi => by rw [hr i (List.mem_range.mp hi).le]
  unfold helperHistory
  rw [he, hr k le_rfl, unusedPolygons, unusedPolygons, hp]
  rfl

/-! ### One child -/

/-- The run exists and its continued path lies in `V`. -/
def Hits {d : ℕ} (t : Fin d → ℤ) (u k : ℕ) (V : Set (ℕ → RawMove)) (z : FiniteBalancedSample) :
    Set Tapes :=
  {ω | ∃ r, scheduledRun (withTapes d z ω) t u k = some r ∧
    letters r (tailAt ω (u*(2*d)+k)) ∈ V}

/-- `V` reads letters with index in `[a,b)`. -/
def Reads (a b : ℕ) (V : Set (ℕ → RawMove)) : Prop := Dep (Ico a b) V
lemma Reads.below {a b : ℕ} {V : Set (ℕ → RawMove)} (h : Reads a b V) : Dep (Iio b) V :=
  Dep.mono h fun _ hi => hi.2

lemma measurable_letters (r : HelperRun) (j : ℕ) :
    Measurable (fun ω : Tapes => letters r (tailAt ω j)) :=
  (measurable_splice _).comp (by simpa using measurable_tail j 0)

def startSites (d u k n : ℕ) : Finset Site :=
  coinSites ((Finset.range (k+1)).image fun i => u*(2*d)+i) n

lemma mem_startSites {d u k n i c : ℕ} (hi : i ≤ k) (hc : c < n) :
    ((u*(2*d)+i,false,c) : Site) ∈ startSites d u k n :=
  Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩,
    Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr rfl, Finset.mem_range.mpr hc⟩⟩
lemma mem_tailSites {j l T : ℕ} (hl : l < T) : ((j,true,l) : Site) ∈ tailSites j 0 T :=
  Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr rfl, Finset.mem_product.mpr
    ⟨Finset.mem_singleton.mpr rfl, Finset.mem_Ico.mpr ⟨Nat.zero_le _,hl⟩⟩⟩

lemma discrete_dep {Y : Type*} [Countable Y] {I : Finset Site} {n : ℕ} (hI : ∀ s ∈ I, s.2.2 < n)
    (f : Tapes → Y) (hf : ∀ x y : Tapes, (∀ s ∈ I, x s = y s) → f x = f y) (y : Y) :
    MeasurableSet {ω | f ω = y} ∧ Dep (I : Set Site) {ω | f ω = y} := by
  let _ : MeasurableSpace Y := ⊤
  have x0 : Bool × RawMove := (false,(.left,0))
  let e : (I → Bool × RawMove) → Tapes := fun w s => if h : s ∈ I then w ⟨s,h⟩ else x0
  have hfe : f = (f ∘ e) ∘ fun ω (s : I) => ω s := by
    funext ω
    exact hf _ _ fun s hs => by simp [e, hs]
  have hm : Measurable f := by
    rw [hfe]
    exact (measurable_of_countable _).comp (by fun_prop)
  exact ⟨hm (MeasurableSet.of_discrete (s := {y})), fun x x' h => by
    simp only [mem_ofPred_eq, hf x x' h]⟩

lemma joint_dep {d : ℕ} (z : FiniteBalancedSample) (t : Fin d → ℤ) {u k : ℕ} (hk : k < 2*d)
    (hu : u ≤ z.word.length) (y : S20.HelperHistory × Option (List RawMove)) :
    let f := fun ω => (helperHistory (withTapes d z ω) t u k,
      (scheduledRun (withTapes d z ω) t u k).map fun r =>
        r.trace.steps.map fun x => forgetStep x.1)
    MeasurableSet {ω | f ω = y} ∧
      Dep (startSites d u k (S03.diskLoops z.disk.1) : Set Site) {ω | f ω = y} := by
  intro f
  refine discrete_dep (n := S03.diskLoops z.disk.1) (fun s hs => ?_) f (fun x x' h => ?_) y
  · simp only [startSites, coinSites, Finset.mem_product, Finset.mem_range] at hs
    exact hs.2.2
  · have := history_congr z t hk hu (ω := x) (ω' := x') fun i hi c hc => h _ (mem_startSites hi hc)
    simp only [f, this.1, this.2]

/-- For a fixed main sample and a fixed history: the letters after index `L` are fresh. -/
lemma fresh_history {d : ℕ} (z : FiniteBalancedSample) (t : Fin d → ℤ) {u k : ℕ} (hk : k < 2*d)
    (hu : u ≤ z.word.length) (η : S20.HelperHistory) {V : Set (ℕ → RawMove)} {T : ℕ}
    (hV : MeasurableSet V) (hVd : Dep (Iio T) V) :
    let L := F14.segmentBudget η.startingPerimeter
    tapeLaw ({ω | helperHistory (withTapes d z ω) t u k = η} ∩ Hits t u k V z) =
      ∑' b : Fin L → RawMove, tapeLaw ({ω | helperHistory (withTapes d z ω) t u k = η} ∩
        Hits t u k {x | ∀ i, x i.val = b i} z) * raw (splice (List.ofFn b) ⁻¹' V) := by
  intro L
  set j := u*(2*d)+k with hj
  let W := fun ω => (scheduledRun (withTapes d z ω) t u k).map fun r =>
        r.trace.steps.map fun x => forgetStep x.1
  let A : List RawMove → Set Tapes := fun v =>
    {ω | (helperHistory (withTapes d z ω) t u k, W ω) = (η, some v)}
  have hA : ∀ v, MeasurableSet (A v) ∧
      Dep (startSites d u k (S03.diskLoops z.disk.1) : Set Site) (A v) := fun v =>
    joint_dep z t hk hu (η, some v)
  have hdec : ∀ V' : Set (ℕ → RawMove), {ω | helperHistory (withTapes d z ω) t u k = η} ∩
      Hits t u k V' z = ⋃ v, A v ∩ {ω | splice v (tailAt ω j) ∈ V'} := by
    intro V'
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, Hits, mem_iUnion, A, W, Prod.mk.injEq,
      Option.map_eq_some_iff]
    constructor
    · rintro ⟨h1,r,h2,h3⟩
      exact ⟨_,⟨h1,r,h2,rfl⟩,h3⟩
    · rintro ⟨v,⟨h1,r,h2,rfl⟩,h3⟩
      exact ⟨h1,r,h2,h3⟩
  have hdis : Pairwise (Function.onFun Disjoint A) := by
    intro v v' hv
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    have := (Prod.mk.inj (h1.symm.trans h2)).2
    exact hv (Option.some.inj this)
  have hlen : ∀ v, (A v).Nonempty → v.length ≤ L := by
    rintro v ⟨ω,hω⟩
    obtain ⟨h1,h2⟩ := Prod.mk.inj hω
    obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp h2
    have hp : η.startingPerimeter = r.filling.1 := by
      rw [← h1]; simp only [helperHistory, hr, Option.map_some, Option.getD_some]
    simp only [L, hp, List.length_map]
    exact helperRun_budget hr
  have htl : Measurable (fun ω : Tapes => tailAt ω j) := by simpa using measurable_tail j 0
  have hsm : ∀ (v : List RawMove) {V' : Set (ℕ → RawMove)}, MeasurableSet V' →
      MeasurableSet {ω : Tapes | splice v (tailAt ω j) ∈ V'} := fun v V' h =>
    ((measurable_splice v).comp htl) h
  have hsum : ∀ V' : Set (ℕ → RawMove), MeasurableSet V' →
      tapeLaw ({ω | helperHistory (withTapes d z ω) t u k = η} ∩ Hits t u k V' z) =
        ∑' v, tapeLaw (A v ∩ {ω | splice v (tailAt ω j) ∈ V'}) := fun V' hV' => by
    rw [hdec V', measure_iUnion (fun v v' hv => (hdis hv).mono inter_subset_left inter_subset_left)
      fun v => (hA v).1.inter (hsm v hV')]
  have hB : ∀ b : Fin L → RawMove, MeasurableSet {x : ℕ → RawMove | ∀ i, x i.val = b i} := by
    intro b
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i.val) (measurableSet_singleton _)
  have hst : ∀ (b : Fin L → RawMove) (x : ℕ → RawMove),
      Starts (List.ofFn b) x ↔ ∀ i, x i.val = b i := by
    intro b x
    unfold Starts
    constructor
    · intro h i; simpa using h i.val (by simp)
    · intro h i hi; simpa using h ⟨i,by simpa using hi⟩
  rw [hsum V hV]
  simp_rw [fun b => hsum _ (hB b), ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun v => ?_
  by_cases hne : (A v).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hne]; simp
  have hs : A v ∩ {ω | splice v (tailAt ω j) ∈ V} = ⋃ b : Fin L → RawMove,
      A v ∩ {ω | Starts (List.ofFn b) (splice v (tailAt ω j)) ∧ splice v (tailAt ω j) ∈ V} := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, hst]
    constructor
    · rintro ⟨h1,h2⟩; exact ⟨fun i => splice v (tailAt ω j) i.val, h1, fun i => rfl, h2⟩
    · rintro ⟨b,h1,-,h2⟩; exact ⟨h1,h2⟩
  have hSm : ∀ b : Fin L → RawMove,
      MeasurableSet {ω : Tapes | Starts (List.ofFn b) (splice v (tailAt ω j))} := fun b => by
    simp only [hst]; exact hsm v (hB b)
  have hm : ∀ b : Fin L → RawMove, MeasurableSet (A v ∩
      {ω | Starts (List.ofFn b) (splice v (tailAt ω j)) ∧ splice v (tailAt ω j) ∈ V}) :=
    fun b => (hA v).1.inter ((hSm b).inter (hsm v hV))
  rw [hs, measure_iUnion ?_ hm]
  · refine tsum_congr fun b => ?_
    rw [fresh (hA v).1 (hA v).2 (by simpa using hlen v hne) hV hVd]
    simp only [hst]
    rfl
  · intro b b' hb
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨-,h1,-⟩ ⟨-,h2,-⟩
    exact hb (funext fun i => ((hst b _).mp h1 i).symm.trans ((hst b' _).mp h2 i))

/-- The same decomposition of the raw sequence. -/
lemma fresh_raw (L : ℕ) {V : Set (ℕ → RawMove)} {T : ℕ}
    (hV : MeasurableSet V) (hVd : Dep (Iio T) V) :
    raw V = ∑' b : Fin L → RawMove, rawWordLaw S03.cStar S03.f S03.gTilde L {b} *
      raw (splice (List.ofFn b) ⁻¹' V) := by
  have hsp : ∀ y, splice [] y = y := fun y => by funext i; simp [splice]
  have hst : ∀ (b : Fin L → RawMove) (x : ℕ → RawMove),
      Starts (List.ofFn b) x ↔ (fun i : Fin L => x i.val) = b := by
    intro b x
    rw [funext_iff]
    unfold Starts
    constructor
    · intro h i; simpa using h i.val (by simp)
    · intro h i hi; simpa using h ⟨i,by simpa using hi⟩
  have htl : Measurable (fun ω : Tapes => tailAt ω 0) := by simpa using measurable_tail 0 0
  have hlaw : tapeLaw.map (fun ω => tailAt ω 0) = raw := by simpa using tail_law 0 0
  have hr : raw.map (fun (x : ℕ → RawMove) (i : Fin L) => x i.val) =
      rawWordLaw S03.cStar S03.f S03.gTilde L := by
    rw [iid_comp rho Fin.val_injective]
    exact Measure.infinitePi_eq_pi _
  have hpre : Measurable (fun (x : ℕ → RawMove) (i : Fin L) => x i.val) := by fun_prop
  have hB : ∀ b : Fin L → RawMove, MeasurableSet {ω : Tapes | Starts (List.ofFn b) (tailAt ω 0)} :=
    fun b => by simp only [hst]; exact (hpre.comp htl) (measurableSet_singleton b)
  rw [← hlaw, Measure.map_apply htl hV]
  have hs : (fun ω => tailAt ω 0) ⁻¹' V = ⋃ b : Fin L → RawMove,
      univ ∩ {ω : Tapes | Starts (List.ofFn b) (splice [] (tailAt ω 0)) ∧
        splice [] (tailAt ω 0) ∈ V} := by
    ext ω
    simp only [mem_preimage, mem_iUnion, univ_inter, mem_ofPred_eq, hsp, hst]
    exact ⟨fun h => ⟨_,rfl,h⟩, fun ⟨_,_,h⟩ => h⟩
  rw [hs, measure_iUnion]
  · refine tsum_congr fun b => ?_
    rw [fresh (J := ∅) (n := 0) MeasurableSet.univ (fun _ _ _ => Iff.rfl) (Nat.zero_le _) hV hVd,
      hlaw, ← hr, Measure.map_apply hpre (measurableSet_singleton b), ← hlaw,
      Measure.map_apply htl (hpre (measurableSet_singleton b))]
    congr 2
    ext ω
    simp only [univ_inter, mem_ofPred_eq, hsp, hst, mem_preimage, mem_singleton_iff]
  · intro b b' hb
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨-,h1,-⟩ ⟨-,h2,-⟩
    exact hb (((hst b _).mp h1).symm.trans ((hst b' _).mp h2))
  · intro b
    simp only [hsp]
    exact MeasurableSet.univ.inter ((hB b).inter (htl hV))

end CriticalFK.P574
