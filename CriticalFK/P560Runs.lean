import CriticalFK.P1163Gaps
import CriticalFK.P1159Base
import CriticalFK.P1159Sweep
import CriticalFK.P1159Nice

/-! P560: runs. A run is a sequence of finite marked maps of one chart, at scales which tend to infinity, whose
exploration trees converge to a fine tree and whose cuts converge. Reading and reconstruction are statements about two runs:
equal limits of the known coordinates force equal limits of the other ones. No probability occurs here, the scales of the two runs need
not be the same, and nothing is said about measurability: this comes from `P560Soft`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P560
open I01 P1163

/-! Fine trees. -/

/-- Position of the label j on the boundary of the disk at a; 1 if it is not there. -/
def labelAt (t : S12.PrimaryInput) (a : S12.Address) (j : ℕ) : ℝ :=
  (t a).elim (fun _ => 1) fun v => (v.2.2.2.2.2.2.2.1 j).elim (fun _ => 1) id

def Present (t : S12.PrimaryInput) (a : S12.Address) (j : ℕ) : Prop := labelAt t a j < 1

def sourceOf (v : Unit ⊕ S12.PrimaryNode) : ℝ := v.elim (fun _ => 0) fun v => v.2.2.2.1

/-- The disk at a is there and goes on with the label list of its parent. -/
def Inherits (t : S12.PrimaryInput) (a : S12.Address) : Prop := (t a).isRight = true ∧ sourceOf (t a) = 0

/-- Side length of the route at time zero, from the source counterclockwise to the target. -/
def leftOf (v : Unit ⊕ S12.PrimaryNode) : ℝ := v.elim (fun _ => 0) fun v => v.2.2.2.2.2.2.1 0 0

/-- The order entry of the labels i and j at a: 0 if i does not come after j. -/
def orderAt (t : S12.PrimaryInput) (a : S12.Address) (i j : ℕ) : ℕ :=
  (t a).elim (fun _ => 0) fun v => (v.2.2.2.2.2.2.2.2 (Nat.pair i j)).elim (fun _ => 0) id

/-- Labels of a typical limit tree: different positions; the first label which is present is the target and passes to no child, each other label
which is present passes to exactly one child. -/
structure LabelFine (t : S12.PrimaryInput) : Prop where
  pos : ∀ a j, Present t a j → 0 < labelAt t a j
  inj : ∀ a i j, Present t a i → labelAt t a i = labelAt t a j → i = j
  up : ∀ a k j, Inherits t (childAddress a k) → Present t (childAddress a k) j → Present t a j
  target : ∀ a, ∃ i, Present t a i ∧ (∀ j < i, ¬ Present t a j) ∧
    (∀ k, Inherits t (childAddress a k) → ¬ Present t (childAddress a k) i) ∧
    ∀ j, j ≠ i → Present t a j → ∃! k, Inherits t (childAddress a k) ∧ Present t (childAddress a k) j
  /-- The target does not lie at the first slot of the boundary list. -/
  aim : ∀ a, ∀ k : ℤ, sourceOf (t a) * P594.perimOf (t a) + leftOf (t a) ≠ k * P594.perimOf (t a)
  /-- Labels which are not on the boundary have the same (last) place in the order. -/
  outside : ∀ a i j, ¬ Present t a i → ¬ Present t a j → orderAt t a i j = 0

/-- Sizes and labels: what is needed besides `P1159.TreeGood`. -/
structure Extra (t : S12.PrimaryInput) : Prop where
  sum : ∀ a, (∑' k, P594.nodeArea (t (childAddress a k))) = P594.nodeArea (t a)
  apart : ∀ a b, a ≠ b → P594.perimOf (t a) = P594.perimOf (t b) → (a = [] ∧ b = [0]) ∨ (a = [0] ∧ b = [])
  labels : LabelFine t

/-- The node at a in the form of `P1159.Nice`. -/
def niceVal (t : S12.PrimaryInput) (a : S12.Address) : ℝ × P1160.Part :=
  (P1311.start (t []), P1160.part (P661.nodePart (t a)))

/-- A fine tree. `nice` contains: jumps are dense up to the lifetime, and there are none later. -/
structure Fine (t : S12.PrimaryInput) : Prop where
  good : P1159.TreeGood t
  nice : ∀ a, P1159.Nice (niceVal t a)
  extra : Extra t

/-! Runs. -/

/-- The entry number i of the block b, or of the rest, is a terminal. -/
def TermIndex (c : FiniteChartCode) : Option (Fin c.blocks) → ℕ → Prop
  | some b, i => i < (compiledLayout c b).terminals.length
  | none, i => i.unpair.2 = 0 ∧ (∀ g ∈ c.groups, i.unpair.1 ∉ g) ∧
      ∃ a t, (mosaicRequests c.key.requests)[i.unpair.1]? = some (.terminal a t)

/-- Sweeps and the continuations of terminals have at least the duration δ. -/
def LongParts (c : FiniteChartCode) (C : ChartCut c) (δ : ℝ) : Prop :=
  (∀ i < c.key.schema.sweeps, δ ≤ C.1.2.1 i) ∧ ∀ b i, TermIndex c b i → ENNReal.ofReal δ ≤ rootDuration (C.2.2 b i)

/-- A fresh caller at a has a source which is at least δ. So the limit tree shows which callers are fresh. -/
def SeedGap (x : PalmSample) (a : S12.Address) (δ : ℝ) : Prop :=
  ∀ d, finiteCaller x a = some d → d.fresh = true → δ ≤ sourceSeed x.2.1.2 d.disk.key

/-- Realized charts whose trees tend to t and whose cuts tend to C. -/
structure Run (c : FiniteChartCode) (P : ℕ → ℝ) (x : ℕ → PalmSample) (m : ℕ → MosaicMarks) (t : S12.PrimaryInput)
    (C : ChartCut c) : Prop where
  fine : Fine t
  seq : P1159.Seq P x t
  big : ∀ n, 1 < P n
  place : ∀ n, Nonempty (P1159.Placement (x n))
  weight : ∀ n, palmWeight (P n) (x n) ≠ 0
  real : ∀ n, c.Realized (x n) (P n) (m n)
  long : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, LongParts c (finiteChartCut c (x n) (P n) (m n)) δ
  seeds : ∀ a, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, SeedGap (x n) a δ
  cut : Tendsto (fun n => finiteChartCut c (x n) (P n) (m n)) atTop (𝓝 C)

/-- The tree and the axes determine the entries with the property T. -/
def ReadsEntries (T : ∀ c : FiniteChartCode, Option (Fin c.blocks) → ℕ → Prop) : Prop :=
  ∀ c : FiniteChartCode, c.Separable → ∀ P x m P' x' m' t C C', Run c P x m t C → Run c P' x' m' t C' → C.1 = C'.1 →
    ∀ b i, T c b i → C.2.1 b i = C'.2.1 b i ∧ C.2.2 b i = C'.2.2 b i

/-- Two runs with one cut; e is a caller which the chart names, f and f' give the addresses of the named callers, and the
trees below the named callers strictly below e agree. -/
structure Twin (c : FiniteChartCode) (e : S12.Address) (P : ℕ → ℝ) (x : ℕ → PalmSample) (m : ℕ → MosaicMarks) (P' : ℕ → ℝ)
    (x' : ℕ → PalmSample) (m' : ℕ → MosaicMarks) (t t' : S12.PrimaryInput) (C : ChartCut c)
    (f f' : S12.Address → S12.Address) : Prop where
  run : Run c P x m t C
  run' : Run c P' x' m' t' C
  mem : e ∈ names c
  at_ : ∀ g ∈ names c, ∀ᶠ n in atTop, mosaicCaller (x n) g = finiteCaller (x n) (f g)
  at' : ∀ g ∈ names c, ∀ᶠ n in atTop, mosaicCaller (x' n) g = finiteCaller (x' n) (f' g)
  below : ∀ g ∈ names c, P594.Above e g → subtree (f g) t = subtree (f' g) t'

/-- A rule for the branch at e. `K T T'`: what may be known already about the two branches. -/
def Rebuilds {B : Type} (K : S12.PrimaryInput → S12.PrimaryInput → Prop) (q : S12.PrimaryInput → B) : Prop :=
  ∀ c : FiniteChartCode, c.Separable → ∀ e P x m P' x' m' t t' C f f', Twin c e P x m P' x' m' t t' C f f' →
    K (subtree (f e) t) (subtree (f' e) t') → q (subtree (f e) t) = q (subtree (f' e) t')

/-! Named callers along a run. -/
section Run
variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}

theorem Run.base (h : Run c P x m t C) : ∃ H : ∀ j, P1159.Placement (x j),
    P1374.Base (P1159.seqData P x t H) () ∧ P1483.Full (P1159.seqData P x t H) () :=
  ⟨fun j => (h.place j).some, P1159.SeqBase_of P x t _ h.fine.good h.seq⟩

theorem caller_prefix {x : PalmSample} (l r : S12.Address) {d} (h : mosaicCaller x (l ++ r) = some d) :
    ∃ d, mosaicCaller x l = some d := by
  induction r using List.reverseRecOn generalizing d with
  | nil => exact ⟨d, by simpa using h⟩
  | append_singleton r s ih =>
    rw [← List.append_assoc] at h
    rcases eq_or_ne (l ++ r) [] with h0 | h0
    · rw [List.append_eq_nil_iff] at h0
      obtain ⟨rfl, rfl⟩ := h0
      rcases s with - | s
      · rw [P874.root_names.1]
        simp only [List.append_nil, List.nil_append] at h
        unfold mosaicCaller at h
        obtain ⟨pr, h1, -⟩ := Option.bind_eq_some_iff.1 h
        exact ⟨freshCaller x.2.1 pr.1 true, by unfold finiteCaller; rw [h1]; rfl⟩
      · have e : ([] : S12.Address) ++ [] ++ [s + 1] = P873.child [] s := by simp [P873.child]
        rw [e, P873.mosaicCaller_child] at h
        obtain ⟨d, h1, -⟩ := Option.bind_eq_some_iff.1 h
        exact ⟨d, h1⟩
    · have e : l ++ r ++ [s] = P873.child (l ++ r) s := by simp only [P873.child, h0, ite_false]
      rw [e, P873.mosaicCaller_child] at h
      obtain ⟨d, h1, -⟩ := Option.bind_eq_some_iff.1 h
      exact ih h1

/-- Every named caller is there. -/
theorem Run.named (h : Run c P x m t C) {e : S12.Address} (he : e ∈ names c) : ∀ᶠ n in atTop, ∃ d, mosaicCaller (x n) e = some d := by
  obtain ⟨H, g, -⟩ := h.base
  have root : ∀ a, ∀ᶠ n in atTop, ∃ d, finiteCaller (x n) a = some d := fun a => by
    obtain ⟨v, hv, -⟩ := h.fine.good.node a
    exact (P873.node_limit (p := P1159.seqData P x t H) (ω := ()) hv (h.seq.node a)).2
  simp only [names, List.mem_toFinset, List.mem_cons, List.mem_flatMap, List.mem_filter, List.mem_inits] at he
  rcases he with rfl | rfl | ⟨r, ⟨hr, -⟩, s, hs⟩
  · exact (root []).mono fun n hn => by rw [P874.root_names.1]; exact hn
  · exact (root [0]).mono fun n hn => by rw [P874.root_names.2]; exact hn
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
    refine .of_forall fun n => ?_
    obtain ⟨d, hd⟩ := P1159.caller_at h.real hi n
    rw [← hs] at hd
    exact caller_prefix e s hd

/-- Addresses of the named callers. -/
theorem Run.places (h : Run c P x m t C) : ∃ f : S12.Address → S12.Address, f [] = [] ∧ f [0] = [0] ∧
    ∀ g ∈ names c, ∀ᶠ n in atTop, mosaicCaller (x n) g = finiteCaller (x n) (f g) := by
  obtain ⟨H, g, -⟩ := h.base
  have key : ∀ e, ∃ a, e ∈ names c → ∀ᶠ n in atTop, mosaicCaller (x n) e = finiteCaller (x n) a := fun e => by
    by_cases he : e ∈ names c
    · obtain ⟨a, v, -, hf⟩ := P1374.follow g e (h.named he)
      exact ⟨a, fun _ => hf⟩
    · exact ⟨[], fun h => absurd h he⟩
  choose f hf using key
  refine ⟨fun e => if e = [] then [] else if e = [0] then [0] else f e, by simp, by simp, fun e he => ?_⟩
  by_cases h1 : e = []
  · subst h1; exact .of_forall fun n => P874.root_names.1
  by_cases h2 : e = [0]
  · subst h2; exact .of_forall fun n => P874.root_names.2
  simpa only [h1, h2, ite_false] using hf e he

/-- The birth numbers of the limit tree. -/
theorem Run.births (h : Run c P x m t C) (a : S12.Address) (v) (hv : t a = .inr v) : v.1 = Encodable.encode a := by
  obtain ⟨H, -⟩ := h.base
  have h2 : ∀ᶠ n in atTop, ∃ d, finiteCaller (x n) a = some d :=
    (P873.node_limit (p := P1159.seqData P x t H) (ω := ()) hv (h.seq.node a)).2
  have hn := h.seq.node a
  rw [hv] at hn
  let φ : Unit ⊕ S12.PrimaryNode → ℕ := Sum.elim (fun _ => 0) (fun v => v.1)
  have hφ : Continuous φ := continuous_const.sumElim continuous_fst
  have h3 := (hφ.tendsto _).comp hn
  have h4 : ∀ᶠ n in atTop, φ (finitePrimary (x n) (P n) (pairAreaUnit (P n)) a) = Encodable.encode a :=
    h2.mono fun n ⟨d, hd⟩ => by simp only [φ, finitePrimary, hd]; rfl
  exact tendsto_nhds_unique h3 (tendsto_const_nhds.congr' (h4.mono fun n hn => hn.symm))

/-- The area of a branch is the sum over its children. -/
theorem Fine.area (h : Fine t) (a : S12.Address) : areaOf (subtree a t) = childArea (subtree a t) := by
  have h1 := h.extra.sum a
  simp only [childAddress_eq] at h1
  have h0 : below a [] = a := by unfold below; split_ifs with h <;> simp [h]
  rw [areaOf, childArea]
  simp only [subtree, nodeArea_rekey, h0, h1]

end Run

/-! The two assemblies for runs. -/

/-- **Reading**: the tree and the axes determine the cut. -/
theorem read_unique {T : ∀ c : FiniteChartCode, Option (Fin c.blocks) → ℕ → Prop} (h1 : ReadsEntries T)
    (h2 : ReadsEntries fun c b i => ¬ T c b i) {c : FiniteChartCode} (hc : c.Separable) {P x m P' x' m' t C C'}
    (h : Run c P x m t C) (h' : Run c P' x' m' t C') (ha : C.1 = C'.1) : C = C' := by
  have key : ∀ b i, C.2.1 b i = C'.2.1 b i ∧ C.2.2 b i = C'.2.2 b i := fun b i => by
    by_cases hT : T c b i
    · exact h1 c hc P x m P' x' m' t C C' h h' ha b i hT
    · exact h2 c hc P x m P' x' m' t C C' h h' ha b i hT
  exact Prod.ext ha (Prod.ext (funext fun b => funext fun i => (key b i).1) (funext fun b => funext fun i => (key b i).2))

/-- **Reconstruction**: the cut determines the tree. Induction over the named callers, from the longest names. -/
theorem rebuild_unique (h1 : Rebuilds (fun _ _ => True) fun T => (headOf T, pathOf T))
    (h2 : Rebuilds (fun T T' => pathOf T = pathOf T') childrenOf)
    (h3 : Rebuilds (fun T T' => headOf T = headOf T' ∧ pathOf T = pathOf T' ∧ childrenOf T = childrenOf T') labelsOf)
    {c : FiniteChartCode} (hc : c.Separable) {P x m P' x' m' t t' C}
    (h : Run c P x m t C) (h' : Run c P' x' m' t' C) : t = t' := by
  obtain ⟨f, f0, f1, hf⟩ := h.places
  obtain ⟨f', f0', f1', hf'⟩ := h'.places
  obtain ⟨K, hK⟩ : ∃ K, ∀ e ∈ names c, e.length ≤ K :=
    ⟨(names c).sup List.length, fun e he => Finset.le_sup (f := List.length) he⟩
  have key : ∀ k, ∀ e ∈ names c, K - e.length ≤ k → subtree (f e) t = subtree (f' e) t' := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro e he hk
      have tw : Twin c e P x m P' x' m' t t' C f f' := ⟨h, h', he, hf, hf', fun g hg hab => by
        have l1 := above_length hab
        have l2 := hK g hg
        exact ih (K - g.length) (by omega) g hg le_rfl⟩
      have r1 := h1 c hc e P x m P' x' m' t t' C f f' tw trivial
      obtain ⟨r1, r2⟩ := Prod.mk.inj r1
      have r3 := h2 c hc e P x m P' x' m' t t' C f f' tw r2
      have r4 := h3 c hc e P x m P' x' m' t t' C f f' tw ⟨r1, r2, r3⟩
      rw [← rebuild_eq _ (h.fine.area (f e)), ← rebuild_eq _ (h'.fine.area (f' e)), r1, r2, r3, r4]
  have e0 := key _ [] (nil_mem c) le_rfl
  have e1 := key _ [0] (red_mem c) le_rfl
  rw [f0, f0'] at e0
  rw [f1, f1'] at e1
  rw [← joinCentral_subtrees t h.births, ← joinCentral_subtrees t' h'.births, e0, e1]

end CriticalFK.P560
#print axioms CriticalFK.P560.read_unique
#print axioms CriticalFK.P560.rebuild_unique
