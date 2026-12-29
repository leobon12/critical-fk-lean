import CriticalFK.P657Plan
import CriticalFK.P659Descend

/-! P843: local obligations for deterministic replay of eligible lists. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P843
open I01 S48 P656 P659 P657

/-- The induction invariant permits unrelated root positive bits and raw pools.
For empty disks the entry and source conditions are deliberately unused. -/
structure Replay {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l}
    (S : Across x y) (twist : Bool)
    (c : FanCaller (ST1.representative x.1.1))
    (d : FanCaller (ST1.representative y.1.1)) : Prop where
  validLeft : CallerValid c
  validRight : CallerValid d
  locatedLeft : Located c.disk
  locatedRight : Located d.disk
  supportedLeft : ∀ t ∈ c.eligible, t ∈ c.originalRim
  supportedRight : ∀ t ∈ d.eligible, t ∈ d.originalRim
  nonemptyLeft : 0 < c.disk.filling.1 → c.eligible ≠ []
  nonemptyRight : 0 < d.disk.filling.1 → d.eligible ≠ []
  disks : DiskRel S.rel c.disk d.disk
  blue : d.disk.blue = (twist ^^ c.disk.blue)
  source : c.sourceIndex = d.sourceIndex
  fresh : c.fresh = d.fresh
  eligible : c.eligible.Perm (d.eligible.map S.names.symm)
  entries : 0 < c.disk.filling.1 → ∀ m,
    entry x c m = (entry y d m).map S.names.symm
  seeds : 0 < c.disk.filling.1 → c.fresh = true →
    sourceSeed x.2 c.disk.key = sourceSeed y.2 d.disk.key

theorem Replay.per {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l}
    {S : Across x y} {twist : Bool} {c d} (h : Replay S twist c d) :
    c.disk.filling.1 = d.disk.filling.1 := congrArg Sigma.fst h.disks.choose

/-- Dense lists have infinitely many visits to each nonempty eligible set.
Use `P657.nth_nested` to express restriction as filtering `entry`, and
`Nat.nth_zero_of_exists` for the first nonactive entry. The correspondence
uses membership (`Perm`), never the order of the eligible lists. -/
def Gap1 : Prop :=
  ∀ k l (x : FiniteSample k) (y : FiniteSample l) (S : Across x y)
    (c : FanCaller (ST1.representative x.1.1))
    (d : FanCaller (ST1.representative y.1.1)),
    DenseSeeds x.2 → DenseSeeds y.2 → CallerValid c → CallerValid d →
    c.eligible ≠ [] → d.eligible ≠ [] →
    (∀ t ∈ c.eligible, t ∈ c.originalRim) →
    (∀ t ∈ d.eligible, t ∈ d.originalRim) →
    DiskRel S.rel c.disk d.disk → c.sourceIndex = d.sourceIndex →
    c.eligible.Perm (d.eligible.map S.names.symm) →
    (∀ m, entry x c m = (entry y d m).map S.names.symm) →
    c.target x = (d.target y).map S.names.symm ∧
    ∀ (L R : List ℕ), L ≠ [] → R ≠ [] →
      (∀ t ∈ L, t ∈ c.eligible) → (∀ t ∈ R, t ∈ d.eligible) →
      L.Perm (R.map S.names.symm) → ∀ m,
      entry x {c with eligible := L} m =
        (entry y {d with eligible := R} m).map S.names.symm

/-- One generation of replay, with explicit inputs for the list calculation
and for every newly exposed birth. Generalize P659CallerTrace and
P659Children using Gap1; use P659.traces_related, forall₂_sort and
detached_direction. Fresh callers use the supplied raw source/list equality;
inherited and terminal callers use the restriction clause of Gap1.
This gap is independent of proofs of Gaps 1 and 3. -/
def Gap2 : Prop := Gap1 →
  ∀ k l (x : FiniteSample k) (y : FiniteSample l) (S : Across x y)
    (twist : Bool) (c : FanCaller (ST1.representative x.1.1))
    (d : FanCaller (ST1.representative y.1.1)),
    DenseSeeds x.2 → DenseSeeds y.2 → Replay S twist c d →
    (∀ ev ∈ callerTrace x c, ∀ F, DiskRel S.rel ev.child F →
      F.blue = (twist ^^ ev.child.blue) → 0 < ev.child.filling.1 →
      sourceSeed x.2 ev.child.key = sourceSeed y.2 F.key ∧
        ∀ j, targetSeed x.2 ev.child.key j = targetSeed y.2 F.key j) →
    (0 < c.disk.filling.1 → SameRun x y c d S.names.symm) ∧
    List.Forall₂ (fun e f => Replay S twist e f ∧ e.positive = f.positive ∧
      (0 < e.disk.filling.1 → callerDirection x e = callerDirection y f))
      (callerChildren x c) (callerChildren y d)

/-- A trace child at any later address omits an initial boundary occurrence.
In each bridge or face model the peeled active dart is outside both piece
images. Propagate omission through `P659.event_sub`; terminal callers with
empty traces retain the same disk. Sorted boundary equality follows from key
equality and contradicts the missing occurrence. No seed comparison or probabilistic hypothesis is needed. -/
def Gap3 : Prop :=
  ∀ k (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)),
    CallerValid c → Located c.disk → ∀ a e, descendCaller x c a = some e →
    ∀ ev ∈ callerTrace x e, 0 < ev.child.filling.1 → ev.child.key ≠ c.disk.key

theorem descend_append {k : ℕ} (x : FiniteSample k)
    (c : FanCaller (ST1.representative x.1.1)) (a b : List ℕ) :
    descendCaller x c (a ++ b) =
      (descendCaller x c a).bind (fun e => descendCaller x e b) := by
  induction a generalizing c with
  | nil => rfl
  | cons i a ih =>
    simp only [List.cons_append,descendCaller]
    cases (callerChildren x c)[i]? <;> simp [ih]

theorem Gap6_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) : P657.Gap6 := by
  intro k l x y c d φ hm
  obtain ⟨hx,hy,hc,hd,hcl,hdl,hcn,hdn,hcs,hds,S,twist,hφ,
    hdis,hblue,hsource,hfresh,hel,hentry,hseed,hbirth⟩ := hm
  have hφ' : (S.names.symm : ℕ → ℕ) = φ := funext hφ
  have hr : Replay S twist c d :=
    ⟨hc,hd,hcl,hdl,hcs,hds,fun _ => hcn,fun _ => hdn,hdis,hblue,
      hsource,hfresh,by simpa only [hφ'] using hel,
      fun _ => by simpa only [hφ'] using hentry,fun _ => hseed⟩
  have run : ∀ a e f b, descendCaller x c b = some e → Replay S twist e f →
      ∀ f', descendCaller y f a = some f' → 0 < f'.disk.filling.1 →
      ∃ e', descendCaller x e a = some e' ∧ SameRun x y e' f' S.names.symm ∧
        (a ≠ [] → e'.positive = f'.positive ∧ callerDirection x e' = callerDirection y f') := by
    intro a
    induction a with
    | nil =>
      intro e f b hb hef f' hf' hp
      cases hf'
      have hs := (h2 h1 k l x y S twist e f hx hy hef (fun ev hev F hF hB hP =>
        hbirth ev.child F hF hB hP (h3 k x c hc hcl b e hb ev hev hP))).1
      exact ⟨e,rfl,hs (by rwa [hef.per]),fun hn => (hn rfl).elim⟩
    | cons i a ih =>
      intro e f b hb hef f' hf' hp
      obtain ⟨_,hchildren⟩ := h2 h1 k l x y S twist e f hx hy hef
        (fun ev hev F hF hB hP =>
          hbirth ev.child F hF hB hP (h3 k x c hc hcl b e hb ev hev hP))
      simp only [descendCaller,Option.bind_eq_some_iff] at hf'
      obtain ⟨g',hg',hf'⟩ := hf'
      obtain ⟨g,hg,hgg⟩ := option_rel_right (forall₂_get hchildren i) hg'
      have hbg : descendCaller x c (b ++ [i]) = some g := by
        rw [descend_append,hb]
        simp [descendCaller,hg]
      obtain ⟨e',he',hs,hsign⟩ := ih g g' (b ++ [i]) hbg hgg.1 f' hf' hp
      refine ⟨e',?_,hs,?_⟩
      · simp only [descendCaller,hg,bind,Option.bind]; exact he'
      · intro _
        cases a with
        | nil =>
          cases he'; cases hf'
          exact ⟨hgg.2.1,hgg.2.2 (by rwa [hgg.1.per])⟩
        | cons j a => exact hsign (by simp)
  intro a d' ha hp
  simpa only [hφ'] using run a c d [] rfl hr d' ha hp

end CriticalFK.P843

#print axioms CriticalFK.P843.Gap6_plan
