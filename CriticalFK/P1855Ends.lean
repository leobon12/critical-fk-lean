import CriticalFK.P1855Like
import CriticalFK.P1761Walls

/-! P1855: **the insides of one disk are exchanged between two explorations.** Everything here is said for fixed grounds (sphere, fields, charts); only
the ends are drawn. `swap_ends`: x and x' are two grounds; y is like x outside of Q and like x' inside of Q; y' the other way round. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1855
open I01 K13 P1832

/-- y and x look the same outside of Q. -/
structure OutLike (y x : Ground) (Q : Set Sph) : Prop where
  roots : ∀ b, SameCaller (bare y) (bare x) (rootCaller (withBase y.2) b) (rootCaller (withBase x.2) b)
  lead : Lead (bare y) (rootCaller (withBase y.2) true) ∧ Lead (bare x) (rootCaller (withBase x.2) true) ∧
    ¬region (bare y) (rootCaller (withBase y.2) true) ⊆ Q
  like : ∀ n m, Lead (bare y) n → Lead (bare x) m → SameCaller (bare y) (bare x) n m → ¬region (bare y) n ⊆ Q →
    Like (bare y) (bare x) n m ∧ SameBit (bare y) (bare x) n m
  own : ∀ n m, Lead (bare y) n → Lead (bare x) m → region (bare y) n = Q → SameBit (bare y) (bare x) n m

/-- y and x look the same inside of Q. -/
def InLike (y x : Ground) (Q : Set Sph) : Prop :=
  ∀ n m, Lead (bare y) n → Lead (bare x) m → SameCaller (bare y) (bare x) n m → region (bare y) n ⊆ Q →
    Like (bare y) (bare x) n m ∧ (region (bare y) n ≠ Q → SameBit (bare y) (bare x) n m)

/-- A set of good explorations: typical, with the local comparison of charts and branches. -/
structure GoodSet (S : Set Tour) : Prop where
  typical : ∀ r ∈ S, Typical r
  sized : ∀ r ∈ S, ∀ r' ∈ S, ∀ n n', SameCaller r r' n n' →
    restrictField (onRegion (region r n)) (realField r.1) = restrictField (onRegion (region r n)) (realField r'.1) → Sized r r' n n'
  branch : ∀ r ∈ S, ∀ r' ∈ S, ∀ n n', Like r r' n n' → SameEnds r r' n n' → ∀ k, SameBranch r r' n n' k
  regular : ∀ r ∈ S, ∀ n, Met r.2.1 n → (caller r.2.1 n).kind = 0 → interior (closure (region r n)) = region r n

abbrev Fresh := (ℕ → S11.CallerEndpoints) × Sph
def dataAt (x : Ground) (s : Fresh) : Data := ((x.2,s.1),s.2)
/-- The surface which is read from the ground x with the ends s. -/
def tourAt (g : Sphered × Data → Input) (x : Ground) (s : Fresh) : Tour := (g (x.1,dataAt x s),dataAt x s)

variable {S : Set Tour} {g : Sphered × Data → Input}

/-- Almost all ends make a good exploration over the ground x. -/
def Full (S : Set Tour) (g : Sphered × Data → Input) (x : Ground) : Prop :=
  ∀ᵐ s ∂freshLaw x.2, tourAt g x s ∈ S ∧ (tourAt g x s).1.2.1 = x.1

theorem ground_at {x : Ground} {s : Fresh} (h : (tourAt g x s).1.2.1 = x.1) : groundOf (tourAt g x s) = x := Prod.ext h rfl

/-- The disk at the address a has the closed place Q. -/
def At (z : ℂ) (U : Window) (a : S12.Address) (Q : Set Sph) (v : Input) : Prop :=
  P1761.DiskAt z U v a ∧ P1586.coreCode v a = P1761.codeOf (closure Q)

/-- Linked callers from like callers with the same ends. -/
theorem linked_of (hS : GoodSet S) {r r' : Tour} (hr : r ∈ S) (hr' : r' ∈ S) {n m : ℕ} (h : Like r r' n m) (he : SameEnds r r' n m) :
    Linked r r' n m :=
  have hs := hS.sized r hr r' hr' n m h.same h.field
  ⟨h.same,hs.size,hs.mass,he,hS.branch r hr r' hr' n m h he⟩

theorem told {r : Tour} (h : Typical r) : ∃ V, IsTour r.2 V ∧ Nest r V ∧ ∀ b, Told r V b := by
  obtain ⟨-,-,-,V,hV,hs⟩ := h.shows
  exact ⟨V,hV,h.nest V hV fun b => (hs b).2.1,fun b => ⟨(hs b).1,(hs b).2.1,(hs b).2.2⟩⟩

/-- The code of a closed set determines it. -/
theorem code_inj {A B : Set Sph} (hA : IsClosed A) (hB : IsClosed B) (h : P1761.codeOf A = P1761.codeOf B) : A = B := by
  ext z
  rw [P1586.mem_of_code hA, P1586.mem_of_code hB]
  exact forall_congr' fun i => imp_congr_right fun _ => decide_eq_decide.1 (congrFun h i)

theorem disk_ne {z : ℂ} {U : Window} {v : Input} {a : S12.Address} (h : P1761.DiskAt z U v a) : a ≠ [] ∧ a ≠ [0] := ⟨h.1,h.2.1⟩

/-- A positive visit off the roots is fresh, its cell is the region of a side of a loop. -/
theorem positive_fresh {r : Tour} {V : S12.Address → Visit} (hV : IsTour r.2 V) {a : S12.Address} (h0 : a ≠ []) (h1 : a ≠ [0])
    (hp : (V a).positive = true) : (V a).goal = 0 ∧ (V a).start = 0 ∧ (V a).part = Metric.ball 0 1 ∧ Lead r (V a).caller ∧
      (caller r.2.1 (V a).caller).kind = 0 ∧ cell r (V a) = region r (V a).caller := by
  have hk : ∃ b i, a = kid b i := by
    induction a using List.reverseRecOn with
    | nil => exact absurd rfl h0
    | append_singleton b i _ =>
      by_cases hb : b = []
      · subst hb
        cases i with
        | zero => exact absurd rfl h1
        | succ i => exact ⟨[],i,rfl⟩
      · exact ⟨b,i,(kid_of hb i).symm⟩
  obtain ⟨b,i,rfl⟩ := hk
  rcases kid_cases hV b i with h | h
  · refine ⟨h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1 hp,?_⟩
    unfold cell; rw [h.2.2.2.1]; rfl
  · rw [h.2.1] at hp; cases hp

/-- A disk with the closed place Q is the region Q. -/
theorem at_cell (hS : GoodSet S) {r : Tour} (hr : r ∈ S) {V : S12.Address → Visit} (hV : IsTour r.2 V) (ht : ∀ b, Told r V b) {z : ℂ} {U : Window}
    {a : S12.Address} {Q : Set Sph} (hQ : interior (closure Q) = Q) (h : At z U a Q r.1) : cell r (V a) = Q ∧ (V a).positive = true := by
  obtain ⟨h1,h2⟩ := h
  have hd := (disk_iff (hS.typical r hr) (ht a) z U).1 h1
  have hf := positive_fresh hV hd.1 hd.2.1 hd.2.2.1
  refine ⟨?_,hd.2.2.1⟩
  have h3 : closure (cell r (V a)) = closure Q := by
    refine code_inj isClosed_closure isClosed_closure ?_
    rw [← h2]
    funext i
    change _ = decide (K13.core r.1 a ∩ _).Nonempty
    rw [(ht a).2.1]; rfl
  have h4 := hS.regular r hr _ hf.2.2.2.1.1.1 hf.2.2.2.2.1
  rw [← hf.2.2.2.2.2, h3, hQ] at h4
  exact h4.symm

/-- **Outside of Q**: like outside, and the same ends there, give the same outside of the disk Q. -/
theorem out_same (hS : GoodSet S) {r r' : Tour} (hr : r ∈ S) (hr' : r' ∈ S) {Q : Set Sph} (hQ : interior (closure Q) = Q)
    (hu : r.1.2.1 = r'.1.2.1) (hρ : r.2.2 = r'.2.2) (hroot : SameRoots r r')
    (hL : ∀ n m, Lead r n → Lead r' m → SameCaller r r' n m → ¬region r n ⊆ Q → Like r r' n m ∧ SameBit r r' n m ∧ SameEnds r r' n m)
    (hB : ∀ n m, Lead r n → Lead r' m → region r n = Q → SameBit r r' n m) {z : ℂ} {U : Window} {a : S12.Address} (w : S10.WallSample)
    (h : At z U a Q r.1) : At z U a Q r'.1 ∧ P1761.outer z U a (r.1,w) = P1761.outer z U a (r'.1,w) := by
  obtain ⟨V,hV,nV,tV⟩ := told (hS.typical r hr)
  obtain ⟨W,hW,nW,tW⟩ := told (hS.typical r' hr')
  obtain ⟨h1,-⟩ := at_cell hS hr hV tV hQ h
  have hd := disk_ne h.1
  have key := outside_same hV hW nV nW hd.1 hd.2 hroot hρ
    (fun n m a1 a2 a3 a4 => by
      obtain ⟨b1,b2,b3⟩ := hL n m a1 a2 a3 (h1 ▸ a4)
      exact ⟨linked_of hS hr hr' b1 b3,b2⟩)
    fun n m a1 a2 a3 => hB n m a1 a2 (a3.trans h1)
  obtain ⟨e1,e2⟩ := outside_eq z U (hS.typical r hr) (hS.typical r' hr') tV tW hu w key
  exact ⟨⟨e1.1 h.1,(congrArg (fun o : P1761.Outer => o.2.2) e2).symm.trans h.2⟩,e2⟩

/-- **Inside of Q**: like inside, and the same ends there, give the same inside of the disk Q, whatever its address is. -/
theorem in_same (hS : GoodSet S) {r r' : Tour} (hr : r ∈ S) (hr' : r' ∈ S) {Q : Set Sph} (hQ : interior (closure Q) = Q)
    (hL : ∀ n m, Lead r n → Lead r' m → SameCaller r r' n m → region r n ⊆ Q →
      Like r r' n m ∧ (region r n ≠ Q → SameBit r r' n m) ∧ SameEnds r r' n m) {z z' : ℂ} {U U' : Window} {a a' : S12.Address} (h : At z U a Q r.1) (h' : At z' U' a' Q r'.1) :
    P1761.inside a r.1 = P1761.inside a' r'.1 := by
  obtain ⟨V,hV,nV,tV⟩ := told (hS.typical r hr)
  obtain ⟨W,hW,nW,tW⟩ := told (hS.typical r' hr')
  obtain ⟨h1,p1⟩ := at_cell hS hr hV tV hQ h
  obtain ⟨h2,p2⟩ := at_cell hS hr' hW tW hQ h'
  have hd := disk_ne h.1
  have hd' := disk_ne h'.1
  obtain ⟨g1,s1,q1,l1,k1,c1⟩ := positive_fresh hV hd.1 hd.2 p1
  obtain ⟨g2,s2,q2,l2,k2,c2⟩ := positive_fresh hW hd'.1 hd'.2 p2
  have hs : SameCaller r r' (V a).caller (W a').caller :=
    ⟨l1.1.1,l2.1.1,c1.symm.trans (h1.trans (h2.symm.trans c2)),⟨fun _ => k2,fun _ => k1⟩⟩
  have hT : Twin r r' (V a) (W a') := ⟨hs,g1.trans g2.symm,s1.trans s2.symm,q1.subset,q2.subset,h1.trans h2.symm⟩
  have rV : interior (closure (cell r (V a))) = cell r (V a) := by rw [c1]; exact hS.regular r hr _ l1.1.1 k1
  refine inside_eq hd.1 hd'.1 tV tW (inside_same hV hW nV nW hd.1 hd'.1 c1 rV hT fun n m a1 a2 a3 a4 => ?_)
  obtain ⟨b1,b2,b3⟩ := hL n m a1 a2 a3 (a4.trans (c1.symm.trans h1).subset)
  exact ⟨linked_of hS hr hr' b1 b3,fun h => b2 fun h' => h (h'.trans (c1.symm.trans h1).symm)⟩

end CriticalFK.P1855
#print axioms CriticalFK.P1855.out_same
#print axioms CriticalFK.P1855.in_same
