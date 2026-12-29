import CriticalFK.P467Lvl
import CriticalFK.P467Opt

/-! P467, part 17: the tree as measurable functions of the pair `x`: beads `mb`, disks `mc`; the pieces of each level as a family `RR` with the data
`DD n` (labels and lengths of the beads up to level `n` and of the disks below); one step of the tree as a map of the indices. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P467
open S41 S44

/-- The bead `σ` on the side `s`, with its label. -/
def mb (s : Side) : List ℕ → Duo → Option (ℝ × Duo)
  | [], x => some (0, x)
  | k :: σ, x => (mb s σ x).bind fun v => row (if σ = [] then s else s.opp) s.opp (v.2, nodeLine s σ.length v.2.2) k
/-- The disk in the bead `σ`. -/
def mc (s : Side) (σ : List ℕ) (x : Duo) : Option (ℝ × Duo) := (mb s σ x).bind fun v => row s s.opp (v.2, nodeLine s σ.length v.2.2) 0

/-- Side; bead or disk; address of the bead. -/
abbrev Ix := Side × Bool × List ℕ

def mv0 (j : Ix) (x : Duo) : Option (ℝ × Duo) := if j.2.1 then mb j.1 j.2.2 x else (mc j.1 j.2.2 x).map fun v => (0, v.2)
/-- The piece `j`. -/
def RR (j : Ix) (x : Duo) : Option Duo := (mv0 j x).map Prod.snd
/-- Its label and lengths. -/
def lo (j : Ix) (x : Duo) : LP := (mv0 j x).map fun v => (v.1, sideLens 2 v.2.1)

/-! ## Measurability -/

theorem measurable_bind {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {o : Duo → Option A} (ho : Measurable o) {f : A → Option B} (hf : Measurable f) :
    Measurable fun x => (o x).bind f := by
  have h := meas_elim (c := fun _ => (none : Option B)) (f := fun q => f q.1) ho measurable_const (hf.comp measurable_fst)
  refine (congrArg Measurable (funext fun x => ?_)).mp h
  cases o x <;> rfl

theorem measurable_rowk (a t : Side) (s : Side) (n k : ℕ) : Measurable fun v : Duo => row a t (v, nodeLine s n v.2) k :=
  (measurable_pi_apply k).comp ((measurable_row a t).comp (measurable_id.prodMk ((measurable_node s n).comp measurable_snd)))

theorem measurable_mb (s : Side) : ∀ σ, Measurable (mb s σ)
  | [] => measurable_some.comp (measurable_const.prodMk measurable_id)
  | k :: σ => measurable_bind (measurable_mb s σ) (f := fun v => row (if σ = [] then s else s.opp) s.opp (v.2, nodeLine s σ.length v.2.2) k) ((measurable_rowk _ _ _ _ _).comp measurable_snd)

theorem measurable_mc (s : Side) (σ : List ℕ) : Measurable (mc s σ) :=
  measurable_bind (measurable_mb s σ) (f := fun v => row s s.opp (v.2, nodeLine s σ.length v.2.2) 0) ((measurable_rowk _ _ _ _ _).comp measurable_snd)

theorem measurable_mv0 (j : Ix) : Measurable (mv0 j) := by
  unfold mv0
  by_cases h : j.2.1 = true
  · simp only [h, ite_true]; exact measurable_mb _ _
  · simp only [h, ite_false]; exact (measurable_omap (measurable_const.prodMk measurable_snd)).comp (measurable_mc _ _)
theorem measurable_RR (j : Ix) : Measurable (RR j) := (measurable_omap measurable_snd).comp (measurable_mv0 j)
theorem measurable_lo (j : Ix) : Measurable (lo j) :=
  (measurable_omap (measurable_fst.prodMk (measurable_sl.comp measurable_snd.fst))).comp (measurable_mv0 j)

/-! ## The levels -/

/-- The pieces at the level `n`: beads of this level and disks of the levels below. -/
def Act (n : ℕ) (j : Ix) : Prop := if j.2.1 then j.2.2.length = n else j.2.2 ≠ [] ∧ j.2.2.length < n
/-- What is known at the level `n`. -/
def Vis (n : ℕ) (j : Ix) : Prop := if j.2.1 then j.2.2.length ≤ n else j.2.2 ≠ [] ∧ j.2.2.length < n
def DD (n : ℕ) (x : Duo) : Ix → LP := fun j => if Vis n j then lo j x else none
theorem measurable_DD (n : ℕ) : Measurable (DD n) := measurable_pi_iff.2 fun j => by
  unfold DD; by_cases h : Vis n j
  · simp only [h, ite_true]; exact measurable_lo j
  · simp only [h, ite_false]; exact measurable_const

def Wt (j : Ix) : ℝ := if j.2.1 then 3 else 2
theorem wt23 (j : Ix) : W23 (Wt j) := by unfold Wt; split_ifs; exacts [Or.inr rfl, Or.inl rfl]
def St (j : Ix) : Steps := if j.2.1 then beadData j.1 j.2.2.length else heights (cellValue j.1 j.2.2.length) (cellValue j.1 j.2.2.length)
instance (j : Ix) : IsProbabilityMeasure (St j).law := by unfold St; split_ifs <;> infer_instance
/-- The law of the piece `j` given the data. -/
def ks (j : Ix) (l : Ix → LP) : Measure (Option Duo) := ko (Wt j) (St j) (l j)
theorem measurable_ks (j : Ix) : Measurable (ks j) := (measurable_ko _ _).comp (measurable_pi_apply j)

/-! ## One step -/

/-- The pieces of the piece `i`: for a bead the pieces of its line, for a disk the disk itself. -/
def rr (i : Ix) (y : Option Duo) (s' : Side) : RawChain Duo := fun k =>
  if i.2.1 then y.bind fun x => row s' i.1.opp (x, nodeLine i.1 i.2.2.length x.2) k else if s' = i.1 ∧ k = 0 then y.map fun x => (0, x) else none
def lam' (i : Ix) (y : Option Duo) : Side → Lns := fun s' => lnsD (rr i y s')
def re (i : Ix) (q : Side × ℕ) (y : Option Duo) : Option Duo := (rr i y q.1 q.2).map Prod.snd
def Wq (i : Ix) (q : Side × ℕ) : ℝ := if i.2.1 then (if q.1 = i.1 then 2 else 3) else 2
def Sq (i : Ix) (q : Side × ℕ) : Steps := if i.2.1 then childData i.1 i.2.2.length q.1 else St i
instance (i : Ix) (q : Side × ℕ) : IsProbabilityMeasure (Sq i q).law := by unfold Sq; split_ifs <;> infer_instance
def kq (i : Ix) (q : Side × ℕ) (l : Side → Lns) : Measure (Option Duo) := ko (Wq i q) (Sq i q) (l q.1 q.2)

theorem measurable_rr (i : Ix) (s' : Side) : Measurable fun y => rr i y s' := by
  refine measurable_pi_iff.2 fun k => ?_
  unfold rr
  by_cases h : i.2.1 = true
  · simp only [h, ite_true]
    have h1 := meas_elim (o := fun y : Option Duo => y) (c := fun _ => (none : Option (ℝ × Duo))) (f := fun q => row s' i.1.opp (q.1, nodeLine i.1 i.2.2.length q.1.2) k) measurable_id
      measurable_const ((measurable_rowk _ _ _ _ _).comp measurable_fst)
    refine (congrArg Measurable (funext fun y => ?_)).mp h1
    cases y <;> rfl
  · simp only [h, ite_false]
    by_cases h2 : s' = i.1 ∧ k = 0
    · simp only [h2, and_self, ite_true]; exact measurable_omap (measurable_const.prodMk measurable_id)
    · simp only [h2, ite_false]; exact measurable_const
theorem measurable_lam' (i : Ix) : Measurable (lam' i) := measurable_pi_iff.2 fun s' => measurable_lnsD.comp (measurable_rr i s')
theorem measurable_re (i : Ix) (q : Side × ℕ) : Measurable (re i q) := (measurable_omap measurable_snd).comp ((measurable_pi_apply q.2).comp (measurable_rr i q.1))
theorem measurable_kq (i : Ix) (q : Side × ℕ) : Measurable (kq i q) := (measurable_ko _ _).comp ((measurable_pi_apply q.2).comp (measurable_pi_apply q.1))

/-- The piece in which `j` lies, and its place there; `n` is the level before. -/
def par (n : ℕ) (j : Ix) : Ix × (Side × ℕ) :=
  if j.2.1 then ((j.1, true, j.2.2.tail), (j.1.opp, j.2.2.headD 0)) else if j.2.2.length = n then ((j.1, true, j.2.2), (j.1, 0)) else (j, (j.1, 0))

theorem act_par {n : ℕ} {j : Ix} (h : Act (n + 1) j) : Act n (par n j).1 := by
  obtain ⟨s, b, σ⟩ := j
  cases b
  · simp only [Act, Bool.false_eq_true, ite_false] at h
    by_cases h2 : σ.length = n
    · simp [Act, par, h2]
    · simp only [Act, par, h2, Bool.false_eq_true, ite_false]; exact ⟨h.1, by omega⟩
  · simp only [Act, ite_true] at h
    simp [Act, par, h]

theorem par_inj {n : ℕ} {i j : Ix} (hi : Act (n + 1) i) (hj : Act (n + 1) j) (h : par n i = par n j) : i = j := by
  obtain ⟨s, b, σ⟩ := i
  obtain ⟨s', b', σ'⟩ := j
  have key : ∀ s : Side, s.opp ≠ s := fun s => by cases s <;> simp [Side.opp]
  cases b <;> cases b'
  · simp only [par, Bool.false_eq_true, ite_false] at h
    split_ifs at h <;> simp_all
  · simp only [par, Bool.false_eq_true, ite_false, ite_true] at h
    split_ifs at h with h1
    · simp only [Prod.mk.injEq] at h
      exact absurd (h.2.1.symm.trans h.1.1) (key s')
    · simp at h
  · simp only [par, Bool.false_eq_true, ite_false, ite_true] at h
    split_ifs at h with h1
    · simp only [Prod.mk.injEq] at h
      exact absurd (h.2.1.trans h.1.1.symm) (key s)
    · simp at h
  · simp only [par, ite_true, Prod.mk.injEq] at h
    simp only [Act, ite_true] at hi hj
    cases σ with
    | nil => simp at hi
    | cons a σ => cases σ' with
      | nil => simp at hj
      | cons a' σ' => simp_all

/-- The piece `j` of the next level is a piece of its parent. -/
theorem rr_par {n : ℕ} (hn : n ≠ 0) {j : Ix} (h : Act (n + 1) j) (x : Duo) :
    rr (par n j).1 (RR (par n j).1 x) (par n j).2.1 (par n j).2.2 = if j.2.1 then mv0 j x else if j.2.2.length = n then mc j.1 j.2.2 x else mv0 j x := by
  obtain ⟨s, b, σ⟩ := j
  cases b
  · by_cases h2 : σ.length = n
    · simp only [par, h2, Bool.false_eq_true, ite_false, ite_true, rr, RR, mv0, mc]
      cases mb s σ x <;> rfl
    · simp only [par, h2, Bool.false_eq_true, ite_false, rr, RR, mv0, and_self, ite_true]
      cases mc s σ x <;> rfl
  · simp only [Act, ite_true] at h
    cases σ with
    | nil => simp at h
    | cons k σ =>
      have h3 : σ ≠ [] := by rintro rfl; simp at h; exact hn h
      simp only [par, ite_true, rr, RR, mv0, List.tail_cons, List.headD_cons, mb, h3, ite_false]
      cases mb s σ x <;> rfl

theorem re_par {n : ℕ} (hn : n ≠ 0) {j : Ix} (h : Act (n + 1) j) (x : Duo) : re (par n j).1 (par n j).2 (RR (par n j).1 x) = RR j x := by
  unfold re
  rw [rr_par hn h]
  obtain ⟨s, b, σ⟩ := j
  cases b
  · by_cases h2 : σ.length = n
    · simp only [h2, Bool.false_eq_true, ite_false, ite_true, RR, mv0]; cases mc s σ x <;> rfl
    · simp only [h2, Bool.false_eq_true, ite_false, RR]
  · simp only [ite_true, RR]

/-- The label of a disk is 0. -/
def fx (j : Ix) (o : LP) : LP := if j.2.1 then o else o.map fun q => (0, q.2)
theorem measurable_fx (j : Ix) : Measurable (fx j) := by
  unfold fx; by_cases h : j.2.1 = true
  · simp only [h, ite_true]; exact measurable_id
  · simp only [h, ite_false]; exact measurable_omap (measurable_const.prodMk measurable_snd)

theorem lam_par {n : ℕ} (hn : n ≠ 0) {j : Ix} (h : Act (n + 1) j) (x : Duo) :
    fx j (lam' (par n j).1 (RR (par n j).1 x) (par n j).2.1 (par n j).2.2) = lo j x := by
  show fx j ((rr (par n j).1 (RR (par n j).1 x) (par n j).2.1 (par n j).2.2).map fun q => (q.1, sideLens 2 q.2.1)) = _
  rw [rr_par hn h]
  obtain ⟨s, b, σ⟩ := j
  cases b
  · by_cases h2 : σ.length = n
    · simp only [h2, Bool.false_eq_true, ite_false, ite_true, lo, mv0, fx]; cases mc s σ x <;> rfl
    · simp only [h2, Bool.false_eq_true, ite_false, lo, mv0, fx]; cases mc s σ x <;> rfl
  · simp only [ite_true, lo, fx]

theorem ko_fx (j : Ix) (W : ℝ) (b : Steps) (o : LP) : ko W b (fx j o) = ko W b o := by
  unfold fx; split_ifs
  · rfl
  · cases o <;> rfl

/-- The weight and the field of a piece are those which its parent gives. -/
theorem par_kernel {n : ℕ} {j : Ix} (h : Act (n + 1) j) : Wq (par n j).1 (par n j).2 = Wt j ∧ Sq (par n j).1 (par n j).2 = St j := by
  obtain ⟨s, b, σ⟩ := j
  have key : s.opp ≠ s := by cases s <;> simp [Side.opp]
  cases b
  · by_cases h2 : σ.length = n
    · simp [par, h2, Wq, Wt, Sq, St, childData]
    · simp [par, h2, Wq, Wt, Sq, St]
  · simp only [Act, ite_true] at h
    cases σ with
    | nil => simp at h
    | cons k σ => simp [par, Wq, Wt, Sq, St, childData, key]

/-- The data of the next level. -/
def pD (n : ℕ) (l : (Ix → LP) × ({i // Act n i} → (Side → Lns))) : Ix → LP := fun j =>
  if Vis n j then l.1 j else if h : Act (n + 1) j then fx j (l.2 ⟨(par n j).1, act_par h⟩ (par n j).2.1 (par n j).2.2) else none
theorem measurable_pD (n : ℕ) : Measurable (pD n) := measurable_pi_iff.2 fun j => by
  unfold pD
  by_cases h : Vis n j
  · simp only [h, ite_true]; exact (measurable_pi_apply j).comp measurable_fst
  · by_cases h2 : Act (n + 1) j
    · simp only [h, h2, ite_false, dite_true]
      exact (measurable_fx j).comp ((measurable_pi_apply _).comp ((measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_snd)))
    · simp only [h, h2, ite_false, dite_false]; exact measurable_const

theorem pD_eq {n : ℕ} (hn : n ≠ 0) (x : Duo) : pD n (DD n x, fun i => lam' i.1 (RR i.1 x)) = DD (n + 1) x := by
  funext j
  unfold pD DD
  by_cases h : Vis n j
  · have h' : Vis (n + 1) j := by
      unfold Vis at h ⊢; split_ifs at h ⊢
      · omega
      · exact ⟨h.1, by omega⟩
    simp only [h, h', ite_true]
  · by_cases h2 : Act (n + 1) j
    · have h' : Vis (n + 1) j := by
        unfold Act at h2; unfold Vis; split_ifs at h2 ⊢
        · exact h2.le
        · exact h2
      simp only [h, h2, h', ite_false, dite_true, ite_true]
      exact lam_par hn h2 x
    · have h' : ¬ Vis (n + 1) j := fun h3 => by
        unfold Vis at h h3; unfold Act at h2; split_ifs at h h2 h3
        · omega
        · exact h2 h3
      simp only [h, h2, h', ite_false, dite_false]

/-- **One step of the levels** for conditional independence. -/
theorem step_sub {μ : Measure Duo} {n : ℕ} (hn : n ≠ 0)
    (h : CI μ (fun x => (DD n x, fun i : {i // Act n i} => lam' i.1 (RR i.1 x))) (fun (q : {i // Act n i} × (Side × ℕ)) x => re q.1.1 q.2 (RR q.1.1 x))
      fun q l => kq q.1.1 q.2 (l.2 q.1)) :
    CI μ (DD (n + 1)) (fun j : {j // Act (n + 1) j} => RR j.1) fun j => ks j.1 := by
  let φ : {j // Act (n + 1) j} → {i // Act n i} × (Side × ℕ) := fun j => (⟨(par n j.1).1, act_par j.2⟩, (par n j.1).2)
  have hφ : Function.Injective φ := fun i j e => by
    have e1 : (par n i.1).1 = (par n j.1).1 := congrArg (fun q => q.1.1) e
    have e2 : (par n i.1).2 = (par n j.1).2 := congrArg (fun q => q.2) e
    exact Subtype.ext (par_inj i.2 j.2 (Prod.ext e1 e2))
  have h1 := h.sub hφ (measurable_pD n) (κ' := fun j => ks j.1) fun j => Eventually.of_forall fun x => by
    rw [pD_eq hn x]
    show ko (Wq (par n j.1).1 (par n j.1).2) (Sq (par n j.1).1 (par n j.1).2) (lam' (par n j.1).1 (RR (par n j.1).1 x) (par n j.1).2.1 (par n j.1).2.2) = ko (Wt j.1) (St j.1) (DD (n + 1) x j.1)
    have h' : Vis (n + 1) j.1 := by
      have h2 := j.2
      unfold Act at h2; unfold Vis; split_ifs at h2 ⊢
      · exact h2.le
      · exact h2
    rw [(par_kernel j.2).1, (par_kernel j.2).2, show DD (n + 1) x j.1 = lo j.1 x from ite_eq_left h', ← lam_par hn j.2 x, ko_fx]
  refine (congrArg₂ (fun a b => CI μ a b fun j : {j // Act (n + 1) j} => ks j.1) (funext fun x => pD_eq hn x) (funext fun j => funext fun x => ?_)).mp h1
  exact re_par hn j.2 x

end CriticalFK.P467
