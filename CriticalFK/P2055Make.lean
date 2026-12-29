import CriticalFK.P2055Caller
import CriticalFK.P2055Node
import CriticalFK.P1993Defs
import CriticalFK.P1945Cell
import CriticalFK.P1998Special

/-! P2055, part 4: **the moved exploration** (`moved`) and what is said about pairs of callers (`Mate`): same coordinates of the disk, embedding followed by the inverse similarity, field of the disk lowered by log t. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2055
open CriticalFK.I01
open S11
open K13 (Slice Data Met caller quantum source target branchOf)
open P1853 (baseOf)
open P1897 (bk mvP mvC Rel af)
open P230 (fac resc RunScaled)
open P1622 (Explored inUnit)
open P1998 (reframe)
open P701 (affineSphere)

variable {z a : ℂ} {t : ℝ}

theorem aff_eq (z : ℂ) (ha : a ≠ 0) (p : Sph) : P1917.aff z a ha p = affineSphere z a p := P1991.move_apply ha p
theorem aff_symm (z : ℂ) (ha : a ≠ 0) (p : Sph) : affineSphere z a ((P1917.aff z a ha).symm p) = p := by rw [← aff_eq z ha]; exact Homeomorph.apply_symm_apply _ _
theorem symm_image (z : ℂ) (ha : a ≠ 0) (A : Set Sph) : (P1917.aff z a ha).symm '' A = affineSphere z a ⁻¹' A := by
  rw [Homeomorph.image_symm]; exact congrArg (· ⁻¹' A) (P1991.move_coe ha)

/-! ### The central slot -/

theorem pull_one (J : S10.AuxiliaryField) : P1915.pull 0 1 J = J := congrArg Prod.snd (P701.zoom_id ((0 : PlaneField),J) 0)

theorem exists_root (ha : a ≠ 0) {J K : S10.AuxiliaryField} (h : Fields z a J K) {i : ℕ} (hi : P1896.Rooted J i) :
    ∃ i', (z = 0 ∧ a = 1 → i' = i) ∧ P1896.Rooted K i' ∧ wallTrace (comparisonWalls K) i' = affineSphere z a ⁻¹' wallTrace (comparisonWalls J) i := by
  by_cases h1 : z = 0 ∧ a = 1
  · obtain ⟨rfl, rfl⟩ := h1
    obtain rfl : K = J := h.eq.trans (pull_one J)
    exact ⟨i, fun _ => rfl, hi, by rw [P701.affine_id, preimage_id]⟩
  · obtain ⟨R, h2, h3⟩ := hi
    obtain ⟨X, M⟩ := wall_mate ha h (P231.occurs_of h.fair h2 h3)
    obtain ⟨j, hj⟩ := M.occ'
    have hj' : comparisonWalls K (2 * j + 1) = some X := (P220.comparisonWalls_odd _ _).trans hj
    exact ⟨2 * j + 1, fun k => absurd k h1, ⟨X, hj', ((h.nice'.valid false).1 X M.occ').2.1⟩, by rw [trace_at hj', trace_at h2, M.trace, symm_image]⟩

/-! ### The slice -/

/-- Signed field, real field and central slot of the moved exploration. -/
def baseField (t : ℝ) (z a : ℂ) (σ : Slice) : PlaneField × S10.AuxiliaryField :=
  (shift (zoomFields z a 0 (σ.1.2.1,σ.1.1)).1 (-Real.log t),P1915.pull z a σ.1.1)

def newRoot (z a : ℂ) (σ : Slice) : ℕ :=
  Classical.epsilon fun i' => (z = 0 ∧ a = 1 → i' = σ.1.2.2.1) ∧ P1896.Rooted (P1915.pull z a σ.1.1) i' ∧
    wallTrace (comparisonWalls (P1915.pull z a σ.1.1)) i' = affineSphere z a ⁻¹' wallTrace (comparisonWalls σ.1.1) σ.1.2.2.1

/-- The slice without charts: it has the callers. -/
def bare (t : ℝ) (z a : ℂ) (σ : Slice) : Slice := (((baseField t z a σ).2,(baseField t z a σ).1,newRoot z a σ,σ.1.2.2.2),σ.2)

/-- The mate in σ of a caller. -/
def mateOf (t : ℝ) (z a : ℂ) (σ : Slice) (n' : ℕ) : ℕ := Classical.epsilon fun n => Twin z a σ (bare t z a σ) n n'

/-- **The moved slice.** -/
def slice (t : ℝ) (z : ℂ) (ha : a ≠ 0) (σ : Slice) : Slice :=
  (((baseField t z a σ).2,(baseField t z a σ).1,newRoot z a σ,
    fun n' => mvC z ha (resc (-Real.log t) (quantum σ (mateOf t z a σ n')).disk) (quantum σ (mateOf t z a σ n'))),fun n' => σ.2 (mateOf t z a σ n'))

/-- **The moved exploration.** -/
def moved (t : ℝ) (z : ℂ) (ha : a ≠ 0) (r : Explored) : Explored :=
  ((inUnit t (reframe z a r.1.1),r.1.2),(slice t z ha r.2.1,(P1917.aff z a ha).symm r.2.2))

/-- The callers do not read the charts. -/
theorem twin_iff (ha : a ≠ 0) {σ : Slice} {n n' : ℕ} : Twin z a σ (slice t z ha σ) n n' ↔ Twin z a σ (bare t z a σ) n n' :=
  ⟨fun h => ⟨h.met, h.met', h.kind, h.bit, h.rel⟩, fun h => ⟨h.met, h.met', h.kind, h.bit, h.rel⟩⟩

/-- What is used of the callers of one exploration. -/
structure Ground (z a : ℂ) (σ : Slice) : Prop where
  fields : Fields z a σ.1.1 (P1915.pull z a σ.1.1)
  rooted : P1896.Rooted σ.1.1 σ.1.2.2.1

variable {σ : Slice}

theorem root_spec (ha : a ≠ 0) (h : Ground z a σ) : (z = 0 ∧ a = 1 → newRoot z a σ = σ.1.2.2.1) ∧ P1896.Rooted (P1915.pull z a σ.1.1) (newRoot z a σ) ∧
    wallTrace (comparisonWalls (P1915.pull z a σ.1.1)) (newRoot z a σ) = affineSphere z a ⁻¹' wallTrace (comparisonWalls σ.1.1) σ.1.2.2.1 :=
  Classical.epsilon_spec (exists_root ha h.fields h.rooted)

theorem centre (ha : a ≠ 0) (h : Ground z a σ) : Centre z a σ (slice t z ha σ) := ⟨h.rooted, (root_spec ha h).2.1, (root_spec ha h).2.2⟩

theorem mateOf_eq (ha : a ≠ 0) (h : Ground z a σ) {n n' : ℕ} (T : Twin z a σ (slice t z ha σ) n n') : mateOf t z a σ n' = n := by
  have h1 : Twin z a σ (bare t z a σ) (mateOf t z a σ n') n' :=
    Classical.epsilon_spec (p := fun n => Twin z a σ (bare t z a σ) n n') ⟨n, (twin_iff ha).1 T⟩
  exact mate_inj ha (σ' := slice t z ha σ) h.fields (centre ha h) ((twin_iff ha).2 h1) T

/-! ### Pairs of callers -/

/-- **The caller n of σ and the caller n' of σ'**: the same disk, seen through the similarity, with the lengths divided by t. -/
structure Mate (t : ℝ) (z : ℂ) (ha : a ≠ 0) (σ σ' : Slice) (n n' : ℕ) : Prop where
  twin : Twin z a σ σ' n n'
  chart : quantum σ' n' = mvC z ha (resc (-Real.log t) (quantum σ n).disk) (quantum σ n)
  ends : σ'.2 n' = σ.2 n

theorem mate_twin (ha : a ≠ 0) (h : Ground z a σ) {n n' : ℕ} (T : Twin z a σ (slice t z ha σ) n n') : Mate t z ha σ (slice t z ha σ) n n' := by
  refine ⟨T, ?_, ?_⟩
  · show mvC z ha (resc (-Real.log t) (quantum σ (mateOf t z a σ n')).disk) (quantum σ (mateOf t z a σ n')) = _
    rw [mateOf_eq ha h T]
  · show σ.2 (mateOf t z a σ n') = _
    rw [mateOf_eq ha h T]

namespace Mate
variable {ha : a ≠ 0} {σ' : Slice} {n n' : ℕ}

theorem disk (M : Mate t z ha σ σ' n n') : (quantum σ' n').disk = resc (-Real.log t) (quantum σ n).disk := by rw [M.chart]; rfl
theorem embed (M : Mate t z ha σ σ' n n') (w : ℂ) : (quantum σ' n').embed w = (P1917.aff z a ha).symm ((quantum σ n).embed w) := by rw [M.chart]; rfl
theorem embed_fwd (M : Mate t z ha σ σ' n n') (w : ℂ) : affineSphere z a ((quantum σ' n').embed w) = (quantum σ n).embed w := by rw [M.embed, aff_symm]
theorem image (M : Mate t z ha σ σ' n n') (A : Set ℂ) : (quantum σ' n').embed '' A = affineSphere z a ⁻¹' ((quantum σ n).embed '' A) := by
  rw [← symm_image z ha, image_image]; exact image_congr fun w _ => M.embed w
theorem source (M : Mate t z ha σ σ' n n') : K13.source σ' n' = K13.source σ n := congrArg Prod.fst M.ends
theorem target (M : Mate t z ha σ σ' n n') (j : ℕ) : K13.target σ' n' j = K13.target σ n j := congrArg (fun e : CallerEndpoints => e.2 j) M.ends
theorem region (M : Mate t z ha σ σ' n n') : callerRegion (K13.alone σ') 0 n' = affineSphere z a ⁻¹' callerRegion (K13.alone σ) 0 n := M.image _

variable (hf : P223.Fits (quantum σ n) (caller σ n).node.domain)
include hf

theorem fits (M : Mate t z ha σ σ' n n') : P223.Fits (quantum σ' n') (caller σ' n').node.domain := by
  rw [M.chart, M.twin.dom]; exact P1897.mvC_fits z ha _ hf

/-- The scalar field in the disk is the same. -/
theorem reads (M : Mate t z ha σ σ' n n') {k : Fld dWin} (hp : (quantum σ n).Pulls 0 (caller σ n).node.field k) : (quantum σ' n').Pulls 0 (caller σ' n').node.field k := by
  obtain ⟨g, R⟩ := M.twin.rel
  have e0 : mvP z a 0 g = MoT.S03F1.comp ⊤ (af z a) g := by unfold mvP; rw [zero_mul, P1897.shift_nil]
  rw [R.fld, ← P231.Q_nil] at hp
  have p1 := P1897.mvC_pulls z ha (resc (-Real.log t) (quantum σ n).disk) hf 0 0 ((P1897.pulls_res hf 0).1 hp)
  rw [P231.Q_nil, zero_mul, zero_add, P1897.shift_nil, P1897.shift_nil, ← P231.Q_nil] at p1
  have p2 := (P1897.pulls_res (P1897.mvC_fits z ha (resc (-Real.log t) (quantum σ n).disk) hf) 0).2 p1
  rw [R.fld', e0, M.chart, R.dom, ← P231.Q_nil]; exact p2

theorem scalar (M : Mate t z ha σ σ' n n') {k : Fld dWin} (hp : (quantum σ n).Pulls 0 (caller σ n).node.field k) :
    unitScalar K13.depth (K13.alone σ').1 0 n' = unitScalar K13.depth (K13.alone σ).1 0 n :=
  (P1945.pull_eq (M.fits hf) (M.reads hf hp)).trans (P1945.pull_eq hf hp).symm

omit hf in
theorem marked (M : Mate t z ha σ σ' n n') (j : ℕ) : P1860.markedAt σ' n' j = ((resc (-Real.log t) (quantum σ n).disk,K13.source σ n),K13.target σ n j) := by
  unfold P1860.markedAt; rw [M.disk, M.source, M.target]
end Mate

/-- What is used of the branches of the caller n. -/
structure Runs (σ : Slice) (n : ℕ) : Prop where
  fits : P223.Fits (quantum σ n) (caller σ n).node.domain
  reads : (quantum σ n).Pulls 0 (caller σ n).node.field (unitScalar K13.depth (K13.alone σ).1 0 n)
  node : ∀ j, P231.GoodNode ((caller σ n).node.mean * S10.heightGap) (P1860.markedAt σ n j) (unitScalar K13.depth (K13.alone σ).1 0 n)
  good : ∀ j, P230.Good (P1860.markedAt σ n j) (P231.gm ((caller σ n).node.mean * S10.heightGap) (P1860.markedAt σ n j) (unitScalar K13.depth (K13.alone σ).1 0 n))
  nice : ∀ j, P1860.NiceRun (branchOf σ n j)

namespace Mate
variable {ha : a ≠ 0} {σ' : Slice} {n n' : ℕ}

theorem node (M : Mate t z ha σ σ' n n') (R : Runs σ n) (j : ℕ) :
    P231.GoodNode ((caller σ' n').node.mean * S10.heightGap) (P1860.markedAt σ' n' j) (unitScalar K13.depth (K13.alone σ').1 0 n') := by
  rw [M.scalar R.fits R.reads, M.twin.mean, M.marked]
  exact node_shift (R.node j) (R.good j) rfl rfl rfl

/-- **The branches**: the same, with lengths and times divided by t. -/
theorem run (M : Mate t z ha σ σ' n n') (R : Runs σ n) (j : ℕ) : RunScaled (fac (-Real.log t)) (branchOf σ n j) (branchOf σ' n' j) := by
  have e : branchOf σ' n' j = S44.branchInField (P1860.markedAt σ' n' j) ((caller σ' n').node.mean * S10.heightGap) (unitScalar K13.depth (K13.alone σ').1 0 n') := rfl
  rw [e, M.scalar R.fits R.reads, M.twin.mean, M.marked]
  exact run_of (R.good j) ⟨rfl, rfl, rfl⟩

theorem valid (M : Mate t z ha σ σ' n n') (hr : σ'.1.2.1 = (baseField t z a σ).1) (h : ValidQuantumChart K13.depth (K13.alone σ).1 0 n) : ValidQuantumChart K13.depth (K13.alone σ').1 0 n' := by
  obtain ⟨f1, f2⟩ := M.fits (P1864.fits_of h)
  refine ⟨f1, f2, ?_⟩
  have h3 : (quantum σ n).Pulls (MoT.Q 2) σ.1.2.1 (S05.unitField 2 (quantum σ n).disk) := by rw [P231.Q_two]; exact h.2.2
  have p := P1897.mvC_pulls z ha (resc (-Real.log t) (quantum σ n).disk) (P1864.fits_of h) 2 (-Real.log t) h3
  rw [← P230.unitField_resc, P231.Q_two, ← M.chart, ← M.disk] at p
  have e : σ'.1.2.1 = shift (MoT.S03F1.comp ⊤ (af z a) σ.1.2.1) (2 * Real.log ‖a‖ + -Real.log t) := by
    rw [hr]
    show shift (shift (MoT.S03F1.comp ⊤ (af z a) σ.1.2.1) (2 * Real.log ‖a‖ + 0)) (-Real.log t) = _
    rw [P130.shift_shift, add_zero]
  show (quantum σ' n').Pulls 2 σ'.1.2.1 (S05.unitField 2 (quantum σ' n').disk)
  rw [e]; exact p
end Mate

end CriticalFK.P2055
