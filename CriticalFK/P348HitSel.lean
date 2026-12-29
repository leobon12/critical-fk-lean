import CriticalFK.P348UnitC
import CriticalFK.P348Sel
import CriticalFK.P348Direct

/-! P348: a level which is met well gives a selected code. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P348
open MoT.S03S2 S10 S15

/-- The local pair read in the big disk around a code. -/
def locO (U : Window) (g : ShellGeometry) {Rb : ℝ} (s : Om Rb) (c : GridCode) : LocalPair U :=
  (shift (MoT.S03F1.comp U (aff (gridShell g c).center (gridShell g c).radius) s.1.1)
      (2 * Real.log (gridShell g c).radius + labelHeight g.displacement (gridShell g c).label),
    reduceField commonPeriod (MoT.S03F1.comp U (aff (gridShell g c).center (gridShell g c).radius) s.1.2))

/-- Success in the big disk. -/
def sucO {U : Window} {V : Type*} (t : ShellTests U V) (g : ShellGeometry) {Rb : ℝ} (s : Om Rb) (c : GridCode) : Prop :=
  ∀ j < t.catalogue.count (locO U g s c), t.draw (gridShell g c).label j (locO U g s c) (s.2 c j) ∈ t.event (gridShell g c).label

/-- Circle readings of the big disk. -/
def qO {Rb : ℝ} (s : Om Rb) (z : ℂ) (r : ℝ) : ℝ := quantumCircle s.1.1 z r

/-- The chain is the one of the geometry g around the place. -/
structure Link (g : ShellGeometry) {e : Env} (c : Cl e) {V : Type*} (C : Ch e V) : Prop where
  hg : g.Valid
  M : c.M = g.base ^ c.k0
  kk : ∀ j, c.kk j = (ci g.gridMesh c.M c.z.re j, ci g.gridMesh c.M c.z.im j)
  vc : ∀ j, C.vc j = (cpt g.gridMesh c.M c.z j - c.z) / rr c.M j
  Vs : ∀ j n, ‖lat g.gridMesh c.M j n - c.z‖ ≤ 3 * g.enlargement * rr c.M j → (lat g.gridMesh c.M j n - c.z) / rr c.M j ∈ C.Vs j
  C0 : C.P.C0 = 1
  τ : ∀ i, C.τ i = labelHeight g.displacement i
  Ro : e.Ro = g.outerCircle
  Bκ : e.B ≤ e.κ

variable {g : ShellGeometry} {e : Env} {c : Cl e} {V : Type*} [MeasurableSpace V] {C : Ch e V} {M' : ℝ → ℝ} {mm : ℝ} {δ : ℝ≥0∞}

namespace Link

theorem mesh (K : Link g c C) : 0 < g.gridMesh ∧ g.gridMesh ≤ g.enlargement ∧ 0 < g.enlargement := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, -⟩ := K.hg
  exact ⟨h5, by linarith, by linarith⟩

/-- Readings at the lattice points near the place. -/
theorem circ (K : Link g c C) (O : C.Ok M' mm δ) {s : Om c.Rb} (F : c.Fine C s) (j : ℕ) (n : ℤ × ℤ)
    (hn : ‖lat g.gridMesh c.M j n - c.z‖ ≤ 3 * g.enlargement * rr c.M j) :
    |-(quantumCircle s.1.1 (lat g.gridMesh c.M j n) (rr c.M j * e.Ro) + 2 * Real.log (rr c.M j)) - (c.q C s j).1.x| ≤
      C.P.e (c.q C s j).1 (C.Ys (c.zn s) j) := by
  have h := F.circ O K.Bκ j (K.Vs j n hn)
  rw [aff_inv (rr_pos c.hM2 j)] at h
  unfold Par.e; rw [K.C0, one_mul]; exact h

theorem near_cpt (K : Link g c C) (j : ℕ) : ‖lat g.gridMesh c.M j (c.kk j) - c.z‖ ≤ 3 * g.enlargement * rr c.M j := by
  rw [K.kk j]
  refine (cpt_near K.mesh.1 c.hM2 c.z j).trans (mul_le_mul_of_nonneg_right (by linarith [K.mesh.2.1, K.mesh.2.2]) (rr_pos c.hM2 j).le)

/-- The reading of the code of generation j is close to the walk. -/
theorem circ0 (K : Link g c C) (O : C.Ok M' mm δ) {s : Om c.Rb} (F : c.Fine C s) (j : ℕ) :
    |-(quantumCircle s.1.1 (lat g.gridMesh c.M j (c.kk j)) (rr c.M j * e.Ro) + 2 * Real.log (rr c.M j)) - (c.q C s j).1.x| ≤
      C.P.e (c.q C s j).1 (C.Ys (c.zn s) j) := K.circ O F j _ (K.near_cpt j)

omit [MeasurableSpace V] in
theorem seed_eq (s : Om c.Rb) (j : ℕ) (i : ℤ) : (c.zn s j).2 i = s.2 (cd c.k0 j (c.kk j) i) := by
  have h : ∀ (j n : ℕ) (x : e.Sp), (e.tl^[j] x).2 n = x.2 (n + j) := by
    intro j
    induction j with
    | zero => intro n x; rfl
    | succ j ih => intro n x; rw [Function.iterate_succ_apply', show n + (j + 1) = (n + 1) + j by omega, ← ih]; rfl
  change (c.Xj j s).2 0 i = _
  unfold Cl.Xj; rw [h, zero_add]; rfl

theorem shell (K : Link g c C) (j : ℕ) (i : ℤ) : gridShell g (cd c.k0 j (c.kk j) i) =
    ⟨lat g.gridMesh c.M j (c.kk j), rr c.M j, i, c.k0 * j⟩ := by rw [cd_shell, K.M]

/-- The trial at scale j is the one of the code. -/
theorem trial (K : Link g c C) (O : C.Ok M' mm δ) {s : Om c.Rb} (F : c.Fine C s) (j : ℕ) {i : ℤ} (hi : i ∈ C.G)
    (h : ¬ C.fails j i (c.q C s j).2 (c.zn s j)) : sucO C.t g s (cd c.k0 j (c.kk j) i) := by
  have e1 : C.read j i (c.q C s j).2 (c.zn s j).1 = locO C.U g s (cd c.k0 j (c.kk j) i) := by
    rw [F.read O j i, K.vc j, aff_inv (rr_pos c.hM2 j), K.τ]
    unfold locO
    rw [K.shell]
    simp only [cpt, K.kk j]
  intro k hk
  by_contra hf
  refine h ⟨hi, k, ?_, ?_⟩
  · change k < C.t.catalogue.count (C.read j i (c.q C s j).2 (c.zn s j).1)
    rw [e1]; exact hk
  · change C.t.draw i k (C.read j i (c.q C s j).2 (c.zn s j).1) ((c.zn s j).2 i k) ∉ C.t.event i
    rw [e1, seed_eq]
    rw [K.shell] at hf; exact hf

/-- **A level which is met well gives a selected code.** -/
theorem hit_sel (K : Link g c C) (O : C.Ok M' mm δ) {s : Om c.Rb} (F : c.Fine C s) {k l J : ℕ} {R Rc ρ : ℝ} (hl : C.lab l ∈ C.G) (hkJ : k ≤ J)
    (hbox : ∀ j, c.kk j ∈ box R g.gridMesh c.M j) (hRc : ∀ j < k, ‖lat g.gridMesh c.M j (c.kk j)‖ ≤ Rc + g.gridMesh * rr c.M j)
    (hρ : ∀ j < k, |(C.P.path (c.q0 s.1).1 (fun j => Ch.ξ (c.zn s j)) (C.Ys (c.zn s)) j).x - C.P.u l| ≤ C.P.w / 8 →
      C.P.e (C.P.path (c.q0 s.1).1 (fun j => Ch.ξ (c.zn s j)) (C.Ys (c.zn s)) j) (C.Ys (c.zn s) j) ≤ C.P.w / 8 → rr c.M j ≤ ρ)
    (h : C.P.Hit (c.q0 s.1).1 (fun j => Ch.ξ (c.zn s j)) (C.Ys (c.zn s)) (fun j => C.φ j (c.q C s j) (c.zn s j)) k l) :
    ∃ j < k, cd c.k0 j (c.kk j) (C.lab l) ∈ sel g c.k0 C.P.L (C.P.w / 4) (cand g c.k0 J R Rc ρ C.G) (qO s) (sucO C.t g s) := by
  obtain ⟨j, hj, h1, h2, h3, h4, h5⟩ := h
  have hp : ∀ j, C.P.path (c.q0 s.1).1 (fun j => Ch.ξ (c.zn s j)) (C.Ys (c.zn s)) j = (c.q C s j).1 := fun j => (Ch.orb_fst C _ _ j).symm
  have hr := hρ j hj h2 h3
  simp only [hp] at h1 h2 h3 h5
  have hlab := O.lab l
  rw [K.τ] at hlab
  have hu2 := K.M ▸ hbox
  have al : ∀ j' n, |-(quantumCircle s.1.1 (lat g.gridMesh c.M j' n) (rr c.M j' * e.Ro) + 2 * Real.log (rr c.M j')) - C.P.u l| ≤ C.P.w / 4 ↔
      Aligned g (qO s) (C.P.w / 4) ⟨lat g.gridMesh c.M j' n, rr c.M j', C.lab l, c.k0 * j'⟩ := fun j' n => by
    unfold Aligned qO
    simp only [hlab, rr_pos c.hM2 j', true_and]
    rw [← K.Ro, mul_comm e.Ro, ← abs_neg]
    ring_nf
  refine ⟨j, hj, Finset.mem_filter.2 ⟨mem_cand.2 ⟨j, by omega, c.kk j, hu2 j, C.lab l, hl, rfl, by rw [← K.M]; exact hr, by rw [← K.M]; exact hRc j hj⟩, ?_, ?_, ?_⟩⟩
  · rw [K.shell, ← al]
    have := K.circ0 O F j
    rw [abs_le] at this h2 ⊢
    constructor <;> linarith [this.1, this.2, h2.1, h2.2]
  · refine K.trial O F j hl fun hf => h4 ?_
    change C.fails j (C.lab ((c.q C s j).1.l - 1)) (c.q C s j).2 (c.zn s j)
    rw [h1, Nat.add_sub_cancel]; exact hf
  · intro c' hc' hlc hlev hal ⟨y, hy1, hy2⟩
    obtain ⟨j', -, n', -, i', -, rfl, -, -⟩ := mem_cand.1 hc'
    have hi : i' = C.lab l := by rw [cd_shell, cd_shell] at hlc; exact hlc
    subst hi
    have hlt : j' + C.P.L < j := by
      have : c.k0 * j' + c.k0 * C.P.L < c.k0 * j := hlev
      rw [← mul_add] at this; exact Nat.lt_of_mul_lt_mul_left this
    have e1 : gridShell g (cd c.k0 j' n' (C.lab l)) = ⟨lat g.gridMesh c.M j' n', rr c.M j', C.lab l, c.k0 * j'⟩ := by rw [cd_shell, K.M]
    rw [e1] at hal hy1
    rw [K.shell] at hy2
    have hy1' : dist y (lat g.gridMesh c.M j' n') < g.enlargement * rr c.M j' := hy1
    have hy2' : dist y (lat g.gridMesh c.M j (c.kk j)) < g.enlargement * rr c.M j := hy2
    have hrj : rr c.M j ≤ rr c.M j' := rr_anti c.hM2 (by omega)
    have h6 : ‖lat g.gridMesh c.M j (c.kk j) - c.z‖ ≤ g.gridMesh * rr c.M j := by rw [K.kk j]; exact cpt_near K.mesh.1 c.hM2 c.z j
    have h7 : ‖lat g.gridMesh c.M j' n' - c.z‖ ≤ 3 * g.enlargement * rr c.M j' := by
      rw [← dist_eq_norm] at h6 ⊢
      have t1 := dist_triangle4 (lat g.gridMesh c.M j' n') y (lat g.gridMesh c.M j (c.kk j)) c.z
      rw [dist_comm] at hy1'
      have b1 : g.enlargement * rr c.M j ≤ g.enlargement * rr c.M j' := mul_le_mul_of_nonneg_left hrj K.mesh.2.2.le
      have b2 : g.gridMesh * rr c.M j ≤ g.enlargement * rr c.M j' := mul_le_mul K.mesh.2.1 hrj (rr_pos c.hM2 j).le K.mesh.2.2.le
      linarith
    have h8 := K.circ O F j' n' h7
    have h9 := (al j' n').2 hal
    have h10 := h5 j' hlt
    rw [abs_le] at h8 h9
    linarith [h8.1, h8.2, h9.1, h9.2]

end Link
end CriticalFK.P348
