import CriticalFK.P2085Twin
import CriticalFK.P1990Rel
import CriticalFK.P1897Callers
import CriticalFK.K13Roots
import CriticalFK.P1998Special

/-! P2085, part 3: **two bases with one signed field and one central wall**, seen through w ↦ z + a w. `Ok` = what holds for almost every base. The callers of a pair of mates, and the two blue roots, are the
same domain through the similarity (`dom_mates`, `dom_roots`). For the roots: the central wall of y is the wall of the moved field with the moved trace, so it has the moved left side and the same level; the
mean of a side is level ± 1, and only one of the two is a multiple of 4. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2085
open S10 S11 P1990 P701 P1622 P1998 K13 P1018
open P1897 (bk af Mate mate_window baseMean_eq)

/-- What is used of one surface. -/
structure Ok (z a : ℂ) (ha : a ≠ 0) (e : Stand) : Prop where
  real : e.2.2.1 = e.1.1
  charts : ∀ n, Met (withBase e.2) n → ValidQuantumChart depth (K13.alone (withBase e.2)).1 0 n
  disks : ∀ n, Met (withBase e.2) n → P223.GoodDisk (quantum (withBase e.2) n).disk
  central : ∃ R, comparisonWalls e.2.1 e.2.2.2.1 = some R ∧ WallParity false R
  root : IsRoot (withBase e.2) true (rootOf e.2)
  nice : P209.Nice e.2.1
  move : SameSystem (mapSystem (P1917.aff z a ha).symm (walls false e.2.1)) (walls false (P1915.pull z a e.2.1))

variable {z a : ℂ} {ha : a ≠ 0} {e e' : Stand}

theorem Ok.fits (h : Ok z a ha e) {n : ℕ} (hn : Met (withBase e.2) n) : P223.Fits (quantum (withBase e.2) n) (K13.caller (withBase e.2) n).node.domain :=
  P231.fits_slot (h.charts n hn)

theorem met_base (J : AuxiliaryField) (r : ℕ) (L L' : PlaneField) (Q Q' : ℕ → QuantumChart) (k : ℕ) :
    Met (withBase (J,L,r,Q)) k ↔ Met (withBase (J,L',r,Q')) k := Iff.rfl

theorem caller_base (J : AuxiliaryField) (r : ℕ) (L L' : PlaneField) (Q Q' : ℕ → QuantumChart) (k : ℕ) :
    K13.caller (withBase (J,L,r,Q)) k = K13.caller (withBase (J,L',r,Q')) k := rfl

theorem bk_one (D : Window) : bk 0 1 D = D := by
  refine TopologicalSpace.Opens.ext (Set.ext fun w => ?_)
  show af 0 1 w ∈ (D : Set ℂ) ↔ w ∈ (D : Set ℂ)
  rw [show af 0 1 w = w by unfold af; ring]

/-- **Mates are one domain.** -/
theorem dom_mates (h : Ok z a ha e) (h' : Ok z a ha e') (hp : P1990.Paired z a e.2 e'.2) {k k' : ℕ} (hm : Mates z a e.2 e'.2 k k') :
    Met (withBase e'.2) k' ∧ (K13.caller (withBase e'.2) k').node.domain = bk z a (K13.caller (withBase e.2) k).node.domain := by
  obtain ⟨h1, h2⟩ := hm
  by_cases h0 : z = 0 ∧ a = 1
  · unfold Partner at h2
    rw [ite_eq_left h0] at h2
    have r := hp.root
    rw [ite_eq_left h0] at r
    have f := hp.field
    obtain ⟨rfl, rfl⟩ := h0
    rw [zoom_id] at f
    subst h2
    obtain ⟨F, J, L, n, Q⟩ := e
    obtain ⟨F', J', L', n', Q'⟩ := e'
    obtain rfl : J' = J := f
    obtain rfl : n' = n := r
    exact ⟨(met_base _ _ _ _ _ _ _).1 h1, by rw [bk_one]; exact congrArg (fun C : UnroutedCaller => C.node.domain) (caller_base _ _ _ _ _ _ _)⟩
  · unfold Partner at h2
    rw [ite_eq_right h0] at h2
    obtain ⟨b, -, n2⟩ := h2
    have m' : Met (withBase e'.2) k' := n2.1.1
    refine ⟨m', TopologicalSpace.Opens.ext (Set.ext fun w => ?_)⟩
    have r : (quantum (withBase e'.2) k').embed '' IGBlueprint.D = affineSphere z a ⁻¹' ((quantum (withBase e.2) k).embed '' IGBlueprint.D) := n2.1.2.2
    have i1 := (h'.fits m').mem_iff (z := w)
    have i2 := (h.fits h1).mem_iff (z := af z a w)
    rw [r] at i1
    exact i1.symm.trans i2

/-- The blue root is a side of the central wall. -/
theorem root_node {e : Base} {n : ℕ} {b : Bool} (h : IsRoot (withBase e) b n) {R : S10.Wall} (hR : comparisonWalls e.1 e.2.2.1 = some R) :
    ∃ s, (K13.caller (withBase e) n).node.domain = sideWindow R s ∧ (K13.caller (withBase e) n).node.mean = baseMean R s := by
  obtain ⟨-, h2, h3, -⟩ := h
  have e1 : K13.caller (withBase e) n = callerFrom depth e.1 e.2.2.1 (callerIndex n).1 (if (callerIndex n).2.1 then Side.left else Side.right) (callerIndex n).2.2 := rfl
  rw [kind_zero h2, h3] at e1
  have e2 := (congrArg UnroutedCaller.node e1).trans (P231.caller_node hR)
  exact ⟨_, by rw [e2]; rfl, by rw [e2]; rfl⟩

/-- **The central walls are mates, of one level.** -/
theorem wall_mate (h : Ok z a ha e) (h' : Ok z a ha e') (hp : P1990.Paired z a e.2 e'.2) {R R' : S10.Wall}
    (hR : comparisonWalls e.2.1 e.2.2.2.1 = some R) (pR : WallParity false R) (hR' : comparisonWalls e'.2.1 e'.2.2.2.1 = some R') (pR' : WallParity false R') :
    Mate (P1917.aff z a ha) R R' ∧ R'.level = R.level ∧ R.Valid ∧ R'.Valid := by
  have hJ : e'.2.1 = P1915.pull z a e.2.1 := hp.field
  have o : Occurs (walls false e.2.1) R := ⟨_, (P223.comparison_parity h.nice.valid hR pR).1⟩
  have o' : Occurs (walls false e'.2.1) R' := ⟨_, (P223.comparison_parity h'.nice.valid hR' pR').1⟩
  have v := ((h.nice.valid false).1 R o).1
  have v' := ((h'.nice.valid false).1 R' o').1
  have t : R'.loop.trace = affineSphere z a ⁻¹' R.loop.trace := by
    have r := hp.root
    by_cases h0 : z = 0 ∧ a = 1
    · rw [ite_eq_left h0] at r
      obtain ⟨rfl, rfl⟩ := h0
      have f := hp.field
      rw [zoom_id] at f
      have f' : e'.2.1 = e.2.1 := f
      rw [f', r, hR] at hR'
      rw [Option.some.inj hR', affine_id]; rfl
    · rw [ite_eq_right h0] at r
      unfold wallTrace at r
      rw [hR, hR'] at r; exact r
  obtain ⟨V, hV, s⟩ := h.move.1 _ (P1064.occurs_mapSystem o)
  rw [← hJ] at hV
  have pre : ∀ A : Set Sph, affineSphere z a ⁻¹' A = (P1917.aff z a ha).symm '' A := fun A => by
    rw [aff_same ha]; exact ((P1917.aff z a ha).symm.image_eq_preimage_symm A).symm
  have tV : R'.loop.trace = V.loop.trace := by
    rw [t, ← s.1, pre]; exact (P38.loop_map_trace (P1917.aff z a ha).symm R.loop).symm
  have hRV : R' = V := P208.occurs_eq_of_loop_eq (h'.nice.valid false) o' hV
    (P209.loop_eq_of_trace_eq v'.1 ((h'.nice.valid false).1 V hV).1.1 tV)
  subst hRV
  have l : R'.left = (P1917.aff z a ha).symm '' R.left := by rw [← s.2.1]; exact P204.wallImage_left (P1917.aff z a ha).symm v
  refine ⟨⟨?_, ?_⟩, s.2.2.symm, v, v'⟩
  · rw [t, pre, image_image]; simp
  · rw [l, image_image]; simp

/-- **The blue roots are one domain.** -/
theorem dom_roots (h : Ok z a ha e) (h' : Ok z a ha e') (hp : P1990.Paired z a e.2 e'.2) :
    (K13.caller (withBase e'.2) (rootOf e'.2)).node.domain = bk z a (K13.caller (withBase e.2) (rootOf e.2)).node.domain := by
  obtain ⟨R, hR, pR⟩ := h.central
  obtain ⟨R', hR', pR'⟩ := h'.central
  obtain ⟨m, l, v, v'⟩ := wall_mate h h' hp hR pR hR' pR'
  obtain ⟨s, d1, d2⟩ := root_node h.root hR
  obtain ⟨s', d1', d2'⟩ := root_node h'.root hR'
  obtain ⟨k, hk⟩ := h.root.2.2.2.2 rfl
  obtain ⟨k', hk'⟩ := h'.root.2.2.2.2 rfl
  rw [d2, baseMean_eq] at hk
  rw [d2', baseMean_eq, l] at hk'
  have hs : s' = s := by
    cases s <;> cases s' <;> first
      | rfl
      | (exfalso; simp only [Side.sign] at hk hk'
         have i1 : R.level + -1 = 4 * k := by exact_mod_cast hk
         have i2 : R.level + 1 = 4 * k' := by exact_mod_cast hk'
         omega)
      | (exfalso; simp only [Side.sign] at hk hk'
         have i1 : R.level + 1 = 4 * k := by exact_mod_cast hk
         have i2 : R.level + -1 = 4 * k' := by exact_mod_cast hk'
         omega)
  rw [d1', d1, hs, mate_window ha m v v' s]

end CriticalFK.P2085
