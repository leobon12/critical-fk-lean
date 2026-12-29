import CriticalFK.P105Disk
import CriticalFK.P106Atoms

/-! P105: the cuts of a branch and of the branch in a new scale are in bijection. -/
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint hiding H cayley
open scoped ENNReal NNReal
namespace CriticalFK.P105
open CriticalFK.S05
open QuantumZipper (H fwdMap fwdMapInv fwdHull)
open P106 (Gen drv Vd ct d0 Ps SL Fine Uq)
open S04 (DiskAut autMap cayley uncayley)

variable {c : ℝ≥0} {g g' : Geometry}

theorem ct_bt (hg : Gen g) {q : ℂ} (hq : q ∈ IGBlueprint.D) : ct q g = bt 0 g q := by
  unfold ct bt; rw [← P106.BT_eq hg hq]; rfl

theorem vd_iff (hg : Gen g) (n : ℕ) : Vd n g ↔ IsCut 0 g (rationalPoint n) ∧ n = firstProbe (bornRegion d0 g (rationalPoint n)) := by
  rw [P106.Vd_iff hg]
  exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨⟨a, b, c, e⟩, d⟩, fun ⟨⟨a, b, c, e⟩, d⟩ => ⟨a, b, c, d, e⟩⟩

/-- The first probe of a region. -/
theorem vd_first (hg : Gen g) {q : ℂ} (k : IsCut 0 g q) (ho : IsOpen (bornRegion d0 g q)) :
    ∃ n, Vd n g ∧ rationalPoint n ∈ bornRegion d0 g q := by
  classical
  obtain ⟨m, hm⟩ := P112.exists_probe ho ⟨q, k.mem⟩
  have hx : ∃ n, rationalPoint n ∈ bornRegion d0 g q := ⟨m, hm⟩
  have h1 := Nat.find_spec hx
  refine ⟨Nat.find hx, (vd_iff hg _).2 ⟨k.other hg h1, ?_⟩, h1⟩
  rw [show bornRegion d0 g (rationalPoint (Nat.find hx)) = bornRegion d0 g q from k.born_eq hg h1]
  exact (P106.probe_iff h1).2 fun i hi => Nat.find_min hx hi

theorem born_open (hg : Gen g) {q : ℂ} (k : IsCut 0 g q) : IsOpen (bornRegion d0 g q) := by
  refine P112.comp_open (IsCompact.isClosed ?_) k.comp
  exact isCompact_Icc.image (P103.parentTrace_continuous _ hg.tame)

namespace Two
variable (T : Two c g g')
include T

theorem aut_disk {q : ℂ} (hq : q ∈ IGBlueprint.D) : autMap T.aut q ∈ IGBlueprint.D :=
  mem_ball_zero_iff.2 (P88.autMap_lt _ (mem_ball_zero_iff.1 hq))

theorem aut_inj {q r : ℂ} (hq : q ∈ IGBlueprint.D) (hr : r ∈ IGBlueprint.D) (e : autMap T.aut q = autMap T.aut r) : q = r :=
  P88.aut_inj _ (mem_ball_zero_iff.1 hq).le (mem_ball_zero_iff.1 hr).le e

theorem mem_born {q r : ℂ} (hq : q ∈ IGBlueprint.D) (hr : r ∈ IGBlueprint.D) :
    autMap T.aut r ∈ bornRegion d0 g (autMap T.aut q) ↔ r ∈ bornRegion d0 g' q := by
  have e := T.born 0 0 hq
  rw [show bornRegion d0 g (autMap T.aut q) = _ from e.symm]
  refine ⟨?_, mem_image_of_mem _⟩
  rintro ⟨x, hx, k⟩
  exact T.aut_inj ((connectedComponentIn_subset _ _ hx).1) hr k ▸ hx

theorem cut {q : ℂ} (hq : q ∈ IGBlueprint.D) : IsCut 0 g (autMap T.aut q) ↔ IsCut 0 g' q := by
  have h1 := T.birth_nn 0 0 hq
  constructor
  · intro k
    refine ⟨hq, (T.birth_top 0 0 hq).1 k.fin, (T.mem_born hq hq).1 k.mem, fun e => k.late T.hg k.mem ?_⟩
    show autMap T.aut q ∈ targetComponent (fieldParent 0) g (birthTime (fieldParent 0) g (autMap T.aut q)).toNNReal
    rw [h1, T.mem_target 0 0 _ hq, ← e]
    exact (T.mem_born hq hq).1 k.mem
  · intro k
    refine ⟨T.aut_disk hq, (T.birth_top 0 0 hq).2 k.fin, (T.mem_born hq hq).2 k.mem, fun e => k.late T.hg' k.mem ?_⟩
    have h2 : autMap T.aut q ∈ bornRegion (fieldParent 0) g (autMap T.aut q) := (T.mem_born hq hq).2 k.mem
    rw [e, h1, T.mem_target 0 0 _ hq] at h2
    exact h2

theorem bt_eq {q : ℂ} (hq : q ∈ IGBlueprint.D) : bt 0 g (autMap T.aut q) = c * bt 0 g' q := T.birth_nn 0 0 hq

omit T in
/-- The cut with probe `n'` of the new run is the cut with probe `n` of the old run. -/
def Mt (T : Two c g g') (n' n : ℕ) : Prop :=
  Vd n' g' ∧ Vd n g ∧ rationalPoint n ∈ bornRegion d0 g (autMap T.aut (rationalPoint n'))

theorem left {n' : ℕ} (hv : Vd n' g') : ∃ n, Mt T n' n := by
  have k := ((vd_iff T.hg' _).1 hv).1
  have k2 := (T.cut k.disk).2 k
  obtain ⟨n, h1, h2⟩ := vd_first T.hg k2 (born_open T.hg k2)
  exact ⟨n, hv, h1, h2⟩

theorem right {n : ℕ} (hv : Vd n g) : ∃ n', Mt T n' n := by
  have k := ((vd_iff T.hg _).1 hv).1
  have hD : autMap (P88.autI T.aut) (rationalPoint n) ∈ IGBlueprint.D :=
    mem_ball_zero_iff.2 (P88.autMap_lt _ (mem_ball_zero_iff.1 k.disk))
  have e : autMap T.aut (autMap (P88.autI T.aut) (rationalPoint n)) = rationalPoint n :=
    P88.autMap_autI _ (mem_ball_zero_iff.1 k.disk).le
  rw [← e] at k
  have k2 := (T.cut hD).1 k
  obtain ⟨n', h1, h2⟩ := vd_first T.hg' k2 (born_open T.hg' k2)
  refine ⟨n', h1, hv, ?_⟩
  have h3 := (T.mem_born hD (k2.sub_disk h2)).2 h2
  have h4 : bornRegion d0 g (autMap T.aut (rationalPoint n')) = bornRegion d0 g _ := k.born_eq T.hg h3
  rw [h4]
  have h5 := k.mem
  rw [e] at h5 ⊢
  exact h5

end Two

namespace Two.Mt
variable {T : Two c g g'} {n' n m' m : ℕ} (M : Two.Mt T n' n)
include M

theorem k' : IsCut 0 g' (rationalPoint n') := ((vd_iff T.hg' _).1 M.1).1
theorem k : IsCut 0 g (rationalPoint n) := ((vd_iff T.hg _).1 M.2.1).1
theorem ka : IsCut 0 g (autMap T.aut (rationalPoint n')) := (T.cut M.k'.disk).2 M.k'

theorem born_eq : bornRegion d0 g (rationalPoint n) = bornRegion d0 g (autMap T.aut (rationalPoint n')) := M.ka.born_eq T.hg M.2.2

theorem inj_right (M2 : Two.Mt T n' m) : n = m := by
  rw [((vd_iff T.hg _).1 M.2.1).2, ((vd_iff T.hg _).1 M2.2.1).2, M.born_eq, M2.born_eq]

theorem inj_left (M2 : Two.Mt T m' n) : n' = m' := by
  have h1 : autMap T.aut (rationalPoint m') ∈ bornRegion d0 g (autMap T.aut (rationalPoint n')) := by
    rw [← M.born_eq, M2.born_eq]; exact M2.ka.mem
  have h2 := M.k'.born_eq T.hg' ((T.mem_born M.k'.disk M2.k'.disk).1 h1)
  rw [((vd_iff T.hg' _).1 M.1).2, ((vd_iff T.hg' _).1 M2.1).2]
  exact congrArg firstProbe h2.symm

theorem time : ct (rationalPoint n) g = c * ct (rationalPoint n') g' := by
  rw [ct_bt T.hg M.k.disk, ct_bt T.hg' M.k'.disk, ← T.bt_eq M.k'.disk]
  exact M.ka.bt_eq T.hg M.2.2

theorem pos : Ps n g ↔ Ps n' g' := by
  unfold P106.Ps
  rw [M.time]
  constructor
  · rintro ⟨i, a, b, h, e⟩
    have hb : c * (c⁻¹ * a) = a := mul_inv_cancel_left₀ T.ne a
    obtain ⟨j, hj⟩ := (T.sc.exc (c⁻¹ * a) (ct (rationalPoint n') g')).2 ⟨i, by rw [hb, h, e]⟩
    exact ⟨j, _, _, hj, rfl⟩
  · rintro ⟨i, a, b, h, rfl⟩
    obtain ⟨j, hj⟩ := (T.sc.exc a _).1 ⟨i, h⟩
    exact ⟨j, _, _, hj, rfl⟩

end Two.Mt

/-- The side of a cut, in the old and in the new scale. -/
theorem Two.side (T : Two c g g') (hU : Uq g) {q : ℂ} (k : IsCut 0 g' q) :
    birthSide d0 g (autMap T.aut q) = birthSide d0 g' q := by
  classical
  have hq := k.disk
  have hs := k.pos T.hg'
  have ec : c * bt 0 g' q = bt 0 g (autMap T.aut q) := (T.bt_eq hq).symm
  show birthSide (fieldParent 0) g _ = birthSide (fieldParent 0) g' q
  rw [P105.side_eq 0 g (T.aut_disk hq), P105.side_eq 0 g' hq, ← ec]
  set s := bt 0 g' q
  have hu : uncayley (autMap T.aut q) = (√(c : ℝ) : ℂ) * uncayley q := by
    obtain ⟨w, hw, rfl⟩ := mem_ball_im hq
    have hw0 : 0 ≤ w.im := (show 0 < w.im from hw).le
    rw [T.aut_cayley hw0, uncayley_cayley' hw0, uncayley_cayley' (T.im_pos hw0)]
  have hcp : 0 < c * s := mul_pos (pos_iff_ne_zero.2 T.ne) hs
  by_cases h1 : ∃ n a, g.excursion n = some (a, c * s)
  · have h2 : ∃ n a, g'.excursion n = some (a, s) := by
      obtain ⟨n, a, h⟩ := h1
      obtain ⟨j, hj⟩ := (T.sc.exc (c⁻¹ * a) s).2 ⟨n, by rw [mul_inv_cancel_left₀ T.ne]; exact h⟩
      exact ⟨j, _, hj⟩
    rw [dite_eq_left h1, dite_eq_left h2, decide_eq_decide]
    have a1 := S05.startOf_spec g h1
    have a2 := S05.startOf_spec g' h2
    set a := S05.startOf g h1
    set a' := S05.startOf g' h2
    obtain ⟨j, hj⟩ := (T.sc.exc a' s).1 ⟨_, a2⟩
    have e1 := P106.exc_iff.1 a1
    have e2 := P106.exc_iff.1 hj
    have e3 : a = c * a' := by
      have := hU _ _ e1.1 e2.1 (by rw [e1.2.2]; exact hcp) (by rw [e1.2.2, e2.2.2])
      rw [e1.2.1, e2.2.1] at this; exact this
    have e4 : (a + c * s) / 2 = c * ((a' + s) / 2) := by rw [e3, ← mul_add, mul_div_assoc]
    rw [e4, T.sc.driver, T.sc.force, ← mul_sub]
    have := inv_pos.2 T.a_pos
    constructor
    · intro h; exact mul_neg_of_pos_of_neg this h
    · intro h; exact (pos_iff_neg_of_mul_neg h).1 this
  · have h2 : ¬ ∃ n a, g'.excursion n = some (a, s) := fun ⟨n, a, h⟩ => by
      obtain ⟨j, hj⟩ := (T.sc.exc a s).1 ⟨n, h⟩
      exact h1 ⟨j, _, hj⟩
    rw [dite_eq_right h1, dite_eq_right h2, decide_eq_decide, hu]
    have hc : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 T.ne)
    have hsc : ∀ u : ℝ, 0 ≤ u → ((fwdMap (drv g) (c * u) ((√(c : ℝ) : ℂ) * uncayley q)).re < 0 ↔ (fwdMap (drv g') u (uncayley q)).re < 0) := fun u hu => by
      have h3 := QuantumZipper.B3d.fwdMap_scale_of (drv g) T.a_pos hu (uncayley q)
      rw [← T.drv_eq, Two.sq] at h3
      rw [h3, Complex.div_ofReal_re]
      rw [div_lt_iff₀ T.a_pos, zero_mul]
    have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs
    rw [NNReal.coe_mul]
    constructor
    · intro h
      obtain ⟨l, hl, hl'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (mul_pos hc hs')).1 h
      refine mem_of_superset (Ioo_mem_nhdsLT (show max 0 (l / c) < (s : ℝ) from max_lt hs' ((div_lt_iff₀' hc).2 hl))) fun u hu => ?_
      have hu0 : 0 ≤ u := (le_max_left _ _).trans hu.1.le
      exact (hsc u hu0).1 (hl' ⟨(div_lt_iff₀' hc).1 ((le_max_right _ _).trans_lt hu.1), mul_lt_mul_of_pos_left hu.2 hc⟩)
    · intro h
      obtain ⟨l, hl, hl'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hs').1 h
      refine mem_of_superset (Ioo_mem_nhdsLT (mul_lt_mul_of_pos_left (show max 0 l < (s : ℝ) from max_lt hs' hl) hc)) fun v hv => ?_
      have hv1 : max 0 l < v / c := (lt_div_iff₀' hc).2 hv.1
      have hv2 : v / c < s := (div_lt_iff₀' hc).2 hv.2
      have := (hsc (v / c) ((le_max_left _ _).trans hv1.le)).2 (hl' ⟨(le_max_right _ _).trans_lt hv1, hv2⟩)
      rwa [mul_div_cancel₀ _ hc.ne'] at this

theorem Two.Mt.side {T : Two c g g'} {n' n : ℕ} (M : Two.Mt T n' n) (hF : Fine g) (hF' : Fine g') :
    g ∈ SL (rationalPoint n) ↔ g' ∈ SL (rationalPoint n') := by
  rw [← P106.side_iff T.hg hF.2.1 hF.2.2 M.k.disk (P106.ct_pos T.hg M.2.1), ← P106.side_iff T.hg' hF'.2.1 hF'.2.2 M.k'.disk (P106.ct_pos T.hg' M.1),
    ← T.side hF.2.2 M.k']
  exact iff_of_eq (congrArg (· = true) (M.ka.side_eq T.hg M.2.2))

end CriticalFK.P105
