import CriticalFK.P1768Disk
import CriticalFK.P1819Marks
import CriticalFK.P655Slots
import CriticalFK.P1342Joined
import CriticalFK.P1785Fresh

/-! P1949: what a tree shows of its first node when the labels are read from the source: places on the circle (`labT`), the source itself
(`srcT`), and the rest (`bareT`: no source, labels, order and signs). In a finite disk the places from the source seed differ by at most 1/p
from the places from the source slot. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1949
open I01 P1768

/-- The point of the circle at x. -/
def wheel (x : ℝ) : ℂ := Complex.exp (Complex.I * (2 * Real.pi * x : ℝ))

theorem wheel_continuous : Continuous wheel := by unfold wheel; fun_prop

theorem wheel_norm (x : ℝ) : ‖wheel x‖ = 1 := by
  unfold wheel; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

theorem wheel_add (x y : ℝ) : wheel (x + y) = wheel x * wheel y := by
  unfold wheel; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem wheel_int (n : ℤ) : wheel n = 1 := by
  unfold wheel
  rw [Complex.exp_eq_one_iff]
  exact ⟨n, by push_cast; ring⟩

theorem wheel_add_int (x : ℝ) (n : ℤ) : wheel (x + n) = wheel x := by rw [wheel_add, wheel_int, mul_one]

theorem wheel_fract (x : ℝ) : wheel (Int.fract x) = wheel x := by
  conv_rhs => rw [← Int.fract_add_floor x, wheel_add_int]

theorem wheel_close (x y : ℝ) : ‖wheel x - wheel y‖ ≤ 2 * Real.pi * |x - y| := by
  have h : wheel x - wheel y = wheel y * (wheel (x - y) - 1) := by
    rw [mul_sub, ← wheel_add, mul_one]; congr 2; ring
  rw [h, norm_mul, wheel_norm, one_mul]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]

/-- The place back from the circle. -/
def unwheel (z : ℂ) : ℝ := z.arg / (2 * Real.pi)

theorem unwheel_wheel (x : ℝ) : ∃ n : ℤ, unwheel (wheel x) = x + n := by
  have h1 : wheel (unwheel (wheel x)) = wheel x := by
    have : (2 * Real.pi * unwheel (wheel x) : ℝ) = (wheel x).arg := by
      unfold unwheel; field_simp
    rw [show wheel (unwheel (wheel x)) = Complex.exp (Complex.I * ((wheel x).arg : ℝ)) by rw [← this]; rfl]
    have := Complex.norm_mul_exp_arg_mul_I (wheel x)
    rw [wheel_norm] at this
    rw [mul_comm]; simpa using this
  have h2 : wheel (unwheel (wheel x)) = Complex.exp (Complex.I * (2 * Real.pi * x : ℝ)) := h1
  unfold wheel at h2
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
  refine ⟨n, ?_⟩
  have h3 : Complex.I * ((2 * Real.pi * unwheel (Complex.exp (Complex.I * (2 * Real.pi * x : ℝ))) : ℝ) : ℂ) =
      Complex.I * ((2 * Real.pi * (x + n) : ℝ) : ℂ) := by rw [hn]; push_cast; ring
  have h4 := Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero h3)
  exact mul_left_cancel₀ (by positivity) h4

/-- Place of a label, from the point σ; 0 if there is none. -/
def circ (σ : ℝ) (l : Unit ⊕ ℝ) : ℂ := l.elim (fun _ => 0) fun y => wheel (y - σ)

abbrev Node := Unit ⊕ S12.PrimaryNode
def srcN (v : Node) : ℝ := v.elim (fun _ => 0) fun v => v.2.2.2.1
def labN (v : Node) : ℕ → ℂ := fun k => v.elim (fun _ => 0) fun v => circ v.2.2.2.1 (v.2.2.2.2.2.2.2.1 k)
def bareNode (v : S12.PrimaryNode) : S12.PrimaryNode :=
  (v.1,false,false,0,v.2.2.2.2.1,v.2.2.2.2.2.1,v.2.2.2.2.2.2.1,fun _ => .inl (),fun _ => .inl ())
def bareT (T : S12.PrimaryInput) : S12.PrimaryInput := Function.update T [] ((T []).map id bareNode)

theorem circ_norm (σ : ℝ) (l : Unit ⊕ ℝ) : ‖circ σ l‖ ≤ 1 := by
  cases l with
  | inl => simp [circ]
  | inr y => exact (wheel_norm _).le

theorem labN_norm (v : Node) (k : ℕ) : ‖labN v k‖ ≤ 1 := by
  cases v with
  | inl => simp [labN]
  | inr v => exact circ_norm _ _

theorem circ_continuous : Continuous fun q : ℝ × (Unit ⊕ ℝ) => circ q.1 q.2 := by
  have h : (fun q : ℝ × (Unit ⊕ ℝ) => circ q.1 q.2) =
      (Sum.elim (fun _ : ℝ × Unit => (0:ℂ)) fun q : ℝ × ℝ => wheel (q.2 - q.1)) ∘ Homeomorph.prodSumDistrib := by
    funext ⟨σ,l⟩
    cases l <;> rfl
  rw [h]
  exact (continuous_const.sumElim (wheel_continuous.comp (by fun_prop))).comp (Homeomorph.continuous _)

theorem srcN_continuous : Continuous srcN := continuous_const.sumElim (by fun_prop)

theorem labN_continuous : Continuous labN := by
  refine continuous_pi fun k => continuous_const.sumElim ?_
  exact circ_continuous.comp (f := fun v : S12.PrimaryNode => (v.2.2.2.1,v.2.2.2.2.2.2.2.1 k)) (by fun_prop)

theorem bareT_continuous : Continuous bareT := by
  refine continuous_id.update [] ?_
  have : Continuous bareNode := by unfold bareNode; fun_prop
  exact (continuous_id.sumMap this).comp (continuous_apply ([] : S12.Address))

/-- Duration of a first node, cut at 1; 0 if there is none. -/
def durN (n : Node) : ℝ := n.elim (fun _ => 0) fun v => (min v.2.2.2.2.1 1).toReal

theorem durN_continuous : Continuous durN := by
  refine continuous_const.sumElim ?_
  have h : Continuous fun t : ℝ≥0∞ => (min t 1).toReal := ENNReal.continuousOn_toReal.comp_continuous (by fun_prop) fun t =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  exact h.comp (by fun_prop : Continuous fun v : S12.PrimaryNode => v.2.2.2.2.1)

theorem dur_nonneg (n : Node) : 0 ≤ durN n := by
  cases n with
  | inl => exact le_rfl
  | inr v => exact ENNReal.toReal_nonneg

theorem dur_pos {v : S12.PrimaryNode} : 0 < durN (.inr v) ↔ v.2.2.2.2.1 ≠ 0 := by
  change 0 < (min v.2.2.2.2.1 1).toReal ↔ _
  rw [ENNReal.toReal_pos_iff, lt_min_iff, pos_iff_ne_zero]
  exact ⟨fun h => h.1.1,fun h => ⟨⟨h,one_pos⟩,lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top⟩⟩

theorem dur_bare (T : S12.PrimaryInput) : durN (bareT T []) = durN (T []) := by
  unfold bareT; rw [Function.update_self]
  cases T [] <;> rfl

theorem dur_view (Ψ : DiskReading) (u) (P unit : ℝ) {p : ℕ} (D : S03.Disk p) (s : Seeds) :
    durN ((diskView Ψ u P unit D s).1 []) = durN (diskFreshTree D s P unit []) := by
  unfold diskView; simp only [Function.update_self]
  cases diskFreshTree D s P unit [] <;> rfl

/-- The first exploration takes a step exactly if the duration in the view is positive. -/
theorem moves_iff (Ψ : DiskReading) (u) (P unit : ℝ) {p : ℕ} (D : S03.Disk p) (s : Seeds) :
    Moves P unit D s ↔ 0 < durN ((diskView Ψ u P unit D s).1 []) := by
  rw [dur_view]
  unfold Moves
  cases h : diskFreshTree D s P unit [] with
  | inl w => exact ⟨fun ⟨v,hv,_⟩ => (by cases hv),fun h => absurd h (lt_irrefl _)⟩
  | inr w => exact Iff.trans ⟨fun ⟨v,hv,h⟩ => (by cases hv; exact h),fun h => ⟨w,rfl,h⟩⟩ dur_pos.symm

/-! ### The finite disk -/

theorem fresh_root {p : ℕ} (hp : 0 < p) (D : S03.Disk p) (s : Seeds) (P unit : ℝ) : ∃ v : S12.PrimaryNode, ∃ key : List ℕ,
    diskFreshTree D s P unit [] = .inr v ∧ v.2.2.2.1 = sourceSeed s key ∧ sourceSlot D s = P1311.spot p (sourceSeed s key) ∧
    (∀ J, joinedDisk D = some J → key = J.interior.key) ∧
    (∀ k, v.2.2.2.2.2.2.2.1 k =
      .inr ((((P1311.spot p (sourceSeed s key) + P1311.spot p (targetSeed s key k)) % p : ℕ) : ℝ) / p)) ∧
    ∀ j : ℕ, v.2.2.2.2.2.2.2.2 j = .inr (if (P1311.spot p (sourceSeed s key) + P1311.spot p (targetSeed s key j.unpair.1)) % p ≤
        (P1311.spot p (sourceSeed s key) + P1311.spot p (targetSeed s key j.unpair.2)) % p then 0 else 1) := by
  obtain ⟨J,hJ,-⟩ := P1342.joined_exists _ hp D
  have hD : J.interior.boundary.Nodup := P656.boundary_nodup _ (P1118.joined_injective J)
  set y : FiniteSample J.index := (J.sample,s)
  set σ := P1311.spot p (sourceSeed s J.interior.key)
  have hl : J.interior.boundary.length = p := P656.boundary_length J.interior
  have hl' : (J.interior.boundary.rotate σ).length = p := by rw [List.length_rotate, hl]
  have ht : ∀ k, (freshCaller y J.interior true).targetAt y k = some (J.interior.boundary[(σ + P1311.spot p (targetSeed s J.interior.key k)) % p]'(by
      rw [hl]; exact Nat.mod_lt _ hp)) := fun k => by
    obtain ⟨i,h1,h2⟩ := P1819.slot_some hp (targetSeed s J.interior.key k)
    change ((cyclicSlot (J.interior.boundary.rotate σ).length (targetSeed s J.interior.key k)).bind
      fun i => (J.interior.boundary.rotate σ)[i.val]?) = _
    rw [hl', h1, Option.bind_some, List.getElem?_rotate (by rw [hl]; exact i.isLt)]
    simp only [hl, h2, Nat.add_comm _ σ]
    exact List.getElem?_eq_getElem _
  refine ⟨callerNode y (freshCaller y J.interior true) (Encodable.encode ([] : S12.Address)) P unit,J.interior.key,?_,?_,?_,?_,?_,?_⟩
  · unfold diskFreshTree
    simp only [hJ, descendCaller]; rfl
  · change (if true = true ∧ 0 < p then sourceSeed s J.interior.key else 0) = _
    rw [ite_eq_left ⟨rfl,hp⟩]
  · unfold sourceSlot; rw [hJ]; rfl
  · intro J' h; rw [hJ] at h; cases h; rfl
  · intro k
    simp only [callerNode, ht]
    change Sum.inr ((J.interior.boundary.idxOf _ : ℝ) / p) = _
    rw [hD.idxOf_getElem]
  · intro j
    simp only [callerNode, ht]
    change Sum.inr (if J.interior.boundary.idxOf _ ≤ J.interior.boundary.idxOf _ then 0 else 1) = _
    rw [hD.idxOf_getElem, hD.idxOf_getElem]

/-- Seeds in [0,1). -/
def Fair (s : Seeds) : Prop := ∀ k, s k ∈ Ico (0:ℝ) 1

theorem spot_close {p : ℕ} (hp : 0 < p) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : |t - (P1311.spot p t : ℝ) / p| ≤ 1 / p := by
  have h := P1311.spot_floor (N := p) ht
  have hN : (0:ℝ) < p := by exact_mod_cast hp
  have h1 := Nat.floor_le (a := t * p) (mul_nonneg ht.1 hN.le)
  have h2 := Nat.lt_floor_add_one (t * p)
  rw [h, show t - (⌊t * p⌋₊ : ℝ) / p = (t * p - ⌊t * p⌋₊) / p by field_simp, abs_div, abs_of_pos hN]
  gcongr
  rw [abs_le]; constructor <;> linarith

theorem wheel_near {p : ℕ} {x y : ℝ} (h : |x - y| ≤ 1 / p) : ‖wheel x - wheel y‖ ≤ 2 * Real.pi / p := by
  rw [div_eq_mul_one_div]
  exact (wheel_close _ _).trans (mul_le_mul_of_nonneg_left h (by positivity))

theorem wheel_mod {p : ℕ} (hp : 0 < p) (n : ℕ) (σ : ℝ) : wheel (((n % p : ℕ) : ℝ) / p - σ) = wheel ((n : ℝ) / p - σ) := by
  have hN : (0:ℝ) < p := by exact_mod_cast hp
  have h : (n : ℝ) / p - σ = ((n % p : ℕ) : ℝ) / p - σ + ((n / p : ℕ) : ℤ) := by
    have : ((n % p : ℕ) : ℝ) + p * ((n / p : ℕ) : ℝ) = n := by exact_mod_cast Nat.mod_add_div n p
    rw [← this, Int.cast_natCast]; field_simp; ring
  rw [h, wheel_add_int]

variable {p : ℕ} {D : S03.Disk p} {s : Seeds}

/-- **The view from the slot and the view from the seed.** -/
theorem view_close (hp : 0 < p) (hs : Fair s) (Ψ : DiskReading) (u : (ℕ → ℝ) × (ℕ → ℝ)) (P unit : ℝ) :
    bareT (diskView Ψ u P unit D s).1 = bareT (diskFreshTree D s P unit) ∧ sourceSlot D s < p ∧
    |srcN (diskFreshTree D s P unit []) - (sourceSlot D s : ℝ) / p| ≤ 1 / p ∧
    (∀ k, ‖labN (diskFreshTree D s P unit []) k - labN ((diskView Ψ u P unit D s).1 []) k‖ ≤ 2 * Real.pi / p) ∧
    ∀ J, joinedDisk D = some J → ∀ k,
      ‖labN (diskFreshTree D s P unit []) k - wheel (targetSeed s J.interior.key k)‖ ≤ 4 * Real.pi / p := by
  obtain ⟨v,key,h1,h2,h3,h4,h5,-⟩ := fresh_root hp D s P unit
  have hN : (0:ℝ) < p := by exact_mod_cast hp
  have h6 : |sourceSeed s key - (sourceSlot D s : ℝ) / p| ≤ 1 / p := by rw [h3]; exact spot_close hp (hs _)
  have h7 : (diskView Ψ u P unit D s).1 [] = .inr (turnFrom (sourceSlot D s / p) v) := by
    simp only [diskView, Function.update_self, h1, Sum.map_inr]
  have e1 : ∀ k, labN (diskFreshTree D s P unit []) k =
      wheel (((sourceSlot D s + P1311.spot p (targetSeed s key k) : ℕ) : ℝ) / p - sourceSeed s key) := fun k => by
    rw [h1]
    change circ v.2.2.2.1 (v.2.2.2.2.2.2.2.1 k) = _
    rw [h5, h2, ← h3]
    exact wheel_mod hp _ _
  have e2 : ∀ k, labN ((diskView Ψ u P unit D s).1 []) k =
      wheel (((sourceSlot D s + P1311.spot p (targetSeed s key k) : ℕ) : ℝ) / p - sourceSlot D s / p) := fun k => by
    rw [h7]
    change circ 0 ((v.2.2.2.2.2.2.2.1 k).map id _) = _
    rw [h5, ← h3]
    change wheel (Int.fract _ - 0) = _
    rw [sub_zero, wheel_fract]
    exact wheel_mod hp _ _
  have e3 : ∀ k, ‖labN (diskFreshTree D s P unit []) k - labN ((diskView Ψ u P unit D s).1 []) k‖ ≤ 2 * Real.pi / p := fun k => by
    rw [e1, e2]
    refine wheel_near ?_
    rwa [sub_sub_sub_cancel_left, abs_sub_comm]
  refine ⟨?_,?_,?_,e3,fun J hJ k => ?_⟩
  · unfold bareT
    rw [h7, h1]
    simp only [diskView, Function.update_idem, Sum.map_inr]
    rfl
  · rw [h3]; exact P1819.spot_lt hp _
  · rw [h1]; change |v.2.2.2.1 - _| ≤ _; rw [h2]; exact h6
  · obtain rfl := h4 J hJ
    have h8 := spot_close hp (hs (2,J.interior.key,k))
    have e4 : ‖labN ((diskView Ψ u P unit D s).1 []) k - wheel (targetSeed s J.interior.key k)‖ ≤ 2 * Real.pi / p := by
      rw [e2]
      refine wheel_near ?_
      have : ((sourceSlot D s + P1311.spot p (targetSeed s J.interior.key k) : ℕ) : ℝ) / p - sourceSlot D s / p =
        (P1311.spot p (targetSeed s J.interior.key k) : ℝ) / p := by push_cast; ring
      rw [this, abs_sub_comm]
      exact h8
    calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (labN ((diskView Ψ u P unit D s).1 []) k) _
      _ ≤ 2 * Real.pi / p + 2 * Real.pi / p := add_le_add (e3 k) e4
      _ = _ := by ring

end CriticalFK.P1949
