import CriticalFK.P489RBridge
import CriticalFK.P489RFace

/-! P489: functions of the vertices of the two parts of a join glue to a function of the vertices of the whole. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P489.R
open S03 Function I01 S08 S48

/-- The value at the slot `i`; `x₀` if the disk is a point. -/
def sv {β : Type*} {p : ℕ} (D : Disk p) (f : DiskDart D → β) (x₀ : β) (i : ℕ) : β := ((boundaryDart D i).map f).getD x₀

section
variable {β : Type*} {p : ℕ} {D : Disk p} {f : DiskDart D → β} {x₀ : β}

theorem sv_some {i : ℕ} {a : DiskDart D} (h : boundaryDart D i = some a) : sv D f x₀ i = f a := by simp [sv, h]

theorem sv_none {i : ℕ} (h : boundaryDart D i = none) : sv D f x₀ i = x₀ := by simp [sv, h]

theorem sv_add (i : ℕ) : sv D f x₀ (i + p) = sv D f x₀ i := by unfold sv; rw [P160.boundary_period]

theorem sv_mod (i : ℕ) : sv D f x₀ (i % p) = sv D f x₀ i := by unfold sv; rw [P160.boundary_mod]

/-- Functions of the initial vertex, in the other form. -/
def VT (D : Disk p) (f : DiskDart D → β) : Prop := ∀ a, f (diskNext D a) = f (diskFlip D a)

theorem VT.turn {T : Filling} {s : DiskDart T.2 → β} (h : VT T.2 s) : Turn T s := fun a => by rw [h, flip_flip]
theorem turn_vt {T : Filling} {s : DiskDart T.2 → β} (h : Turn T s) : VT T.2 s := h.next

theorem VT.slot (hf : VT D f) {i : ℕ} {a : DiskDart D} (h : boundaryDart D i = some a) :
    f (diskFlip D a) = sv D f x₀ (i + 1) := by rw [sv_some (bd_next D h), hf]

theorem VT.last (hf : VT D f) {a : DiskDart D} (h : boundaryDart D (p - 1) = some a) :
    f (diskFlip D a) = sv D f x₀ 0 := by
  have hp := pos_of_dart a
  rw [hf.slot (x₀ := x₀) h, show p - 1 + 1 = 0 + p by omega, sv_add]
end

theorem join_vt {β : Type*} {T : Filling} {α : Type} {flip next : α → α} {crossed : α → Prop} {root : α}
    {e : α ≃ DiskDart T.2} (h : IsJoin T flip next crossed root e) {F : α → β} (hF : ∀ x, F (next x) = F (flip x)) :
    VT T.2 (F ∘ e.symm) := by
  intro a
  obtain ⟨x, rfl⟩ := e.surjective a
  rw [← h.2.1, ← h.1]
  simp only [comp_apply, Equiv.symm_apply_apply]
  exact hF x

/-- Gluing along a bridge. -/
theorem bridge_glue {β : Type*} {p q : ℕ} {A : Disk p} {B : Disk q} {T : Filling} {e : BridgeDart A B ≃ DiskDart T.2}
    (h : BJoin A B T e) {f : DiskDart A → β} {g : DiskDart B → β} (hf : VT A f) (hg : VT B g) (x y : β) :
    ∃ s : DiskDart T.2 → β, VT T.2 s ∧ (∀ a, s (e (.inl (.inl a))) = f a) ∧ (∀ b, s (e (.inl (.inr b))) = g b) ∧
      s (e (.inr true)) = sv A f x 0 ∧ s (e (.inr false)) = sv B g y 0 := by
  let F : BridgeDart A B → β
    | .inl (.inl a) => f a
    | .inl (.inr b) => g b
    | .inr true => sv A f x 0
    | .inr false => sv B g y 0
  refine ⟨F ∘ e.symm, join_vt h ?_, fun a => ?_, fun b => ?_, ?_, ?_⟩
  · rintro ((a | b) | (_ | _))
    · rw [next_left]
      split_ifs with h1
      · exact (hf.last h1).symm
      · exact hf a
    · rw [next_right]
      split_ifs with h1
      · exact (hg.last h1).symm
      · exact hg b
    · change F _ = sv A f x 0
      rcases h1 : boundaryDart A 0 with _ | a
      · rw [next_false_none h1]
      · rw [next_false h1, sv_some h1]
    · change F _ = sv B g y 0
      rcases h1 : boundaryDart B 0 with _ | a
      · rw [show bridgeNext A B (.inr true) = .inr false by simp [bridgeNext, h1]]
      · rw [next_true h1, sv_some h1]
  all_goals simp only [comp_apply, Equiv.symm_apply_apply, F]

section
variable {β : Type*} {k q : ℕ} {D : Disk k} {E : Disk q} {w : List Bool} (f : DiskDart D → β) (g : DiskDart E → β) (x₀ : β)

/-- The values around a ring: the link `(i, true)` starts at the outer vertex, `(i, false)` at the inner one. -/
def ringVal : FaceDart D E w.length → β
  | .inl (.inl (.inl a)) => f a
  | .inl (.inl (.inr b)) => g b
  | .inl (.inr false) => sv E g x₀ 0
  | .inl (.inr true) => sv E g x₀ (ct w true w.length - 1)
  | .inr (i, true) => sv E g x₀ (ct w true (i.val + 1) - 1)
  | .inr (i, false) => sv D f x₀ (k + 1 - ct w false i.val)

variable {f g x₀}

theorem prev_succ (i : Fin w.length) : (i.val = 0 ∧ (cyclicPrev i).val + 1 = w.length) ∨ (cyclicPrev i).val + 1 = i.val := by
  have h := i.isLt
  have e : (cyclicPrev i).val = (i.val + w.length - 1) % w.length := rfl
  rcases Nat.eq_zero_or_pos i.val with h0 | h0
  · left; refine ⟨h0, ?_⟩
    rw [e, h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  · right
    rw [e, show i.val + w.length - 1 = i.val - 1 + w.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega

theorem ringVal_flip_false (_ : RW D E w) (i : Fin w.length) :
    ringVal f g x₀ (faceFlip D E (.inr (i, false))) =
      sv E g x₀ (if i.val = 0 then ct w true w.length - 1 else ct w true i.val - 1) := by
  change sv E g x₀ (ct w true ((cyclicPrev i).val + 1) - 1) = _
  rcases prev_succ i with ⟨h0, h⟩ | h
  · rw [h, ite_eq_left h0]
  · rw [h]
    have : i.val ≠ 0 := by omega
    rw [ite_eq_right this]

theorem ringVal_flip_true (H : RW D E w) (i : Fin w.length) :
    ringVal f g x₀ (faceFlip D E (.inr (i, true))) = sv D f x₀ (k + 1 - ct w false (i.val + 1)) := by
  change sv D f x₀ (k + 1 - ct w false (cyclicNext i).val) = _
  rcases P160.next_cases i with h | ⟨h, h'⟩
  · rw [h]
  · rw [h, h', ct_zero, H.inner, show k + 1 - 0 = 1 + k by omega, sv_add, show k + 1 - k = 1 by omega]

theorem ringVal_next (H : RW D E w) (hf : VT D f) (hg : VT E g) (x : FaceDart D E w.length) :
    ringVal f g x₀ (faceNext D E w x) = ringVal f g x₀ (faceFlip D E x) := by
  have h3 := H.ct_pos H.pos
  have h4 := H.outer
  rcases x with ((a | b) | (_ | _)) | ⟨i, b⟩
  · change _ = f (diskFlip D a)
    by_cases h : ∃ i, faceBase D E w i = some (.inl (.inl (.inl a)))
    · obtain ⟨i, hi, hn⟩ := next_base h
      rcases base_cases i _ hi with ⟨_, _, h⟩ | ⟨_, _, a, _, h⟩ | ⟨h2, a, h5, h⟩ <;> cases h
      rw [hn, h2]
      change sv D f x₀ (k + 1 - ct w false i.val) = _
      rw [ring_base_false h2] at hi
      obtain ⟨a', h6, h7⟩ := Option.map_eq_some_iff.1 hi
      cases h7
      rw [hf.slot (x₀ := x₀) h6]
      have h8 : ct w false i.val < k := by rw [← H.inner]; exact ct_lt h2
      rcases Nat.eq_zero_or_pos (ct w false i.val) with h0 | h0
      · rw [h0, Nat.sub_zero, Nat.sub_zero, Nat.mod_self, show k + 1 = 0 + 1 + k by omega, sv_add]
      · rw [Nat.mod_eq_of_lt (by omega)]; congr 1; omega
    · rw [next_nobase h]; exact hf a
  · change _ = g (diskFlip E b)
    rcases H.next_outer b with ⟨i, h1, h2, h5, h6⟩ | ⟨_, h6⟩
    · rw [h6]
      change sv E g x₀ (ct w true (i.val + 1) - 1) = _
      rw [ct_succ, h1, hg.slot (x₀ := x₀) h5]
      simp only [ite_true]; congr 1; omega
    · rw [h6]
      split_ifs with h
      · exact (hg.last h).symm
      · exact hg b
  · obtain ⟨a, ha, h⟩ := H.next_root
    rw [h]
    change g a = sv E g x₀ (ct w true w.length - 1)
    rw [sv_some ha]
  · obtain ⟨i, h1, h2, h⟩ := H.next_flipRoot
    rw [h]
    change sv E g x₀ (ct w true (i.val + 1) - 1) = sv E g x₀ 0
    rw [ct_succ, h1, h2]; rfl
  · have hz : i.val = 0 ↔ ct w true i.val = 0 := by
      refine ⟨fun h => by rw [h, ct_zero], fun h => ?_⟩
      by_contra h0
      have := H.ct_pos (Nat.pos_of_ne_zero h0); omega
    rw [next_ring]
    cases hw : w[i] <;> cases b
    · rw [ite_eq_left rfl, ringVal_flip_false H]
      change sv E g x₀ (ct w true (i.val + 1) - 1) = _
      have h0 : i.val ≠ 0 := by
        intro h0
        have h1 : w[(⟨0, H.pos⟩ : Fin w.length)] = true := H.first
        have : i = ⟨0, H.pos⟩ := Fin.ext h0
        rw [this, h1] at hw; cases hw
      rw [ct_succ, hw, ite_eq_right h0]; simp
    · rw [ite_eq_right (by simp), ringVal_flip_true H, ring_base_false hw]
      have h8 : ct w false i.val < k := by rw [← H.inner]; exact ct_lt hw
      obtain ⟨a, ha⟩ := bd_exists D (by omega) ((k - ct w false i.val) % k)
      rw [ha]
      change f a = _
      rw [← sv_some (f := f) (x₀ := x₀) ha, sv_mod, ct_succ, hw]
      simp only [ite_true]; congr 1; omega
    · rw [ite_eq_right (by simp), ringVal_flip_false H, ring_base_true hw]
      by_cases h0 : i.val = 0
      · rw [ite_eq_left (hz.1 h0), ite_eq_left h0]; rfl
      · have h8 : ct w true i.val < ct w true w.length := ct_lt hw
        obtain ⟨a, ha⟩ := bd_exists E (by omega) (ct w true i.val - 1)
        rw [ite_eq_right (fun h => h0 (hz.2 h)), ite_eq_right h0, ha]
        change g a = _
        rw [sv_some ha]
    · rw [ite_eq_left rfl, ringVal_flip_true H]
      change sv D f x₀ (k + 1 - ct w false i.val) = _
      rw [ct_succ, hw]; simp
end

/-- Gluing along a ring; the values at the ends of the links. -/
theorem face_glue {β : Type*} {k q : ℕ} {D : Disk k} {E : Disk q} {w : List Bool} {T : Filling}
    {e : FaceDart D E w.length ≃ DiskDart T.2} (H : RW D E w) (h : FJoin D E w T e)
    {f : DiskDart D → β} {g : DiskDart E → β} (hf : VT D f) (hg : VT E g) (x₀ : β) :
    ∃ s : DiskDart T.2 → β, VT T.2 s ∧ (∀ a, s (e (.inl (.inl (.inl a)))) = f a) ∧
      (∀ b, s (e (.inl (.inl (.inr b)))) = g b) ∧ ∀ i : Fin w.length,
        s (e (.inr (i, true))) = sv E g x₀ (ct w true (i.val + 1) - 1) ∧
        s (diskFlip T.2 (e (.inr (i, true)))) = sv D f x₀ (k + 1 - ct w false (i.val + 1)) := by
  refine ⟨ringVal f g x₀ ∘ e.symm, join_vt h (ringVal_next H hf hg), fun a => ?_, fun b => ?_, fun i => ⟨?_, ?_⟩⟩
  · simp only [comp_apply, Equiv.symm_apply_apply]; rfl
  · simp only [comp_apply, Equiv.symm_apply_apply]; rfl
  · simp only [comp_apply, Equiv.symm_apply_apply]; rfl
  · rw [← h.1]
    simp only [comp_apply, Equiv.symm_apply_apply]; exact ringVal_flip_true H i

end CriticalFK.P489.R
