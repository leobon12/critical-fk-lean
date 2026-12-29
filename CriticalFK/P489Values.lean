import CriticalFK.P489Glue
import CriticalFK.P489RAttach

/-! P489: gluing of values along one step of the peeling, with the slots of the leaving vertices and of the link ends. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P489.R
open S03 Function I01 S08 S48 F14

variable {T : Filling} {β : Type*}

/-- The slot of the detached disk for the leaving height `h`. -/
def leaveIdx (c : SideLengths) (j h : ℕ) : Side → ℕ
  | .left => c.left - h
  | .right => h + j - c.right

/-- The occurrence after a ring step at the outer vertex number `t < n`. -/
def outOcc (c : SideLengths) (n t : ℕ) : Side → Occurrence
  | .left => if t = 0 then ⟨.right, c.right⟩ else ⟨.left, c.left + n - 1 - t⟩
  | .right => if t + 1 = n then ⟨.left, c.left⟩ else ⟨.right, c.right + t⟩

theorem reroot_vt {E E₀ : Filling} {i : ℕ} {r : DiskDart E.2 ≃ DiskDart E₀.2} (h : S48.IsReroot E E₀ i r)
    {g : DiskDart E.2 → β} (hg : VT E.2 g) : VT E₀.2 (g ∘ r.symm) := by
  intro b
  obtain ⟨a, rfl⟩ := r.surjective b
  simp only [comp_apply]
  rw [← h.2.2.1, ← h.2.1, r.symm_apply_apply, r.symm_apply_apply]; exact hg a

theorem reroot_sv {E E₀ : Filling} {i m : ℕ} {r : DiskDart E.2 ≃ DiskDart E₀.2} (h : S48.IsReroot E E₀ i r)
    {g : DiskDart E.2 → β} {x₀ : β} (hm : m < E.1) : sv E₀.2 (g ∘ r.symm) x₀ (m + i) = sv E.2 g x₀ m := by
  obtain ⟨a, ha⟩ := bd_exists E.2 (by omega) m
  have h1 := h.2.2.2.2 m hm
  rw [ha, P160.boundary_mod] at h1
  rw [sv_some ha, sv_some h1.symm]; simp

theorem sv_congr {p : ℕ} {D : Disk p} {f : DiskDart D → β} {x₀ : β} {i j : ℕ} (h : i % p = j % p) :
    sv D f x₀ i = sv D f x₀ j := by rw [← sv_mod, h, sv_mod]

/-- The conclusions about the values. -/
def Glued (T : Filling) (a : Step) (c c' : SideLengths) (C E : Piece T) (f : DiskDart C.filling.2 → β)
    (g : DiskDart E.filling.2 → β) (x₀ : β) (s : DiskDart T.2 → β) : Prop :=
  VT T.2 s ∧ (∀ a, s (C.dart a) = f a) ∧ (∀ b, s (E.dart b) = g b) ∧
  (∀ t j, a = .bridge t j → ∀ h, c.get t ≤ h + j → h ≤ c.get t → ∀ d, boundaryDart T.2 (occSlot c ⟨t, h⟩) = some d →
    s d = sv C.filling.2 f x₀ (leaveIdx c j h t)) ∧
  ∀ t runs, a = .face t runs → ∀ d, Exposed C E d → diskCrossed T.2 d → ∃ m d₁ d₂, 1 ≤ m ∧ m ≤ (runWord t runs).length ∧
    ((d = d₁ ∧ diskFlip T.2 d = d₂) ∨ (d = d₂ ∧ diskFlip T.2 d = d₁)) ∧
    s d₁ = sv E.filling.2 g x₀ (occSlot c' (outOcc c runs.length (ct (runWord t runs) true m - 1) t)) ∧
    s d₂ = sv C.filling.2 f x₀ (C.filling.1 + 1 - ct (runWord t runs) false m)

theorem glue_left {L R p q : ℕ} {A : Disk p} {B : Disk q} {E : Filling} {r : DiskDart E.2 ≃ DiskDart B}
    {e : BridgeDart A B ≃ DiskDart T.2} (hT : T.1 = L + R + 2) (_ : p + 2 ≤ L)
    (hr : S48.IsReroot E ⟨q, B⟩ (newRoot q (.bridge .left p)) r) (hq : p + q + 2 = T.1) (hJ : BJoin A B T e)
    {f : DiskDart A → β} (hf : VT A f) {g : DiskDart E.2 → β} (hg : VT E.2 g) (x₀ : β) (c' : SideLengths) :
    ∃ s, Glued T (.bridge .left p) ⟨L, R⟩ c' ⟨⟨p, A⟩, fun a => e (.inl (.inl a))⟩
      ⟨E, (fun a => e (.inl (.inr a))) ∘ r⟩ f g x₀ s := by
  obtain ⟨s, h1, h2, h3, h4, h5⟩ := bridge_glue hJ hf (reroot_vt hr hg) x₀ x₀
  refine ⟨s, h1, h2, fun b => (h3 _).trans (by simp), ?_, fun t runs h => by cases h⟩
  rintro t j h h6 h7 h8 d hd
  cases h
  simp only [SideLengths.get, occSlot, leaveIdx] at *
  rcases Nat.lt_or_ge (L - h6) p with h9 | h9
  · obtain ⟨a, ha⟩ := bd_exists A (by omega) (L - h6)
    rw [show L + 1 - h6 = L - h6 + 1 by omega, hJ.2.2.2 _ (by omega), iter_left h9 ha] at hd
    rw [← Option.some.inj hd, h2, sv_some ha]
  · rw [show L + 1 - h6 = p + 1 by omega, hJ.2.2.2 _ (by omega), iter_mid] at hd
    rw [← Option.some.inj hd, h4, show L - h6 = 0 + p by omega, sv_add]

theorem glue_right {L R p q : ℕ} {A : Disk p} {B : Disk q} {E : Filling} {r : DiskDart E.2 ≃ DiskDart B}
    {e : BridgeDart B A ≃ DiskDart T.2} (hT : T.1 = L + R + 2) (hj : p + 2 ≤ R)
    (hr : S48.IsReroot E ⟨q, B⟩ (newRoot q (.bridge .right p)) r) (hq : q + p + 2 = T.1) (hJ : BJoin B A T e)
    {f : DiskDart A → β} (hf : VT A f) {g : DiskDart E.2 → β} (hg : VT E.2 g) (x₀ : β) (c' : SideLengths) :
    ∃ s, Glued T (.bridge .right p) ⟨L, R⟩ c' ⟨⟨p, A⟩, fun a => e (.inl (.inr a))⟩
      ⟨E, (fun a => e (.inl (.inl a))) ∘ r⟩ f g x₀ s := by
  obtain ⟨s, h1, h2, h3, h4, h5⟩ := bridge_glue hJ (reroot_vt hr hg) hf x₀ x₀
  refine ⟨s, h1, h3, fun b => (h2 _).trans (by simp), ?_, fun t runs h => by cases h⟩
  rintro t j h h6 h7 h8 d hd
  cases h
  simp only [SideLengths.get, occSlot, leaveIdx, SideLengths.perimeter] at *
  rcases Nat.lt_or_ge h6 R with h9 | h9
  · obtain ⟨a, ha⟩ := bd_exists A (by omega) (h6 + p - R)
    rw [Nat.mod_eq_of_lt (by omega), show L + 2 + h6 = q + 2 + (h6 + p - R) by omega, hJ.2.2.2 _ (by omega),
      iter_right (by omega) ha] at hd
    rw [← Option.some.inj hd, h3, sv_some ha]
  · rw [show L + 2 + h6 = L + R + 2 by omega, Nat.mod_self, hJ.2.2.2 _ (by omega)] at hd
    rw [← Option.some.inj hd]
    change s (e (.inr false)) = _
    rw [h5, show h6 + p - R = 0 + p by omega, sv_add]

theorem glue_face {L R p q : ℕ} {a : Side} {runs : List ℕ} {c' : SideLengths} {A : Disk p} {B : Disk q} {E : Filling}
    {r : DiskDart E.2 ≃ DiskDart B} {e : FaceDart A B (runWord a runs).length ≃ DiskDart T.2} (hT : T.1 = L + R + 2)
    (hc : lengthStep ⟨L, R⟩ (.face a runs) = some c') (h0 : 0 < runs.length) (hC : p = runs.sum)
    (hr : S48.IsReroot E ⟨q, B⟩ (newRoot q (.face a runs)) r) (hq : q + 2 = T.1 + runs.length)
    (hJ : FJoin A B (runWord a runs) T e)
    {f : DiskDart A → β} (hf : VT A f) {g : DiskDart E.2 → β} (hg : VT E.2 g) (x₀ : β) :
    ∃ s, Glued T (.face a runs) ⟨L, R⟩ c' ⟨⟨p, A⟩, fun a => e (.inl (.inl (.inl a)))⟩
      ⟨E, (fun a => e (.inl (.inl (.inr a)))) ∘ r⟩ f g x₀ s := by
  have hE : E.1 = q := hr.1
  have H : RW A B (runWord a runs) := run_RW A B a h0 hC (by omega)
  have hct := run_true a runs
  obtain ⟨s, h1, h2, h3, h4⟩ := face_glue H hJ hf (reroot_vt hr hg) x₀
  refine ⟨s, h1, h2, fun b => (h3 _).trans (by simp), (fun t j h => by cases h), ?_⟩
  rintro t runs' h d hd hcr
  cases h
  -- the exposed crossed darts are the links
  have key : ∀ i : Fin (runWord a runs).length, ∃ m d₁ d₂, 1 ≤ m ∧ m ≤ (runWord a runs).length ∧
      (e (.inr (i, true)) = d₁ ∧ diskFlip T.2 (e (.inr (i, true))) = d₂) ∧
      s d₁ = sv E.2 g x₀ (occSlot c' (outOcc ⟨L, R⟩ runs.length (ct (runWord a runs) true m - 1) a)) ∧
      s d₂ = sv A f x₀ (p + 1 - ct (runWord a runs) false m) := by
    intro i
    refine ⟨i.val + 1, _, _, by omega, i.isLt, ⟨rfl, rfl⟩, ?_, (h4 i).2⟩
    rw [(h4 i).1]
    have hm : ct (runWord a runs) true (i.val + 1) ≤ runs.length := hct ▸ ct_mono _ _ i.isLt
    have hm0 := H.ct_pos (Nat.succ_pos i.val)
    generalize ct (runWord a runs) true (i.val + 1) = u at hm hm0
    simp only [lengthStep] at hc
    split_ifs at hc with hlen
    obtain rfl := Option.some.inj hc
    have key2 : ∀ m, m < E.1 → (u - 1) % q = (m + newRoot q (.face a runs)) % q →
        sv B (g ∘ r.symm) x₀ (u - 1) = sv E.2 g x₀ m := fun m hm h => by
      rw [← reroot_sv hr hm]; exact sv_congr h
    refine key2 _ ?_ ?_
    · cases a <;> simp only [outOcc, SideLengths.set, SideLengths.get] at hlen ⊢ <;> split_ifs <;>
        simp only [occSlot, SideLengths.perimeter] <;>
        first | omega | exact (Nat.mod_lt _ (by omega)).trans_le (by omega)
    · cases a <;> simp only [outOcc, SideLengths.set, SideLengths.get, newRoot] at hlen ⊢ <;> split_ifs with h5 <;>
        simp only [occSlot, SideLengths.perimeter]
      · rw [h5, show L + runs.length - 2 + 2 + R = L + runs.length - 2 + R + 2 by omega, Nat.mod_self]
      · congr 1; omega
      · rw [Nat.add_mod_mod, show L + 1 - L + (runs.length + q - 2) = u - 1 + q by omega, Nat.add_mod_right]
      · rw [show L + (R + runs.length - 2) + 2 = q by omega, Nat.mod_add_mod, Nat.add_mod_mod,
          show L + 2 + (R + (u - 1)) + (runs.length + q - 2) = u - 1 + q + q by omega, Nat.add_mod_right, Nat.add_mod_right]
  obtain ⟨x, rfl⟩ := e.surjective d
  rcases x with ((x | x) | b) | ⟨i, _ | _⟩
  · exact (hd.1 x rfl).elim
  · obtain ⟨b, rfl⟩ := r.surjective x; exact (hd.2 b rfl).elim
  · exact ((hJ.2.2.1 (.inl (.inr b))).2 hcr).elim
  · obtain ⟨m, d₁, d₂, k1, k2, ⟨rfl, rfl⟩, k4⟩ := key (cyclicPrev i)
    have e1 : diskFlip T.2 (e (.inr (i, false))) = e (.inr (cyclicPrev i, true)) := (hJ.1 _).symm
    exact ⟨m, _, _, k1, k2, .inr ⟨by rw [← e1, flip_flip], e1⟩, k4⟩
  · obtain ⟨m, d₁, d₂, k1, k2, k3, k4⟩ := key i
    exact ⟨m, d₁, d₂, k1, k2, .inl k3, k4⟩

theorem attach_glue {a : Step} {c c' : SideLengths} {C E : Piece T} (hT : T.1 = c.perimeter)
    (hc : lengthStep c a = some c') (h : Attach T a C E) {f : DiskDart C.filling.2 → β} (hf : VT C.filling.2 f)
    {g : DiskDart E.filling.2 → β} (hg : VT E.filling.2 g) (x₀ : β) : ∃ s, Glued T a c c' C E f g x₀ s := by
  obtain ⟨L, R⟩ := c
  change ∃ s, Glued T a _ _ ⟨C.filling, C.dart⟩ ⟨E.filling, E.dart⟩ f g x₀ s
  rcases a with ⟨_ | _, j⟩ | ⟨a, runs⟩
  · obtain ⟨hC, E₀, r, e, hr, hq, hJ, h1, h2⟩ := h
    simp only [lengthStep] at hc
    split_ifs at hc with hj
    simp only [SideLengths.get] at hj
    subst hC
    rw [show C.dart = _ from funext h1, show E.dart = _ from funext h2]
    exact glue_left hT hj hr hq hJ hf hg x₀ c'
  · obtain ⟨hC, E₀, r, e, hr, hq, hJ, h1, h2⟩ := h
    simp only [lengthStep] at hc
    split_ifs at hc with hj
    simp only [SideLengths.get] at hj
    subst hC
    rw [show C.dart = _ from funext h1, show E.dart = _ from funext h2]
    exact glue_right hT hj hr hq hJ hf hg x₀ c'
  · obtain ⟨h0, hC, E₀, r, e, hr, hq, hJ, h1, h2⟩ := h
    rw [show C.dart = _ from funext h1, show E.dart = _ from funext h2]
    exact glue_face hT hc h0 hC hr hq hJ hf hg x₀

end CriticalFK.P489.R
