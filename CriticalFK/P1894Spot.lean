import CriticalFK.P1759Defs
import CriticalFK.P557Family
import CriticalFK.P1206Walls
import CriticalFK.P1894Meas

/-! P1894: the loops of a frame seen from a spot (a shell is seen through its similarity), and what the coins of `P1759.bits` say about them. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1894
open I01 P557 P701 P1602 P1759
open S10 (Occurs walls ValidSystem AuxiliaryField WallSystem)
open S15 (GridCode)
open P1018 (mapSystem mapWall)

theorem radius_ne (c : GridCode) : ((ringAt c).radius : ℂ) ≠ 0 := by exact_mod_cast (P557.radius_pos c).ne'

/-- The similarity of the shell c: prototype → shell. -/
def aff (c : GridCode) : Sph ≃ₜ Sph := P38.affineSphere ((ringAt c).radius : ℂ) (shellShift c) (radius_ne c)

theorem aff_pt (c : GridCode) (w : ℂ) : aff c (pt w) = pt (shellShift c + ((ringAt c).radius : ℂ) * w) := by
  rw [add_comm]; exact P38.affineSphere_some _ _ (radius_ne c) w

theorem aff_eq (c : GridCode) : (aff c : Sph → Sph) = shellSphere c := by
  funext w
  cases w with
  | none => rfl
  | some w => exact aff_pt c w

/-- Prototype coordinates at a spot. -/
def seen : Spot → Sph ≃ₜ Sph
  | .shell c => (aff c).symm
  | _ => Homeomorph.refl _

/-- The window in these coordinates. -/
def view : Spot → Window
  | .shell _ => protoWindow
  | a => a.win

theorem seen_pole (a : Spot) : seen a pole = pole := by
  cases a with
  | shell c => exact (aff c).symm_apply_eq.2 rfl
  | proto => rfl
  | patch U => rfl

theorem shell_window (c : GridCode) (w : ℂ) : shellShift c + ((ringAt c).radius : ℂ) * w ∈ (shellWindow c : Set ℂ) ↔ w ∈ (protoWindow : Set ℂ) := by
  have hr := P557.radius_pos c
  have e : shellShift c + ((ringAt c).radius : ℂ) * w - (ringAt c).center = ((ringAt c).radius : ℂ) * (w - 10) := by
    unfold shellShift; ring
  change (1/2 * (ringAt c).radius < ‖shellShift c + ((ringAt c).radius : ℂ) * w - (ringAt c).center‖ ∧
    ‖shellShift c + ((ringAt c).radius : ℂ) * w - (ringAt c).center‖ < 3 * (ringAt c).radius) ↔ (1/2 < ‖w - 10‖ ∧ ‖w - 10‖ < 3)
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith

theorem seen_inside (a : Spot) (A : Set Sph) : seen a '' A ⊆ onSphere (view a) ↔ A ⊆ onSphere a.win := by
  cases a with
  | shell c =>
    have e : ∀ x : Sph, (aff c).symm x ∈ onSphere protoWindow ↔ x ∈ onSphere (shellWindow c) := by
      intro x
      constructor
      · rintro ⟨w, hw, h⟩
        have h2 : x = aff c (pt w) := ((aff c).symm_apply_eq.1 h.symm)
        rw [h2, aff_pt]; exact ⟨_, (shell_window c w).2 hw, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        have h3 : pt z = aff c (pt ((z - shellShift c) / ((ringAt c).radius : ℂ))) := by
          rw [aff_pt]; congr 1; have := radius_ne c; field_simp; ring
        have h4 : z = shellShift c + ((ringAt c).radius : ℂ) * ((z - shellShift c) / ((ringAt c).radius : ℂ)) := by
          have := radius_ne c; field_simp; ring
        rw [h3, (aff c).symm_apply_apply]
        exact ⟨_, (shell_window c _).1 (h4 ▸ hz), rfl⟩
    rw [image_subset_iff]
    exact ⟨fun h x hx => (e x).1 (h hx), fun h x hx => (e x).2 (h hx)⟩
  | proto => change id '' A ⊆ _ ↔ _; rw [image_id]; rfl
  | patch U => change id '' A ⊆ _ ↔ _; rw [image_id]; rfl

/-- Loops of parity false at a spot. -/
def sys (a : Spot) (J : AuxiliaryField) : WallSystem := mapSystem (seen a) (walls false J)

variable {a : Spot} {S T : WallSystem} {p q : Bool} {k n : ℕ}

theorem map_trace (f : Sph ≃ₜ Sph) (W : S10.Wall) : (mapWall f W).loop.trace = f '' W.loop.trace := P38.loop_map_trace f _

theorem map_left (a : Spot) {W : S10.Wall} (hW : W.Valid) : pole ∈ (mapWall (seen a) W).left ↔ pole ∈ W.left := by
  change pole ∈ (P204.wallImage (seen a) W).left ↔ _
  rw [P204.wallImage_left _ hW]
  constructor
  · rintro ⟨x, hx, h⟩
    rwa [← (seen a).injective (h.trans (seen_pole a).symm)]
  · exact fun h => ⟨pole, h, seen_pole a⟩

theorem pole_off {U : Window} {A : Set Sph} (h : A ⊆ onSphere U) : pole ∉ A := fun h' => by
  obtain ⟨z, -, hz⟩ := h h'
  exact OnePoint.coe_ne_infty z hz

/-- Systems with the same loops in the window have the same loops in the view. -/
theorem match_seen (a : Spot) (h : Match a.win S T) : Match (view a) (mapSystem (seen a) S) (mapSystem (seen a) T) := by
  have key : ∀ {S T : WallSystem}, Match a.win S T → ∀ W, Occurs (mapSystem (seen a) S) W → W.loop.trace ⊆ onSphere (view a) →
      ∃ X, Occurs (mapSystem (seen a) T) X ∧ X.loop.trace = W.loop.trace := by
    intro S T h W hW hV
    obtain ⟨Y, hY, rfl⟩ := (P1206.occurs_map (seen a)).1 hW
    rw [map_trace] at hV
    obtain ⟨X, hX, e⟩ := h.1 Y hY ((seen_inside a _).1 hV)
    exact ⟨_, (P1206.occurs_map (seen a)).2 ⟨X, hX, rfl⟩, by rw [map_trace, map_trace, e]⟩
  exact ⟨key h, key h.symm⟩

/-- **What the coins say.** The number k at the spot a shows the direction in J' of the loop of J with this number: a coin against a reference which J knows. -/
theorem coins_iff (a : Spot) {u : P1759.Frame} (hJ : ValidSystem false (walls false u.1.1.2)) (hJ' : ValidSystem false (walls false u.2.1))
    (h1 : ∀ W, Occurs (walls false u.1.1.2) W → ∃ W', Occurs (walls false u.2.1) W' ∧ W'.loop.trace = W.loop.trace)
    (h2 : ∀ W', Occurs (walls false u.2.1) W' → ∃ W, Occurs (walls false u.1.1.2) W ∧ W'.loop.trace = W.loop.trace) (b : ℕ → Bool) (k : ℕ) :
    (Up (view a) (sys a u.2.1) k ↔ ∃ n, Has (view a) (sys a u.1.1.2) k n ∧ bits (u,b) n = ref (walls false u.1.1.2) n) ∧
      (Dn (view a) (sys a u.2.1) k ↔ ∃ n, Has (view a) (sys a u.1.1.2) k n ∧ bits (u,b) n ≠ ref (walls false u.1.1.2) n) := by
  have vA : ValidSystem false (sys a u.1.1.2) := P1063.mapSystem_valid _ hJ
  have vB : ValidSystem false (sys a u.2.1) := P1063.mapSystem_valid _ hJ'
  have hm : Match (view a) (sys a u.1.1.2) (sys a u.2.1) :=
    match_seen a ⟨fun W hW _ => h1 W hW, fun X hX _ => (h2 X hX).imp fun _ h => ⟨h.1, h.2.symm⟩⟩
  have key : ∀ n, Has (view a) (sys a u.1.1.2) k n → ∃ m X, sys a u.2.1 m = some X ∧ Has (view a) (sys a u.2.1) k m ∧
      (pole ∈ X.left ↔ bits (u,b) n = ref (walls false u.1.1.2) n) := by
    intro n hn
    obtain ⟨Y, hY, hf⟩ := hn.1.1
    obtain ⟨W, hW, rfl⟩ := (P1063.mapSystem_eq_some (seen a)).1 hY
    obtain ⟨W', ⟨m, hm'⟩, e⟩ := h1 W ⟨n, hW⟩
    have hX : sys a u.2.1 m = some (mapWall (seen a) W') := (P1063.mapSystem_eq_some (seen a)).2 ⟨W', hm', rfl⟩
    have vW := (hJ.1 W ⟨n, hW⟩).1
    have vW' := (hJ'.1 W' ⟨m, hm'⟩).1
    have hp : pole ∉ W'.loop.trace := by
      have h3 := hf.1
      rw [map_trace] at h3
      rw [e]; exact pole_off ((seen_inside a _).1 h3)
    refine ⟨m, _, hX, has_move vA vB hm hY hX (by rw [map_trace, map_trace, e]) hn, ?_⟩
    rw [map_left a vW']
    have b1 : bits (u,b) n = decide (W'.left = W.left) := by
      have hs : (walls false u.1.1.2 n).isSome := by rw [hW]; rfl
      unfold bits
      rw [ite_eq_left hs]
      refine decide_eq_decide.2 ⟨?_, fun h => ⟨W, W', hW, ⟨m, hm'⟩, e, h⟩⟩
      rintro ⟨W₁, W₂, e1, e2, e3, e4⟩
      obtain rfl : W₁ = W := Option.some_injective _ (e1.symm.trans hW)
      rwa [← wall_unique hJ' e2 ⟨m, hm'⟩ (e3.trans e.symm)]
    have b2 : ref (walls false u.1.1.2) n = decide (pole ∈ W.left) := by
      refine decide_eq_decide.2 ⟨?_, fun h => ⟨W, hW, h⟩⟩
      rintro ⟨Z, hZ, h⟩
      obtain rfl : Z = W := Option.some_injective _ (hZ.symm.trans hW)
      exact h
    rw [b1, b2, decide_eq_decide, left_iff vW' vW e hp]
    tauto
  have back : ∀ m X, sys a u.2.1 m = some X → Has (view a) (sys a u.2.1) k m → ∃ n, Has (view a) (sys a u.1.1.2) k n ∧
      (pole ∈ X.left ↔ bits (u,b) n = ref (walls false u.1.1.2) n) := by
    intro m X hX hh
    obtain ⟨X', hX', hf⟩ := hh.1.1
    obtain rfl : X' = X := Option.some_injective _ (hX'.symm.trans hX)
    obtain ⟨Y, ⟨n, hY⟩, e⟩ := hm.2 X' ⟨m, hX⟩ hf.1
    have hn := has_move vB vA hm.symm hX hY e.symm hh
    obtain ⟨m', X₂, hX₂, hh', hi⟩ := key n hn
    obtain rfl := hh.loop_unique hh'
    obtain rfl : X₂ = X' := Option.some_injective _ (hX₂.symm.trans hX)
    exact ⟨n, hn, hi⟩
  constructor
  · constructor
    · rintro ⟨m, hh, X, hX, hp⟩
      obtain ⟨n, hn, hi⟩ := back m X hX hh
      exact ⟨n, hn, hi.1 hp⟩
    · rintro ⟨n, hn, hb⟩
      obtain ⟨m, X, hX, hh, hi⟩ := key n hn
      exact ⟨m, hh, X, hX, hi.2 hb⟩
  · constructor
    · rintro ⟨m, hh, X, hX, hp⟩
      obtain ⟨n, hn, hi⟩ := back m X hX hh
      exact ⟨n, hn, fun h => hp (hi.2 h)⟩
    · rintro ⟨n, hn, hb⟩
      obtain ⟨m, X, hX, hh, hi⟩ := key n hn
      exact ⟨m, hh, X, hX, fun h => hb (hi.1 h)⟩

/-- Loops in disjoint windows are different, and a loop has one number. -/
theorem slot_injective {a a' : Spot} {J : AuxiliaryField} {k k' n : ℕ} (h : Has (view a) (sys a J) k n) (h' : Has (view a') (sys a' J) k' n) :
    ¬ Disjoint (a.win : Set ℂ) (a'.win : Set ℂ) := by
  intro hd
  obtain ⟨Y, hY, hf⟩ := h.1.1
  obtain ⟨Y', hY', hf'⟩ := h'.1.1
  obtain ⟨W, hW, rfl⟩ := (P1063.mapSystem_eq_some (seen a)).1 hY
  obtain ⟨W', hW', rfl⟩ := (P1063.mapSystem_eq_some (seen a')).1 hY'
  obtain rfl : W' = W := Option.some_injective _ (hW'.symm.trans hW)
  have h1 := hf.1
  have h2 := hf'.1
  rw [map_trace] at h1 h2
  obtain ⟨x, hx⟩ := P170.trace_nonempty W'.loop
  obtain ⟨z, hz, e⟩ := (seen_inside a _).1 h1 hx
  obtain ⟨z', hz', e'⟩ := (seen_inside a' _).1 h2 hx
  obtain rfl : z = z' := OnePoint.coe_injective (e.trans e'.symm)
  exact hd.le_bot ⟨hz, hz'⟩

end CriticalFK.P1894
