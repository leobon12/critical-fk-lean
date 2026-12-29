import CriticalFK.P2178Sample
import CriticalFK.P1579

/-! P2199: what is used of one good sample (`Fine`), for every kind of surface, and the limits of the rims of an entry: of a whole caller from its root (`whole_part`), and of what is left of a caller at a stop, from the active slot (`left_part`).
`follow`, `near_loc`, `loc_some` are those of `P2178Sample` with fewer hypotheses. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2199
open I01 P2178
open P598 (nodeAt sideOf perimOf lifeOf signOf sourceOf kid core BornAt)
open P1823 (Stop)

variable {Ω : Type} [MeasurableSpace Ω]

/-- After N steps of the caller a the slot number n of the rim which is left, counted from the active one down the left side to the target and up the right side, has the label ℓ. -/
def LeftAt (y : RawSurfaceData Ω) (ω : Ω) (j : ℕ) (a : S12.Address) (N n ℓ : ℕ) : Prop :=
  ∃ z, requestState (y.primary.finite j ω) a N = some z ∧ (P656.frameRim z.frame)[n]? = some ℓ

/-- Close slots have close edges, on the whole rim which is left at every time before the end (so also across the target). -/
def Halts (y : RawSurfaceData Ω) (ω : Ω) : Prop :=
  ∀ a p (s : ℝ≥0), ∀ f : ℕ → ℕ, nodeAt (surfaceInput y ω) a = some p → (s : ℝ≥0∞) < lifeOf p → Stop y.primary ω a p 1 f s → Even y ω fun j => LeftAt y ω j a (f j)

/-- What is used of one sample. -/
structure Fine (g : Rule) (y : RawSurfaceData Ω) (ω : Ω) : Prop where
  fit : P1860.Fit y ω
  steps : Steps g y ω
  smooth : Smooth y ω
  halts : Halts y ω
  plenty : Plenty g g (surfaceInput y ω)

variable {g : Rule} {y : RawSurfaceData Ω} {ω : Ω}

theorem Fine.scale (S : Fine g y ω) : Tendsto y.primary.scale atTop atTop := S.fit.sam.fine.base.scale

theorem follow (S : Fine g y ω) (l : List ℕ) : ∀ {a : S12.Address} {s : ℝ≥0} {f : ℕ → ℕ} {p : S12.PrimaryNode} (_ : nodeAt (surfaceInput y ω) a = some p) (_ : Stop y.primary ω a p 1 f s) {k : Fin 2} {c : ℝ} {i : ℕ}
    (_ : Falls g (surfaceInput y ω) (i :: l) a s k c) {n : ℕ → ℕ} (_ : Goes y n c),
    ∀ᶠ j in atTop, ∃ ℓ, SlotAt y ω j a (f j) k (n j) ℓ ∧ (trace y ω j ℓ).Nonempty ∧ trace y ω j ℓ ⊆ cellAt y ω j ((i :: l).foldl kid a) := by
  induction l with
  | nil =>
    rintro a s f p hp hf k c i ⟨T, e, q, k', c', h1, h2, h3, -⟩ n hn
    obtain ⟨n', -, h⟩ := S.steps.eat a s f p hp hf k c i T e q k' c' h1 h2 h3 n hn
    exact h.mono fun j ⟨ℓ, a1, a2, a3, a4⟩ => ⟨ℓ, a1, a3, a4⟩
  | cons i₁ l ih =>
    rintro a s f p hp hf k c i ⟨T, e, q, k', c', h1, h2, h3, h4⟩ n hn
    obtain ⟨n', hn', h⟩ := S.steps.eat a s f p hp hf k c i T e q k' c' h1 h2 h3 n hn
    filter_upwards [h, ih h2 (stop_zero S.fit _ q) h4 hn'] with j ⟨ℓ, a1, a2, a3, a4⟩ ⟨ℓ', b1, b2, b3⟩
    cases slot_one a2 b1
    exact ⟨ℓ, a1, a3, b3⟩

theorem near_loc (S : Fine g y ω) {a : S12.Address} {s : ℝ≥0} {f : ℕ → ℕ} {p : S12.PrimaryNode} (hp : nodeAt (surfaceInput y ω) a = some p) (hf : Stop y.primary ω a p 1 f s) {k : Fin 2} {c : ℝ}
    (hd : Deep g (surfaceInput y ω) a s k c) {z : ST1.Sphere} (hz : z ∈ Loc g (surfaceInput y ω) a s k c) {n : ℕ → ℕ} (hn : Goes y n c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∃ ℓ, SlotAt y ω j a (f j) k (n j) ℓ ∧ (trace y ω j ℓ).Nonempty ∧ ∀ w ∈ trace y ω j ℓ, dist w z < ε := by
  obtain ⟨N, hN⟩ := small S.fit (half_pos hε)
  obtain ⟨l, h1, h2⟩ := hd (N + 1)
  cases l with
  | nil => simp at h1
  | cons i l =>
    filter_upwards [follow S l hp hf h2 hn, cell_core S.fit ((i :: l).foldl kid a) (half_pos hε)] with j ⟨ℓ, a1, a2, a3⟩ h3
    refine ⟨ℓ, a1, a2, fun w hw => ?_⟩
    obtain ⟨u, hu, hd⟩ := h3 w (a3 hw)
    have := hN _ (by rw [foldl_length]; omega) u hu z (hz i l h2)
    linarith [dist_triangle w u z]

theorem loc_some (S : Fine g y ω) {a : S12.Address} {s : ℝ≥0} {f : ℕ → ℕ} {p : S12.PrimaryNode} (hp : nodeAt (surfaceInput y ω) a = some p) (hf : Stop y.primary ω a p 1 f s) {k : Fin 2} {c : ℝ} (hc : 0 ≤ c) :
    (Loc g (surfaceInput y ω) a s k c).Nonempty := by
  have hn := goes_floor S.scale hc
  set n : ℕ → ℕ := fun j => ⌊c * y.primary.scale j⌋₊
  let w : ℕ → ST1.Sphere := fun j => if h : ∃ ℓ u, SlotAt y ω j a (f j) k (n j) ℓ ∧ u ∈ trace y ω j ℓ then h.choose_spec.choose else Classical.arbitrary _
  have hw : ∀ i l, Falls g (surfaceInput y ω) (i :: l) a s k c → ∀ᶠ j in atTop, w j ∈ cellAt y ω j ((i :: l).foldl kid a) := fun i l hl => by
    filter_upwards [follow S l hp hf hl hn] with j ⟨ℓ, a1, ⟨u, hu⟩, a3⟩
    have h : ∃ ℓ u, SlotAt y ω j a (f j) k (n j) ℓ ∧ u ∈ trace y ω j ℓ := ⟨ℓ, u, a1, hu⟩
    have e : w j = h.choose_spec.choose := dite_eq_left h
    rw [e]
    have := h.choose_spec.choose_spec
    exact a3 (slot_one a1 this.1 ▸ this.2)
  obtain ⟨z, -, φ, hφ, hz⟩ := isCompact_univ.tendsto_subseq (x := w) fun _ => mem_univ _
  refine ⟨z, fun i l hl => ?_⟩
  rw [← P2078.core_limit S.fit]
  refine mem_iInter.2 fun m => Metric.mem_closure_iff.2 fun η hη => ?_
  obtain ⟨r, h2, h3, h4⟩ := ((Metric.tendsto_nhds.1 hz η hη).and ((eventually_ge_atTop m).and (hφ.tendsto_atTop.eventually (hw i l hl)))).exists
  exact ⟨w (φ r), mem_iUnion₂.2 ⟨φ r, h3.trans (hφ.id_le r), h4⟩, by rwa [dist_comm]⟩

/-! ### Rims -/

/-- An interface which is a list of slots, numbered from 0. -/
theorem shown_of {F : ℕ → List (ℕ × ℕ)} {S : ℕ → ℕ → ℕ → Prop} {L : ℝ} (h1 : Tendsto (fun j => ((F j).length : ℝ) / y.primary.scale j) atTop (𝓝 L))
    (h2 : ∀ᶠ j in atTop, ∀ n ℓ : ℕ, (ℓ,n) ∈ F j ↔ S j n ℓ) : Shown y F S L :=
  ⟨h1, fun _ _ => h2.mono fun _ h n ℓ _ => ⟨(h n ℓ).1, fun _ => (h n ℓ).2⟩⟩

theorem mem_zip {l : List ℕ} {n ℓ : ℕ} : (ℓ,n) ∈ l.zipIdx ↔ l[n]? = some ℓ := by
  rw [List.mem_zipIdx_iff_getElem?]

/-- The whole rim of a, from its root. -/
theorem whole_part (S : Fine g y ω) {a : S12.Address} {p : S12.PrimaryNode} (hp : nodeAt (surfaceInput y ω) a = some p) {F : ℕ → List (ℕ × ℕ)}
    (hF : Shown y F (fun j => RimAt y ω j a) (perimOf p)) {φ ψ : ℝ} (h0 : 0 ≤ φ) (h1 : φ < ψ) (h2 : ψ < perimOf p) :
    Show y ω F φ ψ = closure {z | ∃ x, φ < x ∧ x < ψ ∧ Named g (surfaceInput y ω) a x z} := by
  have hpos : 0 ≤ perimOf p := (h0.trans h1.le).trans h2.le
  refine part_eq S.scale hF (S.smooth.round a) (P := fun x => {z | Named g (surfaceInput y ω) a x z}) ⟨fun u w a1 a2 a3 => ?_, fun x x0 x1 z hz n hn ε hε => ?_⟩ h0 h1 h2
  · obtain ⟨x, c1, c2, k, c, c3, c4⟩ := S.plenty.round a p hp u w a1 a2 a3
    obtain ⟨z, hz⟩ := loc_some S hp (stop_zero S.fit _ p) (on_pos hpos c3)
    exact ⟨x, ⟨z, p, k, c, hp, c3, c4, hz⟩, c1, c2⟩
  · obtain ⟨p', k, c, c1, c2, c3, hz⟩ := hz
    cases Option.some.inj (hp.symm.trans c1)
    obtain ⟨n', hn', H⟩ := S.steps.turn a p x k c hp x0 x1 c2 n hn
    filter_upwards [H, near_loc S hp (stop_zero S.fit _ p) c3 hz hn' hε] with j ⟨ℓ, a1, a2⟩ ⟨ℓ₁, b1, b2, b3⟩
    cases slot_one a2 b1
    exact ⟨ℓ, a1, b2, b3⟩

/-- The place of the slot at the length x of the rim which is left at the time s, counted from the active slot. -/
def Behind (g : Rule) (v : SurfaceInput) (a : S12.Address) (s : ℝ≥0) (x : ℝ) (z : ST1.Sphere) : Prop :=
  ∃ p, nodeAt v a = some p ∧ ((x < sideOf p 0 s ∧ Deep g v a s 0 x ∧ z ∈ Loc g v a s 0 x) ∨
    (sideOf p 0 s < x ∧ Deep g v a s 1 (sideOf p 0 s + sideOf p 1 s - x) ∧ z ∈ Loc g v a s 1 (sideOf p 0 s + sideOf p 1 s - x)))

theorem rim_length (b : S08.SlotFrame) : (P656.frameRim b).length = b.left.length + b.right.length + 2 := by
  simp [P656.frameRim]; omega

theorem rim_left {b : S08.SlotFrame} {n ℓ m : ℕ} (h : (sideLabels b .left)[n]? = some (ℓ,m)) : (P656.frameRim b)[n]? = some ℓ := by
  unfold sideLabels S08.SlotFrame.sideList at h
  rw [List.getElem?_zipIdx] at h
  obtain ⟨u, h1, h2⟩ := Option.map_eq_some_iff.1 h
  cases h2
  have e : P656.frameRim b = (b.active :: b.left.reverse) ++ b.target :: b.right := rfl
  rw [e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1]
  exact h1

theorem rim_right {b : S08.SlotFrame} {n ℓ m : ℕ} (h0 : 0 < n) (h : (sideLabels b .right)[n]? = some (ℓ,m)) : n ≤ b.right.length ∧ (P656.frameRim b)[(P656.frameRim b).length - n]? = some ℓ := by
  change ((b.active :: b.right.reverse).zipIdx)[n]? = _ at h
  rw [List.getElem?_zipIdx] at h
  obtain ⟨u, h1, h2⟩ := Option.map_eq_some_iff.1 h
  cases h2
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt h0
  rw [Nat.zero_add, List.getElem?_cons_succ] at h1
  have h3 := (List.getElem?_eq_some_iff.1 h1).1
  rw [List.length_reverse] at h3
  rw [List.getElem?_reverse h3] at h1
  refine ⟨by omega, ?_⟩
  have e : P656.frameRim b = (b.active :: b.left.reverse ++ [b.target]) ++ b.right := by simp [P656.frameRim]
  have el : (b.active :: b.left.reverse ++ [b.target]).length = b.left.length + 2 := by simp
  rw [rim_length, e, List.getElem?_append_right (by rw [el]; omega), el, ← h1]
  congr 1; omega

/-- The rim which is left of a at the time s, from the active slot. -/
theorem left_part (S : Fine g y ω) {a : S12.Address} {s : ℝ≥0} {f : ℕ → ℕ} {p : S12.PrimaryNode} (hp : nodeAt (surfaceInput y ω) a = some p) (hs : (s : ℝ≥0∞) < lifeOf p) (hf : Stop y.primary ω a p 1 f s)
    {F : ℕ → List (ℕ × ℕ)} (hF : ∀ᶠ j in atTop, ∃ z, requestState (y.primary.finite j ω) a (f j) = some z ∧ F j = (P656.frameRim z.frame).zipIdx)
    (hL : Tendsto (fun j => ((F j).length : ℝ) / y.primary.scale j) atTop (𝓝 (sideOf p 0 s + sideOf p 1 s))) {φ ψ : ℝ} (h0 : 0 ≤ φ) (h1 : φ < ψ) (h2 : ψ < sideOf p 0 s + sideOf p 1 s) :
    Show y ω F φ ψ = closure {z | ∃ x, φ < x ∧ x < ψ ∧ Behind g (surfaceInput y ω) a s x z} := by
  set Λ := sideOf p 0 s + sideOf p 1 s with hΛ
  have hsh : Shown y F (fun j => LeftAt y ω j a (f j)) Λ := shown_of hL (hF.mono fun j ⟨z, a1, a2⟩ n ℓ => by
    rw [a2, mem_zip]
    exact ⟨fun h => ⟨z, a1, h⟩, fun ⟨z', b1, b2⟩ => by cases a1.symm.trans b1; exact b2⟩)
  refine part_eq S.scale hsh (S.halts a p s f hp hs hf) (P := fun x => {z | Behind g (surfaceInput y ω) a s x z}) ⟨fun u w a1 a2 a3 => ?_, fun x x0 x1 z hz n hn ε hε => ?_⟩ h0 h1 h2
  · rcases lt_or_ge u (sideOf p 0 s) with h | h
    · obtain ⟨c, c1, c2, c3⟩ := S.plenty.side a p s hp hs 0 u (min w (sideOf p 0 s)) a1 (lt_min a2 h) (min_le_right _ _)
      obtain ⟨z, hz⟩ := loc_some S (k := 0) hp hf (a1.trans c1.le)
      exact ⟨c, ⟨z, p, hp, .inl ⟨c2.trans_le (min_le_right _ _), c3, hz⟩⟩, c1, c2.trans_le (min_le_left _ _)⟩
    · obtain ⟨c, c1, c2, c3⟩ := S.plenty.side a p s hp hs 1 (Λ - w) (Λ - u) (by linarith) (by linarith) (by linarith)
      obtain ⟨z, hz⟩ := loc_some S (k := 1) hp hf (c := c) (by linarith)
      exact ⟨Λ - c, ⟨z, p, hp, .inr ⟨by linarith, by rwa [← hΛ, sub_sub_cancel], by rwa [← hΛ, sub_sub_cancel]⟩⟩, by linarith, by linarith⟩
  · obtain ⟨p', c1, ⟨c2, c3, hz⟩ | ⟨c2, c3, hz⟩⟩ := hz <;> cases Option.some.inj (hp.symm.trans c1)
    · filter_upwards [near_loc S hp hf c3 hz hn hε] with j ⟨ℓ, ⟨z', b1, b2⟩, b3, b4⟩
      exact ⟨ℓ, ⟨z', b1, rim_left b2⟩, b3, b4⟩
    · rw [← hΛ] at c3 hz
      have hm : Goes y (fun j => (F j).length - n j) (Λ - x) := by
        refine (hL.sub hn).congr' ?_
        filter_upwards [hL.eventually_const_lt x1 |>.and (hn.eventually_lt_const (show x < (x + Λ) / 2 by linarith)), hL.eventually_const_lt (show (x + Λ) / 2 < Λ by linarith), S.scale.eventually_gt_atTop 0] with j ⟨_, k1⟩ k2 k3
        have : n j ≤ (F j).length := by
          have := (div_lt_div_iff_of_pos_right k3).1 (k1.trans k2)
          exact_mod_cast this.le
        rw [Nat.cast_sub this, sub_div]
      filter_upwards [near_loc S hp hf c3 hz hm hε, hF, hm.eventually_const_lt (show 0 < Λ - x by linarith)] with j ⟨ℓ, ⟨z', b1, b2⟩, b3, b4⟩ ⟨z₁, b5, b6⟩ b7
      cases b1.symm.trans b5
      have h7 : 0 < (F j).length - n j := by
        by_contra h
        rw [Nat.eq_zero_of_not_pos h] at b7; simp at b7
      obtain ⟨-, h8⟩ := rim_right h7 b2
      have h9 : (F j).length = (P656.frameRim z'.frame).length := by rw [b6, List.length_zipIdx]
      refine ⟨ℓ, ⟨z', b1, ?_⟩, b3, b4⟩
      rwa [← h9, Nat.sub_sub_self (by omega)] at h8

end CriticalFK.P2199
