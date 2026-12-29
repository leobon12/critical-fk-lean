import CriticalFK.P2255Tree
import CriticalFK.P2255Law
import CriticalFK.P2180Defs

/-! P2255, part 4, the tree in the limit: **any two places of two callers are far** (`far_ev`), for w a small multiple of the scale. The offsets on a line of children are finitely many sequences, their limits are integer combinations of the lengths of the rims above the present caller,
and the length of this caller is none of them (`P2255Law.rims_new`); so the hypothesis `Wide` of `P2255Tree` holds from some size on. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2255
open I01 S08 P1644
open P873 (child)
open P865 (Under)
open P2180 (Lim)
open P2253 (Place Born born_ev nice_ev)
open S48 (sideAddress)

/-- From some size on, for all w up to a small multiple of the scale. -/
def Soon (P : ℕ → ℝ) (p : ℕ → ℕ → Prop) : Prop := ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ w : ℕ, (w : ℝ) ≤ δ * P j → p j w

variable {P : ℕ → ℝ} {p q : ℕ → ℕ → Prop}

theorem Soon.of (h : ∀ᶠ j in atTop, ∀ w, p j w) : Soon P p := ⟨1, one_pos, h.mono fun _ h w _ => h w⟩

theorem Soon.mono (h : Soon P p) (H : ∀ j w, p j w → q j w) : Soon P q := by
  obtain ⟨δ, d, h⟩ := h
  exact ⟨δ, d, h.mono fun j h w hw => H j w (h w hw)⟩

theorem Soon.and (hP : Tendsto P atTop atTop) (h : Soon P p) (h' : Soon P q) : Soon P fun j w => p j w ∧ q j w := by
  obtain ⟨δ, d, h⟩ := h
  obtain ⟨δ', d', h'⟩ := h'
  refine ⟨min δ δ', lt_min d d', ?_⟩
  filter_upwards [h, h', hP.eventually_gt_atTop 0] with j k k' k0 w hw
  exact ⟨k w (hw.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) k0.le)), k' w (hw.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) k0.le))⟩

theorem Soon.list (hP : Tendsto P atTop atTop) {ι : Type} {r : ι → ℕ → ℕ → Prop} (F : List ι) (h : ∀ i ∈ F, Soon P (r i)) : Soon P fun j w => ∀ i ∈ F, r i j w := by
  induction F with
  | nil => exact .of (.of_forall fun _ _ _ h => by cases h)
  | cons i F ih =>
    refine ((h i (by simp)).and hP (ih fun k hk => h k (by simp [hk]))).mono fun j w ⟨a, b⟩ k hk => ?_
    rcases List.mem_cons.1 hk with rfl | hk
    exacts [a, b k hk]

/-- A sequence of the order of the scale. -/
theorem Soon.gap (hP : Tendsto P atTop atTop) {y : ℕ → ℤ} {l : ℝ} (h : Lim P y l) (hl : l ≠ 0) : Soon P fun j w => (w : ℤ) < |y j| := by
  have h0 := abs_pos.2 hl
  refine ⟨|l| / 2, half_pos h0, ?_⟩
  filter_upwards [(show Tendsto _ _ _ from h).abs.eventually_const_lt (half_lt_self h0), hP.eventually_gt_atTop 0] with j k k0 w hw
  rw [abs_div, abs_of_pos k0, lt_div_iff₀ k0] at k
  have : (w : ℝ) < |(y j : ℝ)| := hw.trans_lt k
  exact_mod_cast this

theorem Lim.add' {y y' : ℕ → ℤ} {l l' : ℝ} (h : Lim P y l) (h' : Lim P y' l') : Lim P (fun j => y j + y' j) (l + l') :=
  (Tendsto.add h h').congr fun j => by push_cast; ring

theorem Lim.sub' {y y' : ℕ → ℤ} {l l' : ℝ} (h : Lim P y l) (h' : Lim P y' l') : Lim P (fun j => y j - y' j) (l - l') :=
  (Tendsto.sub h h').congr fun j => by push_cast; ring

/-! ### Finitely many offsets -/

/-- Offsets with their limits. -/
abbrev Fam := List ((ℕ → ℤ) × ℝ)

def offs (F : Fam) (j : ℕ) : Set ℤ := {c | ∃ q ∈ F, c = q.1 j}

def next (F : Fam) (r : ℕ → ℤ) (ℓ : ℝ) : Fam := F.flatMap fun q => [q, (fun j => q.1 j + r j, q.2 + ℓ), (fun j => q.1 j - r j, q.2 - ℓ)]

theorem offs_next (F : Fam) (r : ℕ → ℤ) (ℓ : ℝ) (j : ℕ) : offs (next F r ℓ) j = grow (offs F j) (r j) := by
  ext c
  simp only [offs, next, grow, mem_ofPred_eq, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨q, ⟨q', h, rfl | rfl | rfl⟩, rfl⟩
    exacts [⟨_, ⟨_, h, rfl⟩, .inl rfl⟩, ⟨_, ⟨_, h, rfl⟩, .inr (.inl rfl)⟩, ⟨_, ⟨_, h, rfl⟩, .inr (.inr rfl)⟩]
  · rintro ⟨c₁, ⟨q, h, rfl⟩, rfl | rfl | rfl⟩
    exacts [⟨_, ⟨q, h, .inl rfl⟩, rfl⟩, ⟨_, ⟨q, h, .inr (.inl rfl)⟩, rfl⟩, ⟨_, ⟨q, h, .inr (.inr rfl)⟩, rfl⟩]

/-- The offsets converge, with limits in V. -/
def Tends (P : ℕ → ℝ) (V : Submodule ℤ ℝ) (F : Fam) : Prop := ∀ q ∈ F, Lim P q.1 q.2 ∧ q.2 ∈ V

theorem Tends.next {V V' : Submodule ℤ ℝ} {F : Fam} (h : Tends P V F) (hV : V ≤ V') {r : ℕ → ℤ} {ℓ : ℝ} (hr : Lim P r ℓ) (hℓ : ℓ ∈ V') : Tends P V' (next F r ℓ) := by
  intro q hq
  simp only [P2255.next, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hq
  obtain ⟨q', h', rfl | rfl | rfl⟩ := hq <;> obtain ⟨h1, h2⟩ := h _ h'
  exacts [⟨h1, hV h2⟩, ⟨Lim.add' h1 hr, V'.add_mem (hV h2) hℓ⟩, ⟨Lim.sub' h1 hr, V'.sub_mem (hV h2) hℓ⟩]

def one : Fam := [(fun _ => 0, 0)]

theorem offs_one (j : ℕ) : offs one j = {0} := by ext c; simp [offs, one]

theorem tends_one (V : Submodule ℤ ℝ) : Tends P V one := fun q hq => by
  obtain rfl := List.mem_singleton.1 hq
  exact ⟨by simp [Lim], V.zero_mem⟩

/-- **No offset is cancelled by a rim whose length is new.** -/
theorem wide_ev (hP : Tendsto P atTop atTop) {V : Submodule ℤ ℝ} {F : Fam} (h : Tends P V F) {r : ℕ → ℤ} {ℓ : ℝ} (hr : Lim P r ℓ) (h0 : 0 < ℓ) (hℓ : ℓ ∉ V) :
    Soon P fun j w => Wide w (offs F j) (r j) := by
  have h1 : Soon P fun j w => (w : ℤ) < r j := by
    obtain ⟨δ, d, k⟩ := Soon.gap hP hr h0.ne'
    refine ⟨δ, d, ?_⟩
    filter_upwards [k, (show Tendsto _ _ _ from hr).eventually_const_lt h0, hP.eventually_gt_atTop 0] with j k1 k2 k3 w hw
    have : (0 : ℝ) < r j := by rwa [lt_div_iff₀ k3, zero_mul] at k2
    have : 0 < r j := by exact_mod_cast this
    have := k1 w hw
    rwa [abs_of_pos ‹0 < r j›] at this
  refine (h1.and hP (Soon.list hP F fun q hq => ((Soon.gap hP (Lim.add' (h q hq).1 hr) ?_).and hP (Soon.gap hP (Lim.sub' (h q hq).1 hr) ?_)))).mono ?_
  · exact fun e => hℓ (by rw [show ℓ = -q.2 by linarith]; exact V.neg_mem (h q hq).2)
  · exact fun e => hℓ (by rw [show ℓ = q.2 by linarith]; exact (h q hq).2)
  · rintro j w ⟨a, b⟩
    exact ⟨a, fun c ⟨q, hq, e⟩ => e ▸ b q hq⟩

/-! ### Lines of children -/

theorem child_side (s : Bool) (a : List ℕ) (n : ℕ) : child (sideAddress s a) n = sideAddress s (a ++ [n]) := by rw [P2231.side_child, P2066.kid_child]

theorem under_side {s : Bool} {a : List ℕ} {l : S12.Address} (h : Under (sideAddress s a) l) : ∃ t, l = sideAddress s (a ++ t) := by
  induction h with
  | refl => exact ⟨[], by simp⟩
  | tail _ h ih =>
    obtain ⟨t, rfl⟩ := ih
    obtain ⟨i, rfl⟩ := h
    exact ⟨t ++ [i], by rw [child_side, List.append_assoc]⟩

theorem upto_mono (L : PrimaryLimit) (s : Bool) {a b : List ℕ} (h : a <+: b) : upto L s a ≤ upto L s b := by
  obtain ⟨t, rfl⟩ := h
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  refine ⟨⟨i, by have := i.2; simp; omega⟩, ?_⟩
  dsimp only
  rw [List.take_append_of_le_length (Nat.lt_succ_iff.1 i.2)]

theorem mem_upto (L : PrimaryLimit) (s : Bool) (a : List ℕ) : rimAt L (sideAddress s a) ∈ upto L s a :=
  Submodule.subset_span ⟨Fin.last _, by simp⟩

section limit
variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω}

theorem rl_eq (x : PalmSample) (g : S12.Address) : rl x g = (P594.diskPerimeter g x : ℤ) := by
  unfold rl P594.diskPerimeter
  cases h : finiteCaller x g <;> simp [P656.boundary_length]

theorem rl_lim (S : P1860.Fit y ω) (g : S12.Address) : Lim y.primary.scale (fun j => rl (y.primary.finite j ω) g) (rimAt (y.primary.limit ω) g) := by
  refine (P1860.perim_limit S.sam.fine g).congr fun j => ?_
  dsimp only
  rw [rl_eq, Int.cast_natCast]

theorem rim_pos (S : P1860.Fit y ω) (g : S12.Address) : 0 < rimAt (y.primary.limit ω) g := by
  obtain ⟨v, hv, hg⟩ := P964.present S.sam.typ.conv.good g
  unfold rimAt
  rw [hv]; exact hg.start

theorem busy_ev (S : P1860.Fit y ω) (hF : ∀ A, NodeTyp (P1160.val (y.primary.limit ω) A)) (g : S12.Address) : ∀ᶠ j in atTop, Busy (y.primary.finite j ω) g := by
  obtain ⟨δ, d0, h⟩ := nice_ev S hF g
  filter_upwards [h, S.sam.fine.base.scale.eventually_gt_atTop 0] with j k k0
  obtain ⟨n, c, h1, h2, h3, -⟩ := k 0 (by simpa using (mul_pos d0 k0).le)
  exact ⟨n, c, h1, h2, h3⟩

/-- **A line of children**, with converging offsets. -/
theorem line_ev (S : P1860.Fit y ω) (hF : ∀ A, NodeTyp (P1160.val (y.primary.limit ω) A)) {s : Bool}
    (hG : ∀ (a : List ℕ) (n : ℕ), rimAt (y.primary.limit ω) (sideAddress s (a ++ [n])) ∉ upto (y.primary.limit ω) s a) (a : List ℕ) (k : ℕ) (t : List ℕ) :
    ∃ F : Fam, Tends y.primary.scale (upto (y.primary.limit ω) s (a ++ k :: t).dropLast) F ∧ Soon y.primary.scale fun j w =>
      Line (y.primary.finite j ω) w (grow {0} (rl (y.primary.finite j ω) (sideAddress s a))) (child (sideAddress s a) k) (offs F j) (sideAddress s (a ++ k :: t)) := by
  have hP := S.sam.fine.base.scale
  induction t using List.reverseRecOn with
  | nil =>
    refine ⟨next one (fun j => rl (y.primary.finite j ω) (sideAddress s a)) (rimAt (y.primary.limit ω) (sideAddress s a)), ?_, .of (.of_forall fun j w => ?_)⟩
    · rw [List.dropLast_concat]
      exact (tends_one _).next le_rfl (rl_lim S _) (mem_upto _ _ _)
    · rw [offs_next, offs_one, ← child_side]; exact .refl
  | append_singleton t n ih =>
    obtain ⟨F, h1, h2⟩ := ih
    have e : a ++ k :: (t ++ [n]) = (a ++ k :: t) ++ [n] := by simp
    have ne : a ++ k :: t ≠ [] := by simp
    set g := a ++ k :: t with hg
    have new : rimAt (y.primary.limit ω) (sideAddress s g) ∉ upto (y.primary.limit ω) s g.dropLast := by
      have := hG g.dropLast (g.getLast ne)
      rwa [List.dropLast_append_getLast] at this
    refine ⟨next F (fun j => rl (y.primary.finite j ω) (sideAddress s g)) (rimAt (y.primary.limit ω) (sideAddress s g)), ?_, ?_⟩
    · rw [e, List.dropLast_concat]
      exact h1.next (upto_mono _ _ (List.dropLast_prefix _)) (rl_lim S _) (mem_upto _ _ _)
    · refine ((h2.and hP (wide_ev hP h1 (rl_lim S _) (rim_pos S _) new)).and hP (.of (((busy_ev S hF (sideAddress s g)).and (born_ev S (sideAddress s g) n)).mono fun _ h _ => h))).mono ?_
      rintro j w ⟨⟨k1, k2⟩, k3, k4⟩
      rw [offs_next, e, ← child_side]
      exact .tail k1 k3 k2 k4

/-- **Any two places are far**, for small w. -/
theorem far_ev (S : P1860.Fit y ω) (hF : ∀ A, NodeTyp (P1160.val (y.primary.limit ω) A))
    (hG : ∀ (s : Bool) (a : List ℕ) (n : ℕ), rimAt (y.primary.limit ω) (sideAddress s (a ++ [n])) ∉ upto (y.primary.limit ω) s a) (a l : S12.Address) :
    Soon y.primary.scale fun j w => ∀ X Y, Place (y.primary.finite j ω) a X → Place (y.primary.finite j ω) l Y → Far w univ X Y := by
  have hP := S.sam.fine.base.scale
  have wide0 : ∀ g, Soon y.primary.scale fun j w => Wide w {0} (rl (y.primary.finite j ω) g) := fun g => by
    have := wide_ev (V := ⊥) hP (tends_one _) (rl_lim S g) (rim_pos S g) (by simpa using (rim_pos S g).ne')
    simpa only [offs_one] using this
  have busy : ∀ g, Soon y.primary.scale fun j _ => Busy (y.primary.finite j ω) g := fun g => .of ((busy_ev S hF g).mono fun _ h _ => h)
  have below : ∀ a l, P594.Above a l → Soon y.primary.scale fun j w => ∀ X Y, Place (y.primary.finite j ω) a X → Place (y.primary.finite j ω) l Y → Far w univ X Y := fun a l h => by
    obtain ⟨k, hk⟩ := P2253.above_way h
    obtain ⟨s, c, rfl⟩ : ∃ s c, sideAddress s c = a := ⟨_, _, P661.sideAddress_sideOf a⟩
    rw [child_side] at hk
    obtain ⟨t, rfl⟩ := under_side hk
    rw [List.append_assoc, List.singleton_append]
    obtain ⟨F, h1, h2⟩ := line_ev S hF (hG s) c k t
    have new : rimAt (y.primary.limit ω) (sideAddress s (c ++ k :: t)) ∉ upto (y.primary.limit ω) s (c ++ k :: t).dropLast := by
      have := hG s (c ++ k :: t).dropLast ((c ++ k :: t).getLast (by simp))
      rwa [List.dropLast_append_getLast] at this
    refine ((((busy (sideAddress s c)).and hP (wide0 (sideAddress s c))).and hP (h2.and hP (wide_ev hP h1 (rl_lim S _) (rim_pos S _) new))).and hP
      ((busy (sideAddress s (c ++ k :: t))).and hP (.of ((born_ev S (sideAddress s c) k).mono fun _ h _ => h)))).mono ?_
    rintro j w ⟨⟨⟨k1, k2⟩, k3, k4⟩, k5, k6⟩ X Y p p'
    exact two_below k1 k2 k6 k3 k5 k4 p p'
  by_cases e : a = l
  · subst e
    exact ((busy a).and hP (wide0 a)).mono fun j w ⟨h1, h2⟩ X Y p p' => two_same h1 h2 p p'
  by_cases h : P594.Above a l
  · exact below a l h
  by_cases h' : P594.Above l a
  · exact (below l a h').mono fun j w k X Y p p' => (k Y X p' p).symm
  exact ((busy a).and hP (busy l)).mono fun j w ⟨h1, h2⟩ X Y p p' => two_apart h1 h2 e h h' p p'

end limit
end CriticalFK.P2255
