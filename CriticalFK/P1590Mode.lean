import CriticalFK.P1193Defs

/-! P1590: modes of a detached disk, finite and limit, without any path: the disk keeps the labels of a window, moved by an affine map. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace CriticalFK.P1590
open I01 P564 P1193

/-- A regular list of labels: `x l` is the label, `I l` says that it is inside. -/
structure Labels (x : ℕ → ℝ) (I : ℕ → Bool) (lo hi : ℝ) : Prop where
  low : 0 ≤ lo
  lt : lo < hi
  high : hi ≤ 1
  out : ∀ l, I l = false → x l = 1
  mem : ∀ l, I l = true → x l ∈ Ioo lo hi
  inj : ∀ l l', I l = true → x l = x l' → l = l'
  dense : ∀ a b, lo ≤ a → a < b → b ≤ hi → ∃ l, I l = true ∧ x l ∈ Ioo a b

def InWin (x : ℕ → ℝ) (I : ℕ → Bool) (w₁ w₂ : ℝ) (l : ℕ) : Prop := I l = true ∧ w₁ < x l ∧ x l < w₂

/-- The label in the detached disk; 1 outside. -/
def val (x : ℕ → ℝ) (I : ℕ → Bool) (w₁ w₂ o J : ℝ) (l : ℕ) : ℝ := if InWin x I w₁ w₂ l then (x l - o) / J else 1

/-- Limit mode of a detached disk which keeps the window `(w₁, w₂)`; the source is at `o`, the length is `J`. -/
def limMode (x : ℕ → ℝ) (I : ℕ → Bool) (lo hi : ℝ) (sg : Bool × Bool) (w₁ w₂ o J : ℝ) : EntryMode × EntryExtra :=
  if max lo w₁ < min hi w₂ then
    ((false, (false, false), (fun l => .inr (val x I w₁ w₂ o J l)),
      fun i => .inr (if val x I w₁ w₂ o J i.unpair.1 ≤ val x I w₁ w₂ o J i.unpair.2 then 0 else 1)),
      (fun l => decide (InWin x I w₁ w₂ l), (max lo w₁ - o) / J, (min hi w₂ - o) / J))
  else ((true, sg, freshMode.2.2), (fun _ => false, 1, 0))

/-- Finite mode, from the slots `p` of the labels in the detached disk of perimeter `j`. -/
def finMode (sg : Bool × Bool) (p : ℕ → Option ℕ) (j : ℕ) : EntryMode :=
  if ∃ l, (p l).isSome then
    (false, (false, false), (fun l => .inr ((p l).elim 1 fun s => (s : ℝ) / j)),
      fun i => .inr (if (p i.unpair.1).getD j ≤ (p i.unpair.2).getD j then 0 else 1))
  else (true, sg, freshMode.2.2)

theorem childMode_eq (n : ℕ) (m : EntryMode) (q : Word) (i : ℕ) :
    childMode n m q i = finMode (signOf q i) (fun j => childSpot q i (slotOf n (m.2.2.1 j))) (P909.sizeAt q i) := rfl

theorem extra_fresh (sg : Bool × Bool) : entryExtra (true, sg, freshMode.2.2) = (fun _ => false, 1, 0) := by
  simp [entryExtra, freshMode, insideLabel, lowLabel, labelOr]

variable {x : ℕ → ℝ} {I : ℕ → Bool} {lo hi w₁ w₂ o J : ℝ} {sg : Bool × Bool}

theorem limMode_reg (hL : Labels x I lo hi) (hJ : 0 < J) (h1 : o ≤ w₁) (h2 : w₂ ≤ o + J) :
    Reg (limMode x I lo hi sg w₁ w₂ o J).1 (limMode x I lo hi sg w₁ w₂ o J).2 := by
  refine .inr ⟨⟨1, one_pos, rfl⟩, ?_⟩
  unfold limMode
  split_ifs with h
  · right
    have e1 := le_max_right lo w₁
    have e1' := le_max_left lo w₁
    have e2 := min_le_right hi w₂
    have e2' := min_le_left hi w₂
    refine ⟨div_nonneg (by linarith) hJ.le, by dsimp only; gcongr, (div_le_one hJ).2 (by linarith), fun l => ?_, fun l l' hl he => ?_, fun a b ha hab hb => ?_⟩
    · by_cases hw : InWin x I w₁ w₂ l
      · right
        refine ⟨decide_eq_true hw, (x l - o) / J, ⟨?_, ?_⟩, by dsimp only; rw [val, ite_eq_left hw]⟩
        · exact div_lt_div_of_pos_right (sub_lt_sub_right (max_lt (hL.mem l hw.1).1 hw.2.1) _) hJ
        · exact div_lt_div_of_pos_right (sub_lt_sub_right (lt_min (hL.mem l hw.1).2 hw.2.2) _) hJ
      · exact .inl ⟨decide_eq_false hw, by dsimp only; rw [val, ite_eq_right hw]⟩
    · have hw : InWin x I w₁ w₂ l := of_decide_eq_true hl
      have he := Sum.inr.inj he
      rw [val, ite_eq_left hw, val] at he
      split_ifs at he with hw'
      · exact hL.inj l l' hw.1 (by have := (div_left_inj' hJ.ne').1 he; linarith)
      · rw [div_eq_one_iff_eq hJ.ne'] at he
        linarith [hw.2.2]
    · dsimp only at ha hb
      rw [div_le_iff₀ hJ] at ha
      rw [le_div_iff₀ hJ] at hb
      obtain ⟨l, h3, h4, h5⟩ := hL.dense (a * J + o) (b * J + o) (by linarith) (by nlinarith) (by linarith)
      have hw : InWin x I w₁ w₂ l := ⟨h3, by linarith, by linarith⟩
      refine ⟨l, decide_eq_true hw, (x l - o) / J, ⟨?_, ?_⟩, by dsimp only; rw [val, ite_eq_left hw]⟩
      · rw [lt_div_iff₀ hJ]; linarith
      · rw [div_lt_iff₀ hJ]; linarith
  · exact .inl rfl

/-- The slots of the labels in the detached disks, and their limits in the unit `k`. -/
structure Fit (k : ℕ → ℕ) (x : ℕ → ℝ) (I : ℕ → Bool) (lo hi w₁ w₂ o J : ℝ) (p : ℕ → ℕ → Option ℕ) (σ : ℕ → ℕ → ℕ)
    (j W₁ W₂ O A B : ℕ → ℝ) : Prop where
  size : Tendsto k atTop atTop
  some : ∀ᶠ n in atTop, ∀ l s, p n l = some s → W₁ n ≤ σ n l ∧ (σ n l : ℝ) < W₂ n ∧ (s : ℝ) = σ n l - O n ∧ A n ≤ σ n l ∧ σ n l ≤ B n ∧ (s : ℝ) < j n
  keep : ∀ᶠ n in atTop, ∀ l, W₁ n ≤ σ n l → (σ n l : ℝ) < W₂ n → (p n l).isSome
  label : ∀ l, I l = true → Tendsto (fun n => (σ n l : ℝ) / k n) atTop (𝓝 (x l))
  out : ∀ l, I l = false → ∀ᶠ n in atTop, p n l = none
  first : Tendsto (fun n => W₁ n / k n) atTop (𝓝 w₁)
  last : Tendsto (fun n => W₂ n / k n) atTop (𝓝 w₂)
  source : Tendsto (fun n => O n / k n) atTop (𝓝 o)
  length : Tendsto (fun n => j n / k n) atTop (𝓝 J)
  low : Tendsto (fun n => A n / k n) atTop (𝓝 lo)
  high : Tendsto (fun n => B n / k n) atTop (𝓝 hi)
  pos : 0 < J
  ne : ∀ l, I l = true → x l ≠ w₁ ∧ x l ≠ w₂
  gap : max lo w₁ ≠ min hi w₂

variable {k : ℕ → ℕ} {p : ℕ → ℕ → Option ℕ} {σ : ℕ → ℕ → ℕ} {W₁ W₂ O A B : ℕ → ℝ} {j : ℕ → ℕ}

theorem lt_of_lim (hk : Tendsto k atTop atTop) {f g : ℕ → ℝ} {y z : ℝ} (hf : Tendsto (fun n => f n / k n) atTop (𝓝 y))
    (hg : Tendsto (fun n => g n / k n) atTop (𝓝 z)) (h : y < z) : ∀ᶠ n in atTop, f n < g n := by
  filter_upwards [hf.eventually_lt hg h, hk.eventually_gt_atTop 0] with n h1 h2
  exact (div_lt_div_iff_of_pos_right (by exact_mod_cast h2)).1 h1

theorem ratio (hk : Tendsto k atTop atTop) {f g : ℕ → ℝ} {y z : ℝ} (hf : Tendsto (fun n => f n / k n) atTop (𝓝 y))
    (hg : Tendsto (fun n => g n / k n) atTop (𝓝 z)) (h : z ≠ 0) : Tendsto (fun n => f n / g n) atTop (𝓝 (y / z)) := by
  refine (hf.div hg h).congr' ((hk.eventually_gt_atTop 0).mono fun n hn => ?_)
  have : (k n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  exact div_div_div_cancel_right₀ this _ _

theorem sub_lim {f g : ℕ → ℝ} {y z : ℝ} (hf : Tendsto (fun n => f n / k n) atTop (𝓝 y))
    (hg : Tendsto (fun n => g n / k n) atTop (𝓝 z)) : Tendsto (fun n => (f n - g n) / k n) atTop (𝓝 (y - z)) :=
  (hf.sub hg).congr fun _ => (sub_div _ _ _).symm

theorem max_lim {f g : ℕ → ℝ} {y z : ℝ} (hf : Tendsto (fun n => f n / k n) atTop (𝓝 y))
    (hg : Tendsto (fun n => g n / k n) atTop (𝓝 z)) : Tendsto (fun n => max (f n) (g n) / k n) atTop (𝓝 (max y z)) :=
  (hf.max hg).congr fun _ => max_div_div_right (Nat.cast_nonneg _) _ _

theorem min_lim {f g : ℕ → ℝ} {y z : ℝ} (hf : Tendsto (fun n => f n / k n) atTop (𝓝 y))
    (hg : Tendsto (fun n => g n / k n) atTop (𝓝 z)) : Tendsto (fun n => min (f n) (g n) / k n) atTop (𝓝 (min y z)) :=
  (hf.min hg).congr fun _ => min_div_div_right (Nat.cast_nonneg _) _ _

section
variable (h : Fit k x I lo hi w₁ w₂ o J p σ (fun n => j n) W₁ W₂ O A B)
include h

/-- A label of the window is kept, and its place converges. -/
theorem Fit.kept {l : ℕ} (hw : InWin x I w₁ w₂ l) : (∀ᶠ n in atTop, ∃ s, p n l = Option.some s ∧ s < j n) ∧
    Tendsto (fun n => (p n l).elim 1 fun s => (s : ℝ) / j n) atTop (𝓝 ((x l - o) / J)) := by
  have h1 := h.label l hw.1
  have h2 : ∀ᶠ n in atTop, ∃ s, p n l = Option.some s ∧ s < j n ∧ (s : ℝ) = σ n l - O n := by
    filter_upwards [h.some, h.keep, lt_of_lim h.size h.first h1 hw.2.1, lt_of_lim h.size h1 h.last hw.2.2] with n g1 g2 g3 g4
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (g2 l g3.le g4)
    obtain ⟨-, -, g5, -, -, g6⟩ := g1 l s hs
    exact ⟨s, hs, by exact_mod_cast g6, g5⟩
  refine ⟨h2.mono fun n ⟨s, h3, h4, _⟩ => ⟨s, h3, h4⟩, (ratio h.size (sub_lim h1 h.source) h.length h.pos.ne').congr' (h2.mono fun n ⟨s, h3, _, h4⟩ => ?_)⟩
  dsimp only; rw [h3, ← h4]; rfl

/-- Every other label is finally lost. -/
theorem Fit.lost {l : ℕ} (hw : ¬ InWin x I w₁ w₂ l) : ∀ᶠ n in atTop, p n l = none := by
  cases hI : I l with
  | false => exact h.out l hI
  | true =>
    have h1 := h.label l hI
    have h2 := h.ne l hI
    have h3 : x l < w₁ ∨ w₂ < x l := by
      by_contra hc
      push Not at hc
      exact hw ⟨hI, lt_of_le_of_ne hc.1 h2.1.symm, lt_of_le_of_ne hc.2 h2.2⟩
    rcases h3 with h3 | h3
    · filter_upwards [h.some, lt_of_lim h.size h1 h.first h3] with n g1 g2
      by_contra hc
      obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 hc
      exact absurd (g1 l s hs).1 (not_le.2 g2)
    · filter_upwards [h.some, lt_of_lim h.size h.last h1 h3] with n g1 g2
      by_contra hc
      obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 hc
      exact lt_asymm (g1 l s hs).2.1 g2

theorem Fit.val_lim (l : ℕ) : Tendsto (fun n => (p n l).elim 1 fun s => (s : ℝ) / j n) atTop (𝓝 (val x I w₁ w₂ o J l)) := by
  unfold val
  split_ifs with hw
  · exact (h.kept hw).2
  · exact tendsto_const_nhds.congr' ((h.lost hw).mono fun n hn => by dsimp only; rw [hn]; rfl)

/-- The bounds of all kept labels. -/
theorem Fit.bounds : ∀ᶠ n in atTop, 0 < (j n : ℝ) ∧ ∀ l s, p n l = Option.some s →
    (max (A n) (W₁ n) - O n) / j n ≤ (s : ℝ) / j n ∧ (s : ℝ) / j n ≤ (min (B n) (W₂ n) - O n) / j n ∧ (s : ℝ) / j n < 1 := by
  filter_upwards [h.some, lt_of_lim h.size (f := fun _ => 0) (y := 0) (by simp) h.length h.pos] with n g1 g2
  refine ⟨g2, fun l s hs => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := g1 l s hs
  refine ⟨?_, ?_, (div_lt_one g2).2 a6⟩
  · gcongr; rw [a3]; exact sub_le_sub_right (max_le a4 a1) _
  · gcongr; rw [a3]; exact sub_le_sub_right (le_min a5 a2.le) _

/-- If the window meets the arc of the labels. -/
theorem Fit.inherits (hL : Labels x I lo hi) (h2 : w₂ ≤ o + J) (h1 : o ≤ w₁) (hgap : max lo w₁ < min hi w₂) (sg' : ℕ → Bool × Bool) :
    Tendsto (fun n => finMode (sg' n) (p n) (j n)) atTop (𝓝 (limMode x I lo hi sg w₁ w₂ o J).1) ∧
    Tendsto (fun n => entryExtra (finMode (sg' n) (p n) (j n))) atTop (𝓝 (limMode x I lo hi sg w₁ w₂ o J).2) := by
  have hJ := h.pos
  -- labels near a place of the window
  have hden : ∀ a b, max lo w₁ ≤ a → a < b → b ≤ min hi w₂ → ∃ l, InWin x I w₁ w₂ l ∧ x l ∈ Ioo a b := fun a b ha hab hb => by
    obtain ⟨l, h3, h4⟩ := hL.dense a b ((le_max_left _ _).trans ha) hab (hb.trans (min_le_left _ _))
    exact ⟨l, ⟨h3, ((le_max_right _ _).trans ha).trans_lt h4.1, h4.2.trans_le (hb.trans (min_le_right _ _))⟩, h4⟩
  obtain ⟨l₀, hl₀, -⟩ := hden _ _ le_rfl hgap le_rfl
  let M : ℕ → EntryMode := fun n => (false, (false, false), (fun l => .inr ((p n l).elim 1 fun s => (s : ℝ) / j n)),
      fun i => .inr (if (p n i.unpair.1).getD (j n) ≤ (p n i.unpair.2).getD (j n) then 0 else 1))
  have hM : ∀ᶠ n in atTop, M n = finMode (sg' n) (p n) (j n) := (h.kept hl₀).1.mono fun n ⟨s, hs, _⟩ => by
    unfold finMode; rw [ite_eq_left ⟨l₀, by rw [hs]; rfl⟩]
  have hlt : ∀ {l}, InWin x I w₁ w₂ l → (x l - o) / J < 1 := fun {l} hw => (div_lt_one hJ).2 (by linarith [hw.2.2])
  have hgt : ∀ {l}, InWin x I w₁ w₂ l → 0 < (x l - o) / J := fun {l} hw => div_pos (by linarith [hw.2.1]) hJ
  unfold limMode
  rw [ite_eq_left hgap]
  constructor
  · refine Tendsto.congr' hM ?_
    refine tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (Tendsto.prodMk_nhds ?_ ?_))
    · exact tendsto_pi_nhds.2 fun l => (continuous_inr.tendsto _).comp (h.val_lim l)
    · refine tendsto_pi_nhds.2 fun i => tendsto_const_nhds.congr' ?_
      set l := i.unpair.1
      set l' := i.unpair.2
      have key : ∀ᶠ n in atTop, ((p n l).getD (j n) ≤ (p n l').getD (j n) ↔ val x I w₁ w₂ o J l ≤ val x I w₁ w₂ o J l') := by
        by_cases hll : l = l'
        · exact .of_forall fun n => by rw [hll]; exact iff_of_true le_rfl le_rfl
        by_cases hw : InWin x I w₁ w₂ l <;> by_cases hw' : InWin x I w₁ w₂ l'
        · have hne : (x l - o) / J ≠ (x l' - o) / J := fun he => hll (hL.inj l l' hw.1 (by have := (div_left_inj' hJ.ne').1 he; linarith))
          have hv : val x I w₁ w₂ o J l = (x l - o) / J := ite_eq_left hw
          have hv' : val x I w₁ w₂ o J l' = (x l' - o) / J := ite_eq_left hw'
          rw [hv, hv']
          rcases lt_or_gt_of_ne hne with hc | hc
          · filter_upwards [(h.kept hw).1, (h.kept hw').1, (h.kept hw).2.eventually_lt (h.kept hw').2 hc, h.bounds] with n ⟨s, g1, _⟩ ⟨s', g2, _⟩ g3 g4
            rw [g1, g2] at g3 ⊢
            have g5 : (s : ℝ) < s' := (div_lt_div_iff_of_pos_right g4.1).1 g3
            exact iff_of_true (by exact_mod_cast g5.le) hc.le
          · filter_upwards [(h.kept hw).1, (h.kept hw').1, (h.kept hw').2.eventually_lt (h.kept hw).2 hc, h.bounds] with n ⟨s, g1, _⟩ ⟨s', g2, _⟩ g3 g4
            rw [g1, g2] at g3 ⊢
            have g5 : (s' : ℝ) < s := (div_lt_div_iff_of_pos_right g4.1).1 g3
            exact iff_of_false (by have : s' < s := by exact_mod_cast g5
                                   simpa using this) (not_le.2 hc)
        · have hv : val x I w₁ w₂ o J l = (x l - o) / J := ite_eq_left hw
          have hv' : val x I w₁ w₂ o J l' = 1 := ite_eq_right hw'
          rw [hv, hv']
          filter_upwards [(h.kept hw).1, h.lost hw'] with n ⟨s, g1, g3⟩ g2
          rw [g1, g2]
          exact iff_of_true g3.le (hlt hw).le
        · have hv : val x I w₁ w₂ o J l = 1 := ite_eq_right hw
          have hv' : val x I w₁ w₂ o J l' = (x l' - o) / J := ite_eq_left hw'
          rw [hv, hv']
          filter_upwards [(h.kept hw').1, h.lost hw] with n ⟨s, g1, g3⟩ g2
          rw [g1, g2]
          exact iff_of_false (not_le.2 g3) (not_le.2 (hlt hw'))
        · have hv : val x I w₁ w₂ o J l = 1 := ite_eq_right hw
          have hv' : val x I w₁ w₂ o J l' = 1 := ite_eq_right hw'
          rw [hv, hv']
          filter_upwards [h.lost hw, h.lost hw'] with n g1 g2
          rw [g1, g2]
          exact iff_of_true le_rfl le_rfl
      filter_upwards [key] with n hn
      exact congrArg Sum.inr (if_congr hn rfl rfl).symm
  · refine Tendsto.congr' (hM.mono fun n hn => congrArg entryExtra hn) ?_
    have hbA := ratio h.size (sub_lim (max_lim h.low h.first) h.source) h.length hJ.ne'
    have hbB := ratio h.size (sub_lim (min_lim h.high h.last) h.source) h.length hJ.ne'
    have hbl : ∀ n, BddBelow (range fun l => lowLabel ((M n).2.2.1 l)) := fun n => ⟨0, by
      rintro _ ⟨l, rfl⟩
      change (0 : ℝ) ≤ if _ then _ else _
      split_ifs with h3
      · exact h3.1.le
      · exact zero_le_one⟩
    have hbu : ∀ n, BddAbove (range fun l => labelOr 0 ((M n).2.2.1 l)) := fun n => ⟨1, by
      rintro _ ⟨l, rfl⟩
      change (if _ then _ else _) ≤ (1 : ℝ)
      split_ifs with h3
      · exact h3.le
      · exact zero_le_one⟩
    refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ ?_)
    · refine tendsto_pi_nhds.2 fun l => tendsto_const_nhds.congr' ?_
      by_cases hw : InWin x I w₁ w₂ l
      · filter_upwards [(h.kept hw).1, h.bounds] with n ⟨s, g1, _⟩ g2
        have g3 := (g2.2 l s g1).2.2
        simp only [M, insideLabel, g1, Option.elim_some]
        rw [decide_eq_true hw, decide_eq_true g3]
      · filter_upwards [h.lost hw] with n g1
        simp only [M, insideLabel, g1, Option.elim_none]
        rw [decide_eq_false hw]; simp
    · refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
      · have ha1 : a < 1 := by
          obtain ⟨l, hw, hl⟩ := hden _ _ le_rfl hgap le_rfl
          refine ha.trans (lt_trans ?_ (hlt hw))
          exact div_lt_div_of_pos_right (by linarith [hl.1]) hJ
        obtain ⟨a', ha', ha''⟩ := exists_between (lt_min ha ha1)
        filter_upwards [hbA.eventually (lt_mem_nhds (ha''.trans_le (min_le_left _ _))), h.bounds] with n g1 g2
        refine ha'.trans_le (le_ciInf fun l => ?_)
        change a' ≤ if _ then _ else _
        split_ifs with h3
        · cases hp : p n l with
          | none => exact (ha''.trans_le (min_le_right _ _)).le
          | some s => exact g1.le.trans (g2.2 l s hp).1
        · exact (ha''.trans_le (min_le_right _ _)).le
      · have ha' : max lo w₁ < min (min hi w₂) (a * J + o) := lt_min hgap (by have := (div_lt_iff₀ hJ).1 ha; linarith)
        obtain ⟨l, hw, hl⟩ := hden _ _ le_rfl ha' (min_le_left _ _)
        have h4 : (x l - o) / J < a := by
          rw [div_lt_iff₀ hJ]; linarith [hl.2.trans_le (min_le_right _ _)]
        filter_upwards [(h.kept hw).2.eventually (gt_mem_nhds h4), (h.kept hw).2.eventually (lt_mem_nhds (hgt hw)),
          (h.kept hw).2.eventually (gt_mem_nhds (hlt hw))] with n g1 g2 g3
        refine (ciInf_le (hbl n) l).trans_lt ?_
        change (if _ then _ else _) < a
        rw [ite_eq_left ⟨g2, g3⟩]; exact g1
    · refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
      · have ha' : max (max lo w₁) (a * J + o) < min hi w₂ := max_lt hgap (by rw [lt_div_iff₀ hJ] at ha; linarith)
        obtain ⟨l, hw, hl⟩ := hden _ _ (le_max_left _ _) ha' le_rfl
        have h4 : a < (x l - o) / J := by
          rw [lt_div_iff₀ hJ]; linarith [(le_max_right _ _).trans_lt hl.1]
        filter_upwards [(h.kept hw).2.eventually (lt_mem_nhds h4), (h.kept hw).2.eventually (gt_mem_nhds (hlt hw))] with n g1 g3
        refine lt_of_lt_of_le ?_ (le_ciSup (hbu n) l)
        change a < if _ then _ else _
        rw [ite_eq_left g3]; exact g1
      · have ha0 : 0 < a := by
          obtain ⟨l, hw, hl⟩ := hden _ _ le_rfl hgap le_rfl
          refine ((hgt hw).trans ?_).trans ha
          exact div_lt_div_of_pos_right (by linarith [hl.2]) hJ
        obtain ⟨a', ha', ha''⟩ := exists_between (max_lt ha ha0)
        filter_upwards [hbB.eventually (gt_mem_nhds ((le_max_left _ _).trans_lt ha')), h.bounds] with n g1 g2
        refine lt_of_le_of_lt (ciSup_le fun l => ?_) ha''
        change (if _ then _ else _) ≤ a'
        split_ifs with h3
        · cases hp : p n l with
          | none => rw [hp] at h3; exact absurd h3 (lt_irrefl _)
          | some s => exact (g2.2 l s hp).2.1.trans g1.le
        · exact ((le_max_right _ _).trans_lt ha').le

/-- If the window misses the arc: a fresh disk. -/
theorem Fit.fresh (hgap : ¬ max lo w₁ < min hi w₂) : ∀ᶠ n in atTop, ∀ l, p n l = none := by
  have h1 : min hi w₂ < max lo w₁ := lt_of_le_of_ne (not_lt.1 hgap) h.gap.symm
  filter_upwards [h.some, lt_of_lim h.size (min_lim h.high h.last) (max_lim h.low h.first) h1] with n g1 g2 l
  by_contra hc
  obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 hc
  obtain ⟨a1, a2, -, a4, a5, -⟩ := g1 l s hs
  exact lt_irrefl _ (((le_min a5 a2.le).trans_lt g2).trans_le (max_le a4 a1))
end

theorem finMode_none {p : ℕ → Option ℕ} (h : ∀ l, p l = none) (j : ℕ) : finMode sg p j = (true, sg, freshMode.2.2) := by
  unfold finMode
  rw [ite_eq_right]
  rintro ⟨l, hl⟩
  rw [h l] at hl; cases hl

theorem fresh_lim {sg' : ℕ → Bool × Bool} (h : ∀ᶠ n in atTop, (∀ l, p n l = none) ∧ sg' n = sg) (hgap : ¬ max lo w₁ < min hi w₂) :
    Tendsto (fun n => finMode (sg' n) (p n) (j n)) atTop (𝓝 (limMode x I lo hi sg w₁ w₂ o J).1) ∧
    Tendsto (fun n => entryExtra (finMode (sg' n) (p n) (j n))) atTop (𝓝 (limMode x I lo hi sg w₁ w₂ o J).2) := by
  unfold limMode
  rw [ite_eq_right hgap]
  exact ⟨tendsto_const_nhds.congr' (h.mono fun n hn => by dsimp only; rw [hn.2, finMode_none hn.1]),
    tendsto_const_nhds.congr' (h.mono fun n hn => by dsimp only; rw [hn.2, finMode_none hn.1, extra_fresh])⟩

theorem Fit.limit (h : Fit k x I lo hi w₁ w₂ o J p σ (fun n => j n) W₁ W₂ O A B) (hL : Labels x I lo hi) (h2 : w₂ ≤ o + J) (h1 : o ≤ w₁)
    {sg' : ℕ → Bool × Bool} (hs : ∀ᶠ n in atTop, sg' n = sg) :
    Tendsto (fun n => finMode (sg' n) (p n) (j n)) atTop (𝓝 (limMode x I lo hi sg w₁ w₂ o J).1) ∧
    Tendsto (fun n => entryExtra (finMode (sg' n) (p n) (j n))) atTop (𝓝 (limMode x I lo hi sg w₁ w₂ o J).2) := by
  by_cases hgap : max lo w₁ < min hi w₂
  · exact h.inherits hL h2 h1 hgap sg'
  · exact fresh_lim ((h.fresh hgap).and hs) hgap

/-- The limit mode is a Borel function of the numbers of the window. -/
theorem measurable_limMode (x : ℕ → ℝ) (I : ℕ → Bool) (lo hi : ℝ) (sg : Bool × Bool) :
    Measurable fun z : ℝ × ℝ × ℝ × ℝ => limMode x I lo hi sg z.1 z.2.1 z.2.2.1 z.2.2.2 := by
  have hw : ∀ l, MeasurableSet {z : ℝ × ℝ × ℝ × ℝ | InWin x I z.1 z.2.1 l} := fun l =>
    (MeasurableSet.const _).inter ((measurableSet_lt measurable_fst measurable_const).inter (measurableSet_lt measurable_const measurable_snd.fst))
  have hv : ∀ l, Measurable fun z : ℝ × ℝ × ℝ × ℝ => val x I z.1 z.2.1 z.2.2.1 z.2.2.2 l := fun l =>
    Measurable.ite (hw l) (by fun_prop) measurable_const
  unfold limMode
  refine Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (Measurable.prodMk ?_ (Measurable.prodMk ?_ (by fun_prop))) measurable_const
  · refine measurable_const.prodMk (measurable_const.prodMk (Measurable.prodMk ?_ ?_))
    · exact measurable_pi_iff.2 fun l => measurable_inr.comp (hv l)
    · exact measurable_pi_iff.2 fun i => measurable_inr.comp (Measurable.ite (measurableSet_le (hv _) (hv _)) measurable_const measurable_const)
  · exact measurable_pi_iff.2 fun l => measurable_to_bool (by
      have : (fun z : ℝ × ℝ × ℝ × ℝ => decide (InWin x I z.1 z.2.1 l)) ⁻¹' {true} = {z | InWin x I z.1 z.2.1 l} := by ext z; simp
      rw [this]; exact hw l)

end CriticalFK.P1590
