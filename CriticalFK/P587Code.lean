import CriticalFK.P587Path
import CriticalFK.P412Scales

/-! The code and the exact choice of a retained sample (pp.199--200). -/
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators
namespace CriticalFK.P587
open CriticalFK.I01 CriticalFK.S21

/-- Numerical facts about one frame, true for all large sizes. -/
structure Regime {d : ℕ} (f : AddressFrame d) : Prop where
  ratio : 64 ≤ f.scales.R
  time : f.scales.T = (f.horizon : ℝ)
  horizon : 0 < f.horizon
  stride : 1 ≤ f.stride
  shift : f.shift ∈ Set.Ico 0 f.scales.T
  spacing : 0 < f.spacing
  box : f.scales.r f.scales.J ≤ (2*f.scales.R+1 : ℝ) * f.spacing
  grid : ∀ t ∈ f.candidates, (f.spacing : ℤ) ∣ t ∧ 0 ≤ t ∧ t ≤ f.horizon
  small : ∀ j ≤ f.scales.J+1, 1 ≤ f.scales.r j ∧ 0 < f.scales.P j

variable {d : ℕ} {f : AddressFrame d}

theorem Regime.T_pos (h : Regime f) : 0 < f.scales.T := by
  rw [h.time]; exact_mod_cast h.horizon

theorem Regime.R_two (h : Regime f) : 2 ≤ f.scales.R := by have := h.ratio; omega

theorem Regime.log_ratio (h : Regime f) : 1 ≤ f.scales.g := by
  unfold Scales.g
  have h1 : (64 : ℝ) ≤ f.scales.R := by exact_mod_cast h.ratio
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9; linarith

@[simp] theorem depth_base (w : TagTable d f.scales.J) (a : Fin d) :
    w.depth (Fin.castAdd w.links a) = f.scales.J := by
  simp [TagTable.depth, AddressLayout.depth]
@[simp] theorem depth_link (w : TagTable d f.scales.J) (e : Fin w.links) :
    w.depth (Fin.natAdd d e) = (w.link e).1.val := by
  simp [TagTable.depth, AddressLayout.depth, TagTable.layout]

theorem depth_le (w : TagTable d f.scales.J) (e : Fin (d+w.links)) : w.depth e ≤ f.scales.J := by
  refine Fin.addCases (fun a => by simp) (fun a => ?_) e
  rw [depth_link]; exact Nat.lt_succ_iff.1 (w.link a).1.isLt

theorem leaves_base {w : TagTable d f.scales.J} {c : f.Code w} (y : f.Assignment w c) (a : Fin d) :
    (AddressFrame.leavesOf y).time (Fin.castAdd w.links a) = f.baseTime w c a := by
  simp [AddressFrame.leavesOf, ExactAssignment.leaves, AddressFrame.codeLayout, TagTable.layout]

theorem leaves_link {w : TagTable d f.scales.J} {c : f.Code w} (y : f.Assignment w c)
    (e : Fin w.links) : (AddressFrame.leavesOf y).time (Fin.natAdd d e) =
      y.representative c (f.codeLayout w c) f.scales f.shift e := by
  simp [AddressFrame.leavesOf, ExactAssignment.leaves]

/-- A code exists for all leaves with candidate base times. -/
theorem exists_code (h : Regime f) (w : TagTable d f.scales.J) (t : Fin d → ℤ)
    (ht : ∀ a, t a ∈ f.candidates) (G : Leaves (d+w.links)) (hd : G.depth = w.depth)
    (hb : ∀ a, G.time (Fin.castAdd w.links a) = t a)
    (hG : ∀ e, 0 ≤ G.time e ∧ (G.time e : ℝ) ≤ f.scales.T) :
    ∃ c : f.Code w, Encodes c G f.scales f.shift ∧ f.Keep w c ∧ f.baseTime w c = t := by
  obtain ⟨c0,hc0⟩ := (P412.D11_2_Code_of f.scales h.T_pos h.R_two).2.1 _ G f.shift
    h.shift.1 h.shift.2 fun e => ⟨(hG e).1,(hG e).2,by rw [hd]; exact depth_le w e⟩
  have hrJ : 0 < f.scales.r f.scales.J := P404.r_pos h.T_pos h.R_two _
  have hsp : (0 : ℝ) < f.spacing := by exact_mod_cast h.spacing
  let left : Fin d → ℝ := fun a => f.shift + (gridBox f.scales.T f.shift 0 *
    (f.scales.R : ℤ)^f.scales.J + (c0.terminal (Fin.castAdd w.links a)).val : ℤ) * f.scales.r f.scales.J
  have hleft : ∀ a, left a ≤ t a ∧ (t a : ℝ) < left a + f.scales.r f.scales.J := by
    intro a
    have h1 := hc0.2.2.2 (Fin.castAdd w.links a)
    rw [hd, depth_base, hb] at h1
    have h2 : gridBox (f.scales.r f.scales.J) f.shift (t a) =
        gridBox f.scales.T f.shift 0 * (f.scales.R : ℤ)^f.scales.J +
          (c0.terminal (Fin.castAdd w.links a)).val := by rw [h1]; ring
    exact P404.box_bounds hrJ h2
  have hm : ∀ a, ⌈left a / f.spacing⌉ ≤ t a / (f.spacing : ℤ) ∧
      t a / (f.spacing : ℤ) - ⌈left a / f.spacing⌉ < 2*f.scales.R+2 := by
    intro a
    obtain ⟨m,hm⟩ := (h.grid _ (ht a)).1
    have hs0 : (f.spacing : ℤ) ≠ 0 := by exact_mod_cast h.spacing.ne'
    have hq : t a / (f.spacing : ℤ) = m := by rw [hm, Int.mul_ediv_cancel_left _ hs0]
    have hmr : (t a : ℝ) = f.spacing * m := by rw [hm]; push_cast; ring
    obtain ⟨h1,h2⟩ := hleft a
    rw [hq]
    refine ⟨Int.ceil_le.2 ?_, ?_⟩
    · rw [div_le_iff₀ hsp]; linarith
    · have h3 := Int.le_ceil (left a / f.spacing)
      have h4 : (m : ℝ) < left a / f.spacing + (2*f.scales.R+1) := by
        rw [← sub_lt_iff_lt_add, lt_div_iff₀ hsp]
        have := h.box; nlinarith
      have h5 : (m : ℝ) - ⌈left a / f.spacing⌉ < 2*f.scales.R+1 := by linarith
      have h6 : m - ⌈left a / f.spacing⌉ < 2*f.scales.R+1 := by exact_mod_cast h5
      omega
  let c : f.Code w := ⟨c0.terminal, fun _ => 0,
    Fin.addCases (fun a => ⟨(t a / (f.spacing : ℤ) - ⌈left a / f.spacing⌉).toNat, by
      have := hm a; omega⟩) fun _ => ⟨0,by omega⟩⟩
  have hbase : f.baseTime w c = t := by
    funext a
    unfold AddressFrame.baseTime
    simp only [c, Fin.addCases_left]
    change (⌈left a / f.spacing⌉ + ((t a / (f.spacing : ℤ) - ⌈left a / f.spacing⌉).toNat : ℤ)) *
      f.spacing = t a
    rw [Int.toNat_of_nonneg (by have := hm a; omega)]
    rw [add_sub_cancel, Int.ediv_mul_cancel (h.grid _ (ht a)).1]
  refine ⟨c,⟨rfl,rfl,hc0.2.2.1,hc0.2.2.2⟩,⟨?_,?_,?_⟩,hbase⟩
  · have := hc0.2.2.1; rw [hd] at this; exact this
  · intro e; simp [c]
  · intro a; rw [hbase]; exact ht a

/-- The leaves of a sample after the change to representatives. -/
def repLeaves (w : TagTable d f.scales.J) (t : Fin d → ℤ)
    (q : Fin (f.scales.J+1) → Fin d → ℤ) (X : ℤ → Fin 2 → ℤ) : Leaves (d+w.links) :=
  representativeLeaves (f.trueLeaves w t q) (Fin.addCases (fun _ => false) fun _ => true) X
    f.scales f.shift

theorem repLeaves_base (w : TagTable d f.scales.J) (t : Fin d → ℤ)
    (q : Fin (f.scales.J+1) → Fin d → ℤ) (X : ℤ → Fin 2 → ℤ) (a : Fin d) :
    (repLeaves w t q X).time (Fin.castAdd w.links a) = t a := by
  simp [repLeaves, representativeLeaves, AddressFrame.trueLeaves]

/-- The exact choice of a sample: its representatives, its bins, its large moves. -/
theorem exists_choice (h : Regime f) (w : TagTable d f.scales.J) (t : Fin d → ℤ)
    (q : Fin (f.scales.J+1) → Fin d → ℤ) (X : ℤ → Fin 2 → ℤ)
    (ht : ∀ a, t a ∈ f.candidates)
    (hq : ∀ e : Fin w.links, 0 ≤ q (w.link e).1 (w.link e).2 ∧
      (q (w.link e).1 (w.link e).2 : ℝ) ≤ f.scales.T) :
    ∃ c : f.Code w, f.Keep w c ∧ f.baseTime w c = t ∧
      (f.budget w c < f.codeBins w c X ∨ ∃ y : f.Assignment w c,
        y.Valid c (f.codeLayout w c) f.scales f.shift ∧
        AddressFrame.leavesOf y = repLeaves w t q X ∧
        (∀ e, (y.bin e).val = erasureBin (erasureSize X
          (firstTerminalState c (f.codeLayout w c) f.scales f.shift e)
          (lastTerminalState c (f.codeLayout w c) f.scales f.shift f.horizon e)
          (f.scales.P (w.link e).1))) ∧
        (∀ e k, y.forced e = some k → f.scales.P (w.link e).1 < moveSize X k.val) ∧
        ∀ e, firstTerminalState c (f.codeLayout w c) f.scales f.shift e ≤
            q (w.link e).1 (w.link e).2 ∧
          q (w.link e).1 (w.link e).2 ≤
            lastTerminalState c (f.codeLayout w c) f.scales f.shift f.horizon e ∧
          (repLeaves w t q X).time (Fin.natAdd d e) = representative X
            (firstTerminalState c (f.codeLayout w c) f.scales f.shift e)
            (q (w.link e).1 (w.link e).2) (f.scales.P (w.link e).1)) := by
  set F0 := f.trueLeaves w t q with hF0
  set G := repLeaves w t q X with hGdef
  have hT := h.T_pos
  have hR := h.R_two
  have hF0l : ∀ e : Fin w.links, F0.time (Fin.natAdd d e) = q (w.link e).1 (w.link e).2 := by
    intro e; simp [F0, AddressFrame.trueLeaves]
  have hdepth : F0.depth = w.depth := rfl
  have h0 : ∀ e, 0 ≤ F0.time e ∧ (F0.time e : ℝ) ≤ f.scales.T := by
    refine fun e => Fin.addCases (fun a => ?_) (fun a => ?_) e
    · have := (h.grid _ (ht a)).2
      simp only [F0, AddressFrame.trueLeaves, Fin.addCases_left]
      exact ⟨this.1, by rw [h.time]; exact_mod_cast this.2⟩
    · rw [hF0l]; exact hq a
  have hbox : ∀ e, gridBox (f.scales.r (w.depth e)) f.shift (G.time e) =
      gridBox (f.scales.r (w.depth e)) f.shift (F0.time e) := fun e =>
    P404.representative_box F0 _ X f.scales hT hR f.shift e (h0 e).1
  -- the first state of a terminal box is before the exact time
  have hfirst : ∀ e, max 0 ⌈f.shift + gridBox (f.scales.r (w.depth e)) f.shift (F0.time e) *
      f.scales.r (w.depth e)⌉ ≤ F0.time e := fun e =>
    max_le (h0 e).1 (Int.ceil_le.2 (P404.box_bounds (P404.r_pos hT hR _) rfl).1)
  have hG : ∀ e, 0 ≤ G.time e ∧ (G.time e : ℝ) ≤ f.scales.T := by
    intro e
    simp only [G, repLeaves, representativeLeaves]
    split_ifs
    · have := P404.representative_mem X (hfirst e) (f.scales.P (w.depth e))
      exact ⟨(le_max_left _ _).trans this.1, le_trans (by exact_mod_cast this.2) (h0 e).2⟩
    · exact h0 e
  obtain ⟨c,henc,hkeep,hbase⟩ := exists_code h w t ht G rfl (repLeaves_base w t q X) hG
  refine ⟨c,hkeep,hbase,or_iff_not_imp_left.2 fun hbud => ?_⟩
  have hidx : ∀ e : Fin w.links, terminalIndex c (f.codeLayout w c) f.scales f.shift e =
      gridBox (f.scales.r (w.link e).1) f.shift (q (w.link e).1 (w.link e).2 : ℤ) := by
    intro e
    have h1 := henc.2.2.2 (Fin.natAdd d e)
    have h2 := hbox (Fin.natAdd d e)
    change ((c.terminal (Fin.natAdd d e)).val : ℤ) = gridBox (f.scales.r (w.depth (Fin.natAdd d e)))
      f.shift (G.time (Fin.natAdd d e)) - gridBox f.scales.T f.shift 0 *
        (f.scales.R : ℤ)^w.depth (Fin.natAdd d e) at h1
    rw [h2, depth_link, hF0l] at h1
    unfold terminalIndex
    change gridBox f.scales.T f.shift 0 * (f.scales.R : ℤ)^((w.link e).1 : ℕ) + _ = _
    rw [h1]; ring
  have hfs : ∀ e : Fin w.links, firstTerminalState c (f.codeLayout w c) f.scales f.shift e =
      max 0 ⌈f.shift + gridBox (f.scales.r (w.link e).1) f.shift (q (w.link e).1 (w.link e).2 : ℤ) *
        f.scales.r (w.link e).1⌉ := by
    intro e; unfold firstTerminalState; rw [hidx]; rfl
  have hle : ∀ e : Fin w.links, firstTerminalState c (f.codeLayout w c) f.scales f.shift e ≤
      q (w.link e).1 (w.link e).2 := by
    intro e
    have := hfirst (Fin.natAdd d e)
    rw [depth_link, hF0l] at this
    rw [hfs]; exact this
  have hla : ∀ e : Fin w.links, q (w.link e).1 (w.link e).2 ≤
      lastTerminalState c (f.codeLayout w c) f.scales f.shift f.horizon e := by
    intro e
    unfold lastTerminalState
    rw [hidx]
    refine le_min ?_ ?_
    · have := (hq e).2; rw [h.time] at this; exact_mod_cast this
    · have h3 := (P404.box_bounds (U := f.shift) (t := (q (w.link e).1 (w.link e).2 : ℤ))
        (P404.r_pos hT hR (w.link e).1) rfl).2
      have h4 : (q (w.link e).1 (w.link e).2 : ℝ) < ⌈f.shift +
          ((gridBox (f.scales.r (w.link e).1) f.shift (q (w.link e).1 (w.link e).2 : ℤ) : ℤ) + 1 : ℝ) *
            f.scales.r (w.link e).1⌉ := by
        refine lt_of_lt_of_le ?_ (Int.le_ceil _); linarith
      have h5 : q (w.link e).1 (w.link e).2 < ⌈f.shift +
          ((gridBox (f.scales.r (w.link e).1) f.shift (q (w.link e).1 (w.link e).2 : ℤ) : ℤ) + 1 : ℝ) *
            f.scales.r (w.link e).1⌉ := by exact_mod_cast h4
      exact Int.le_sub_one_of_lt h5
  have hrep : ∀ e : Fin w.links, G.time (Fin.natAdd d e) = representative X
      (firstTerminalState c (f.codeLayout w c) f.scales f.shift e)
      (q (w.link e).1 (w.link e).2) (f.scales.P (w.link e).1) := by
    intro e
    rw [hfs]
    have : G.time (Fin.natAdd d e) = representative X (max 0 ⌈f.shift +
      gridBox (f.scales.r (w.depth (Fin.natAdd d e))) f.shift (F0.time (Fin.natAdd d e)) *
        f.scales.r (w.depth (Fin.natAdd d e))⌉) (F0.time (Fin.natAdd d e))
        (f.scales.P (w.depth (Fin.natAdd d e))) := by
      simp [G, repLeaves, representativeLeaves, F0, AddressFrame.trueLeaves]
    rw [this, depth_link, hF0l]
  have hqH : ∀ e : Fin w.links, q (w.link e).1 (w.link e).2 ≤ f.horizon := by
    intro e; have := (hq e).2; rw [h.time] at this; exact_mod_cast this
  have hopt : ∀ e : Fin w.links, ∃ o : Option (Fin f.horizon),
      (match o with
        | none => firstTerminalState c (f.codeLayout w c) f.scales f.shift e
        | some k => (k.val : ℤ)+1) = G.time (Fin.natAdd d e) ∧
      ∀ k, o = some k → firstTerminalState c (f.codeLayout w c) f.scales f.shift e ≤ k.val ∧
        (k.val : ℤ)+1 ≤ q (w.link e).1 (w.link e).2 ∧
        f.scales.P (w.link e).1 < moveSize X k.val := by
    intro e
    rcases representative_cases X (a := firstTerminalState c (f.codeLayout w c) f.scales f.shift e)
      (q := q (w.link e).1 (w.link e).2) (f.scales.P (w.link e).1) with h1 | ⟨k,h1,h2,h3,h4⟩
    · exact ⟨none, by rw [hrep, h1], by simp⟩
    · have hk0 : 0 ≤ k := le_trans (le_max_left _ _) h1
      have hkH := hqH e
      refine ⟨some ⟨k.toNat, by omega⟩, by simp only; rw [hrep, h4]; omega, ?_⟩
      intro k' hk'
      obtain rfl := Option.some.inj hk'
      have e1 : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk0
      simp only [e1]
      exact ⟨h1, by omega, h3⟩
  choose o ho ho' using hopt
  have hsum := not_lt.1 hbud
  unfold AddressFrame.codeBins at hsum
  let y : f.Assignment w c := ⟨o, fun e => ⟨erasureBin (erasureSize X
      (firstTerminalState c (f.codeLayout w c) f.scales f.shift e)
      (lastTerminalState c (f.codeLayout w c) f.scales f.shift f.horizon e)
      (f.scales.P (w.link e).1)), Nat.lt_succ_of_le ((Finset.single_le_sum
        (f := fun e => erasureBin (erasureSize X
          (firstTerminalState c (f.codeLayout w c) f.scales f.shift e)
          (lastTerminalState c (f.codeLayout w c) f.scales f.shift f.horizon e)
          (f.scales.P ((f.codeLayout w c).linkDepth e)))) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ e)).trans hsum)⟩⟩
  have hyrep : ∀ e, y.representative c (f.codeLayout w c) f.scales f.shift e =
      G.time (Fin.natAdd d e) := by
    intro e
    have h1 : y.forced e = o e := rfl
    rw [← ho e]
    unfold ExactAssignment.representative
    rw [h1]
    cases o e <;> rfl
  have hyl : AddressFrame.leavesOf y = G := by
    have h1 : (AddressFrame.leavesOf y).time = G.time := by
      funext e
      refine Fin.addCases (fun a => ?_) (fun a => ?_) e
      · rw [leaves_base, hbase, hGdef, repLeaves_base]
      · rw [leaves_link, hyrep]
    have h2 : (AddressFrame.leavesOf y).depth = G.depth := rfl
    calc AddressFrame.leavesOf y = ⟨(AddressFrame.leavesOf y).time,
          (AddressFrame.leavesOf y).depth⟩ := rfl
      _ = G := by rw [h1,h2]
  refine ⟨y,⟨rfl,rfl,hkeep.1,?_,?_,?_,?_,hsum⟩,hyl,fun e => rfl,fun e k hk => (ho' e k hk).2.2,
    fun e => ⟨hle e,hla e,hrep e⟩⟩
  · intro a
    have := h.grid _ (hkeep.2.2 a)
    exact this.2
  · intro e
    rw [hyrep]
    exact ⟨(hG _).1, by have := (hG (Fin.natAdd d e)).2; rw [h.time] at this; exact_mod_cast this⟩
  · intro e k hk
    have := ho' e k hk
    exact ⟨this.1, this.2.1.trans (hla e)⟩
  · change Encodes c (AddressFrame.leavesOf y) f.scales f.shift
    rw [hyl]; exact henc

end CriticalFK.P587
