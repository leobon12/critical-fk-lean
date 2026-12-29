import CriticalFK.P2286Goal
import CriticalFK.P1644Fine
import CriticalFK.I01StandardPaths

/-! P2287, part 1: a node in another unit. If p' is p in the unit r up to the area (`Like`), all heights, positions and minima of p' are those of p divided by r, at the cuts divided by r (`Mate`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical Pointwise
namespace CriticalFK.P2287
open I01 P2069 P1995 P598 P2067 P1645 P2114
open P1153 (path)

/-- p' is p in the unit r, but for the area. -/
structure Like (r : ℝ) (p p' : S12.PrimaryNode) : Prop where
  pos : 0 < r
  sign : p'.2.1 = p.2.1
  source : sourceOf p' = sourceOf p
  path : path p' = convertPath r (path p)

theorem like_of {r : ℝ} (hr : 0 < r) {p p' : S12.PrimaryNode} (h : P1899.noArea p' = P1899.noArea (convertNode r p)) : Like r p p' where
  pos := hr
  sign := congrArg (fun x => x.2.1) h
  source := congrArg (fun x => x.2.2.2.1) h
  path := congrArg (fun x => x.2.2.2.2.2.2.1) h

/-- c' is the cut c in the unit r. -/
def Mate (r : ℝ) (c c' : Cut) : Prop := (c'.1 : ℝ) = c.1 / r ∧ c'.2 = c.2

variable {r : ℝ} {p p' : S12.PrimaryNode} {c d c' d' : Cut}

theorem Mate.time (hr : 0 < r) (M : Mate r c c') : Real.toNNReal r * c'.1 = c.1 := by
  apply NNReal.coe_injective
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hr.le, M.1, mul_div_cancel₀ _ hr.ne']

theorem Mate.le (hr : 0 < r) (M : Mate r c c') (N : Mate r d d') : Le c' d' ↔ Le c d := by
  have h1 : c'.1 < d'.1 ↔ c.1 < d.1 := by rw [← NNReal.coe_lt_coe, M.1, N.1, div_lt_div_iff_of_pos_right hr, NNReal.coe_lt_coe]
  have h2 : c'.1 = d'.1 ↔ c.1 = d.1 := by rw [← NNReal.coe_inj, M.1, N.1, div_left_inj' hr.ne', NNReal.coe_inj]
  unfold Le
  rw [h1, h2, M.2, N.2]

theorem Like.val (H : Like r p p') (s : F14.Side) (t : ℝ≥0) : sideVal (P1153.path p') s t = sideVal (P1153.path p) s (Real.toNNReal r * t) / r := by
  unfold sideVal
  rw [H.path, P597.convertPath_apply r H.pos, div_eq_inv_mul]
  rfl

theorem Like.dil (H : Like r p p') (s : F14.Side) : P1644.Dil r⁻¹ (Real.toNNReal r) (sideVal (P1153.path p) s) (sideVal (P1153.path p') s) where
  pos := inv_pos.2 H.pos
  cpos := Real.toNNReal_pos.2 H.pos
  eq t := by rw [H.val, div_eq_inv_mul]
  reg := cadlag_scalar _ _

theorem Like.left (H : Like r p p') (s : F14.Side) (t : ℝ≥0) : Function.leftLim (sideVal (P1153.path p') s) t = Function.leftLim (sideVal (P1153.path p) s) (Real.toNNReal r * t) / r := by
  rw [(H.dil s).left, div_eq_inv_mul]

theorem Like.sideAt (H : Like r p p') (s : F14.Side) (M : Mate r c c') : sideVal (P1153.path p') s c'.1 = sideVal (P1153.path p) s c.1 / r := by rw [H.val, M.time H.pos]

theorem Like.valAt (H : Like r p p') (s : F14.Side) (M : Mate r c c') : valAt (P1153.path p') s c' = valAt (P1153.path p) s c / r := by
  unfold P2114.valAt
  rw [M.2]
  split_ifs
  · exact H.sideAt s M
  · rw [H.left, M.time H.pos]

theorem Like.lowSet (H : Like r p p') (s : F14.Side) (M : Mate r c c') (N : Mate r d d') : lowSet (P1153.path p') s c' d' = r⁻¹ • lowSet (P1153.path p) s c d := by
  have hr := H.pos
  have hk : 0 < Real.toNNReal r := Real.toNNReal_pos.2 hr
  have e1 := M.time hr
  have e2 := N.time hr
  ext x
  rw [mem_smul_set]
  constructor
  · rintro (⟨t, h1, h2, h3, rfl⟩ | ⟨h1, h2, rfl⟩)
    · refine ⟨_, Or.inl ⟨Real.toNNReal r * t, ?_, ?_, fun h => ?_, rfl⟩, ?_⟩
      · rw [← e1]; gcongr
      · rw [← e2]; gcongr
      · rw [← N.2]; exact h3 (mul_left_cancel₀ hk.ne' (h.trans e2.symm))
      · rw [H.val, smul_eq_mul, div_eq_inv_mul]
    · refine ⟨_, Or.inr ⟨M.2 ▸ h1, ?_, rfl⟩, ?_⟩
      · rw [← e1, ← e2]; gcongr
      · rw [H.left, e1, smul_eq_mul, div_eq_inv_mul]
  · rintro ⟨_, ⟨t, h1, h2, h3, rfl⟩ | ⟨h1, h2, rfl⟩, rfl⟩
    · have et : Real.toNNReal r * (t / Real.toNNReal r) = t := mul_div_cancel₀ _ hk.ne'
      refine Or.inl ⟨t / Real.toNNReal r, ?_, ?_, fun h => ?_, ?_⟩
      · rw [le_div_iff₀' hk, e1]; exact h1
      · rw [div_le_iff₀' hk, e2]; exact h2
      · rw [N.2]; exact h3 (by rw [← et, h, e2])
      · rw [H.val, et, smul_eq_mul, div_eq_inv_mul]
    · refine Or.inr ⟨M.2.trans h1, ?_, ?_⟩
      · rw [← e1, ← e2] at h2; exact le_of_mul_le_mul_left h2 hk
      · rw [H.left, e1, smul_eq_mul, div_eq_inv_mul]

theorem Like.low (H : Like r p p') (s : F14.Side) (M : Mate r c c') (N : Mate r d d') : lowLim (P1153.path p') s c' d' = lowLim (P1153.path p) s c d / r := by
  unfold lowLim
  rw [H.lowSet s M N, Real.sInf_smul_of_nonneg (inv_nonneg.2 H.pos.le), smul_eq_mul, div_eq_inv_mul]

/-! Lengths and positions on the rim. -/

theorem Like.start (H : Like r p p') (k : Fin 2) : sideOf p' k 0 = sideOf p k 0 / r := by
  show P1153.path p' 0 k = P1153.path p 0 k / r
  rw [H.path, P597.convertPath_apply r H.pos, mul_zero, div_eq_inv_mul]
  rfl

theorem Like.perim (H : Like r p p') : perimOf p' = perimOf p / r := by
  unfold perimOf
  rw [H.start, H.start, add_div]

theorem Like.src (H : Like r p p') : srcOf p' = srcOf p / r := by
  unfold srcOf
  rw [H.source, H.perim, mul_div_assoc]

theorem Like.aim (H : Like r p p') : aimOf p' = aimOf p / r := by
  unfold aimOf
  rw [H.source, H.perim, H.start, div_div_div_cancel_right₀ H.pos.ne', mul_div_assoc]

theorem fall_div (hr : 0 < r) (s : F14.Side) (L T y : ℝ) : fall s (L / r) (T / r) (y / r) = fall s L T y / r := by
  cases s <;> simp only [fall, fallLeft, fallRight, div_lt_div_iff_of_pos_right hr] <;> split_ifs <;> ring

theorem onKid_div (s : F14.Side) (a b y : ℝ) : onKid s (a / r) (b / r) (y / r) = onKid s a b y / r := by
  cases s <;> simp only [onKid] <;> ring

theorem onRing_div (s : F14.Side) (L c : ℝ) : onRing s (L / r) c = onRing s L c / r := by
  cases s <;> simp only [onRing] <;> ring

/-! A caller comes before its children. -/

theorem encode_snoc (n : ℕ) : ∀ b : S12.Address, Encodable.encode b < Encodable.encode (b ++ [n])
  | [] => by rw [List.nil_append, Encodable.encode_list_cons]; exact Nat.succ_pos _
  | k :: l => by
    rw [List.cons_append, Encodable.encode_list_cons, Encodable.encode_list_cons]
    exact Nat.succ_lt_succ (Nat.pair_lt_pair_right _ (encode_snoc n l))

theorem encode_kid (b : S12.Address) (n : ℕ) : Encodable.encode b < Encodable.encode (kid b n) := by
  unfold kid below'
  split_ifs with h
  · subst h; rw [Encodable.encode_list_cons]; exact Nat.succ_pos _
  · exact encode_snoc n b

end CriticalFK.P2287
