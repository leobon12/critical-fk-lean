import CriticalFK.P2181Rule
import CriticalFK.P2153Plan
import CriticalFK.P2176Hue
import CriticalFK.P2176Pair
import CriticalFK.P2135
import CriticalFK.P2114Cuts

/-! P2181: the places where a piece Q consumes a single slot which a slice P of a ring created, named by the two parts: `Extra` (active slot at the begin of a passage or remaining cell), `Round` (first slot of a whole rim), `Land` (the slot where a bridge lands).
Partners have the same such places (`extra_same`, `round_same`, `land_same`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2181
open I01 P1548 P2153
open P598 (nodeAt sourceOf BornAt kid)

/-- Q is a remaining cell of a fresh caller of which nothing was explored: it reads the whole rim in one list, from the root of the disk. -/
def Whole (v : SurfaceInput) : Part → Prop
  | .rest a .start => ∃ nd, nodeAt v a = some nd ∧ sourceOf nd ≠ 0
  | _ => False

/-- The caller c lies behind the ring of P (for the central ring: on its red side). -/
def Inside : Part → S12.Address → Prop
  | .slice a i _ _, c => kid a i <+: c
  | .central _ _, c => [0] <+: c
  | _, _ => False

section Blocks
variable {Ω : Type} [MeasurableSpace Ω]

/-- What the common places of the interfaces k of i and l of j show. -/
def See (y : RawSurfaceData Ω) (b : Block Ω) (i j k l : ℕ) : ℝ → ℝ → Prop := Vis y.primary.scale (b.face y (i,true,k)) (b.face y (j,false,l))

/-- The active slot at the begin of Q stands in both side lists. It belongs to the slice at the place φ if the OTHER list has common slots up to its begin there; at the start of a caller the left list goes on behind the source, so there only the right list has a single slot. -/
def Extra (y : RawSurfaceData Ω) (b : Block Ω) (i j k l : ℕ) (Q : Part) (φ : ℝ) : Prop :=
  match Q with
  | .sweep _ .start _ | .rest _ .start => l = 1 ∧ See y b i j k 0 φ 0
  | .sweep _ _ _ | .rest _ _ => See y b i j k (1 - l) φ 0
  | _ => False

/-- The first slot of a whole rim is the root of its ring. The inner side of a ring runs against the rim, so a slice from the start of the ring begins with this slot and goes on at the end of the list. -/
def Round (y : RawSurfaceData Ω) (b : Block Ω) (i j k l : ℕ) (φ : ℝ) : Prop := l = 0 ∧ φ = 0 ∧ ∃ M, b.Reach y (j,false,0) M ∧ See y b i j k 0 0 M

/-- The bridge Q lands on the slice at the place φ: on the side l of the jump, from the side of the ring to which the interface k is open, and the point of the jump lies on every part of the rim around φ. -/
def Land (y : RawSurfaceData Ω) (b : Block Ω) (i k l : ℕ) (P Q : Part) (φ : ℝ) : Prop :=
  ∃ (c : S12.Address) (n : ℕ) (κ : Fin 2) (τ : ℝ≥0), Q = .bridge c n ∧ BornAt b.r.1.1 c n κ τ ∧ l = κ.val ∧ (k = 1 ↔ Inside P c) ∧
    ∃ L, b.Reach y (i,true,k) L ∧ 0 < φ ∧ φ < L ∧ ∀ α β, 0 ≤ α → α < φ → φ < β → β < L → (body b.r Q ∩ b.rim y (i,true,k) α β).Nonempty

theorem common_com {y : RawSurfaceData Ω} {b : Block Ω} {s t : BoundaryPort} {σ : Bool} {o φ : ℝ} : b.Common y s t σ o φ ↔ Com y.primary.scale (b.face y s) (b.face y t) σ o φ := Iff.rfl

variable {y : RawSurfaceData Ω} {b b' : Block Ω} {p s i i' j j' k l : ℕ} {P P' Q Q' : Part}

theorem see_same (H : SameCommon y b b') (a1 : b.Spot p i P) (a2 : b'.Spot p i' P') (a3 : b.Spot s j Q) (a4 : b'.Spot s j' Q') (hk : k < 2) (hl : l < 2) (φ v : ℝ) :
    See y b i j k l φ v ↔ See y b' i' j' k l φ v := by
  unfold See Vis
  refine forall₂_congr fun ε _ => exists₃_congr fun σ o ψ => and_congr_left fun _ => ?_
  exact H p i i' P P' s j j' Q Q' a1 a2 a3 a4 k hk l hl σ o ψ

theorem extra_same {W : Set ℂ} (h : ∀ l < 2, ∀ φ v, See y b i j k l φ v ↔ See y b' i' j' k l φ v) (hS : SamePart W b.r b'.r Q Q') (φ : ℝ) :
    Extra y b i j k l Q φ ↔ Extra y b' i' j' k l Q' φ := by
  have h0 := h 0 (by omega) φ 0
  have h1 := h (1 - l) (by omega) φ 0
  cases Q with
  | sweep a e f =>
    cases Q' with
    | sweep a' e' f' =>
      have := hS.1
      cases e <;> cases e' <;> simp only [SameStop] at this <;> first | exact and_congr_right fun _ => h0 | exact h1
    | _ => exact hS.elim
  | rest a e =>
    cases Q' with
    | rest a' e' =>
      have := hS.1
      cases e <;> cases e' <;> simp only [SameStop] at this <;> first | exact and_congr_right fun _ => h0 | exact h1
    | _ => exact hS.elim
  | bridge a n => cases Q' <;> first | exact Iff.rfl | exact hS.elim
  | slice a n e f => cases Q' <;> first | exact Iff.rfl | exact hS.elim
  | central e f => cases Q' <;> first | exact Iff.rfl | exact hS.elim

theorem round_same (h : ∀ v, See y b i j k 0 0 v ↔ See y b' i' j' k 0 0 v) (hR : ∃ M, b.Reach y (j,false,0) M ∧ b'.Reach y (j',false,0) M) (φ : ℝ) :
    Round y b i j k l φ ↔ Round y b' i' j' k l φ := by
  obtain ⟨M, r1, r2⟩ := hR
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨M', h1, h2⟩
    obtain rfl := tendsto_nhds_unique h1 r1
    exact ⟨_, r2, (h _).1 h2⟩
  · rintro ⟨M', h1, h2⟩
    obtain rfl := tendsto_nhds_unique h1 r2
    exact ⟨_, r1, (h _).2 h2⟩

omit [MeasurableSpace Ω] in
theorem whole_same {W : Set ℂ} (hS : SamePart W b.r b'.r Q Q') : Whole b.r.1.1 Q ↔ Whole b'.r.1.1 Q' := by
  cases Q with
  | rest a e =>
    cases Q' with
    | rest a' e' =>
      obtain ⟨h1, s, s', h2, h3, nd, nd', n1, n2, -, -, h4, -⟩ := hS
      cases e <;> cases e' <;> simp only [SameStop] at h1 <;> try exact Iff.rfl
      have h4 := h4 h2
      simp only [Whole, n1, n2, Option.some.injEq, exists_eq_left', h4]
    | _ => exact hS.elim
  | sweep a e f => cases Q' <;> first | exact Iff.rfl | exact hS.elim
  | bridge a n => cases Q' <;> first | exact Iff.rfl | exact hS.elim
  | slice a n e f => cases Q' <;> first | exact Iff.rfl | exact hS.elim
  | central e f => cases Q' <;> first | exact Iff.rfl | exact hS.elim

end Blocks

/-! ### Bridges -/
section Bridges
open P1832 P1855 P2082 P2148 P2176
open K13 (Visit)
variable {W : Window} {V V' : S12.Address → Visit}

/-- **The caller of a bridge lies behind the ring of P for both inputs or for none.** -/
theorem inside_same {r r' : P1548.Full} (L : Link W (tt r) (tt r') V V') {P P' : Part} (hP : Proper r.1.1 P) (hSP : SamePart (points W) r r' P P') (hinP : body r P ⊆ onSphere W)
    {c c' : S12.Address} {n n' : ℕ} (hS : SamePart (points W) r r' (.bridge c n) (.bridge c' n')) (hin : body r (.bridge c n) ⊆ onSphere W) : Inside P c ↔ Inside P' c' := by
  obtain ⟨τ, τ', N⟩ := near_bridge L hS hin
  cases P with
  | slice a i e f =>
    cases P' with
    | slice a' i' e' f' => exact above L (ring_of_slice L hP hSP hinP) (kid_ne a i).1 N
    | _ => exact hSP.elim
  | central e f =>
    cases P' with
    | central e' f' =>
      have hp := L.one.good.tour.tour.blue.positive
      have hy : P2067.ringPath r.1.1 r.2 V [] e.pos ∈ body r (.central e f) := by
        show _ ∈ arc r _ _ _
        rw [arc_eq L.one.good]; exact mem_image_of_mem _ (left_mem_Icc.2 hP.2.2.le)
      obtain ⟨d, R⟩ := ring_partner L hp ⟨_, arc_loop L.one.good hp _ _ hy, hinP hy⟩
      obtain rfl := R.nil.1 rfl
      exact ⟨under_near L N (by simp) (by simp) (R.other L), under_near L.symm N.symm (by simp) (by simp) (R.other L).symm⟩
    | _ => exact hSP.elim
  | sweep a e f => cases P' <;> first | exact Iff.rfl | exact hSP.elim
  | rest a e => cases P' <;> first | exact Iff.rfl | exact hSP.elim
  | bridge a i => cases P' <;> first | exact Iff.rfl | exact hSP.elim

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω}

theorem land_low {b b' : Block Ω} {i i' k l : ℕ} {P P' : Part} {c c' : S12.Address} {n n' : ℕ} (S : P1860.Fit y b.ω) (e : surfaceInput y b.ω = b.r.1.1)
    (hB : ∃ κ τ τ', BornAt b.r.1.1 c n κ τ ∧ BornAt b'.r.1.1 c' n' κ τ') (hb : body b.r (.bridge c n) = body b'.r (.bridge c' n')) (hI : Inside P c ↔ Inside P' c')
    (hR : ∃ L, b.Reach y (i,true,k) L ∧ b'.Reach y (i',true,k) L ∧ ∀ α β, 0 ≤ α → α < β → β < L → b.rim y (i,true,k) α β = b'.rim y (i',true,k) α β) {φ : ℝ}
    (h : Land y b i k l P (.bridge c n) φ) : Land y b' i' k l P' (.bridge c' n') φ := by
  obtain ⟨c₁, n₁, κ, τ, h1, h2, h3, h4, L, h5, h6, h7, h8⟩ := h
  cases h1
  obtain ⟨κ₀, τ₀, τ', b1, b2⟩ := hB
  obtain ⟨L', r1, r2, r3⟩ := hR
  obtain rfl := tendsto_nhds_unique h5 r1
  rw [← e] at h2 b1
  obtain rfl := (P2135.tree_fine S).once _ _ _ _ _ _ h2 b1
  obtain rfl := P2114.born_side S h2 b1
  refine ⟨c', n', κ, τ', rfl, b2, h3, h4.trans hI, L, r2, h6, h7, fun α β x1 x2 x3 x4 => ?_⟩
  rw [← hb, ← r3 α β x1 (x2.trans x3) x4]
  exact h8 α β x1 x2 x3 x4

end Bridges
end CriticalFK.P2181
