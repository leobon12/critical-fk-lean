import CriticalFK.P2169Late

/-! P2170, part 2: the steps of the finite maps at one good sample. `Clk`: the step f belongs to the time s of the caller a: it is the floor of a time without a birth, or it lies b steps behind the step of the birth at s.
Two steps are ordered as their times are, and at EQUAL times as the numbers b are, exactly (`clk_le`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2170
open I01 P873 P865 P1995 P598 P1548
open P2151 (blank)
open P1598 (rq pc pc_request)
open P1153 (T T_atTop)
open P2036 (nd)
open P1374 (At)
open P2067 (JumpIs CutAt)
open P2169 (JumpPart)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {h : ℕ} {u : MosaicMarks}

/-- The step f belongs to the time s of the caller a. -/
def Clk (y : RawSurfaceData Ω) (ω : Ω) (a : S12.Address) (s : ℝ≥0) (b : ℕ) (f : ℕ → ℕ) : Prop :=
  ((∀ i k, ¬ BornAt (surfaceInput y ω) a i k s) ∧ ∀ᶠ j in atTop, f j = ⌊F05.peelingTime (y.primary.scale j) * s⌋₊) ∨
    ((∃ i k, BornAt (surfaceInput y ω) a i k s) ∧ ∃ I : ℕ → ℕ, At y.primary ω a (nd (surfaceInput y ω) a) I s ∧ ∀ᶠ j in atTop, f j = I j + b)

theorem Clk.tendsto (S : P1860.Fit y ω) {a : S12.Address} {s : ℝ≥0} {b : ℕ} {f : ℕ → ℕ} (H : Clk y ω a s b f) : Tendsto (fun j => (f j : ℝ) / T y.primary j) atTop (𝓝 (s : ℝ)) := by
  have g := S.sam.fine.base
  rcases H with ⟨-,H⟩ | ⟨-,I,h1,h2⟩
  · refine ((tendsto_nat_floor_mul_div_atTop (R := ℝ) s.2).comp (T_atTop g.scale)).congr' ?_
    filter_upwards [H] with j hj
    rw [hj]
    simp [T, mul_comm]
  · have h3 := (P1374.at_tendsto g ((P2066.facts_of S).tree.node a) h1).add ((tendsto_const_nhds (x := (b : ℝ))).div_atTop (T_atTop g.scale))
    rw [add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [h2] with j hj
    rw [hj, ← add_div]; push_cast; rfl

theorem clk_lt (S : P1860.Fit y ω) {a : S12.Address} {s s' : ℝ≥0} {b b' : ℕ} {f f' : ℕ → ℕ} (H : Clk y ω a s b f) (H' : Clk y ω a s' b' f') (hs : s < s') : ∀ᶠ j in atTop, f j < f' j :=
  P1374.lt_ev S.sam.fine.base tendsto_id (H.tendsto S) (H'.tendsto S) (NNReal.coe_lt_coe.2 hs)

/-- **Order of two steps.** -/
theorem clk_le (S : P1860.Fit y ω) {a : S12.Address} {s s' : ℝ≥0} {b b' : ℕ} {f f' : ℕ → ℕ} (H : Clk y ω a s b f) (H' : Clk y ω a s' b' f') (hs : s ≤ s') (hb : b ≤ b') : ∀ᶠ j in atTop, f j ≤ f' j := by
  rcases hs.lt_or_eq with l | rfl
  · exact (clk_lt S H H' l).mono fun _ h => h.le
  rcases H with ⟨h1,h2⟩ | ⟨⟨i,k,h1⟩,I,h2,h3⟩ <;> rcases H' with ⟨h1',h2'⟩ | ⟨⟨i',k',h1'⟩,I',h2',h3'⟩
  · filter_upwards [h2,h2'] with j e e'
    rw [e,e']
  · exact absurd h1' (h1 _ _)
  · exact absurd h1 (h1' _ _)
  · filter_upwards [h3,h3',h2.same S.sam.fine.base ((P2066.facts_of S).tree.node a) h2'] with j e e' e''
    omega

/-- A cut of a clock. -/
theorem clk_cut (S : P1860.Fit y ω) {A a : S12.Address} (hA : TreeName (surfaceInput y ω) A a) {late : Bool} {t : MosaicTime} {s : ℝ≥0} (H : CutAt (surfaceInput y ω) (mosaicRequests h) u A a late t s) :
    Clk y ω a s (P2136.role late) fun j => requestStep (y.primary.finite j ω) (y.primary.scale j) (mosaicRequests h) u A t := by
  have hf := P2136.follows_of S A a hA
  cases t with
  | start =>
    obtain ⟨-,rfl⟩ := H
    exact .inl ⟨fun i k ⟨_,_,_,_,_,h,_⟩ => absurd h (lt_irrefl _),.of_forall fun j => by simp [requestStep]⟩
  | stop => exact H.elim
  | mark lo hi k =>
    obtain ⟨h1,-,h2⟩ := H
    exact .inl ⟨h2,.of_forall fun j => by rw [h1]; rfl⟩
  | beforeJump i =>
    obtain ⟨rfl,n,k,H⟩ := H
    obtain ⟨b,I,h1,h2,-⟩ := P2136.jump_step S hf H
    exact .inr ⟨⟨n,k,b⟩,I,h1,h2.mono fun j hj => by simp [requestStep, hj, P2136.role]⟩
  | afterJump i =>
    obtain ⟨rfl,n,k,H⟩ := H
    obtain ⟨b,I,h1,h2,-⟩ := P2136.jump_step S hf H
    exact .inr ⟨⟨n,k,b⟩,I,h1,h2.mono fun j hj => by simp [requestStep, hj, P2136.role]⟩

/-- First and last step of a piece. -/
abbrev fst (y : RawSurfaceData Ω) (ω : Ω) (u : MosaicMarks) (h n : ℕ) (r : MosaicRequest) (j : ℕ) : ℕ := (pc (blank h) (y.primary.finite j ω) (y.primary.scale j) u n r).first
abbrev lst (y : RawSurfaceData Ω) (ω : Ω) (u : MosaicMarks) (h n : ℕ) (r : MosaicRequest) (j : ℕ) : ℕ := (pc (blank h) (y.primary.finite j ω) (y.primary.scale j) u n r).last

section kinds
variable (S : P1860.Fit y ω) (hB : ∀ a, P2110.Busy (P1160.val (y.primary.limit ω) a)) {n : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[n]? = some r)
include S hB hr

theorem sweep_facts {a : S12.Address} {e f : Stop} (hP : Proper (surfaceInput y ω) (.sweep a e f)) (hR : Reads (surfaceInput y ω) (mosaicRequests h) u n (.sweep a e f)) :
    TreeName (surfaceInput y ω) r.address a ∧ ∃ s t, s < t ∧ Clk y ω a s 1 (fst y ω u h n r) ∧ Clk y ω a t 0 (lst y ω u h n r) ∧ ∀ τ, s < τ → τ < t → WorksAt (surfaceInput y ω) (.sweep a e f) a τ := by
  obtain ⟨A,t,t',h1,hA,h3,h4⟩ := hR
  cases hr.symm.trans h1
  obtain ⟨s,s',p,p1,p2,p3,p4,p5⟩ := hP
  exact ⟨hA,s,s',p4,clk_cut S hA (P2151.cut_from S hB h3 p2),clk_cut S hA (P2151.cut_to S hB h4 p3),fun τ q1 q2 => ⟨rfl,s,s',p2,p3,q1,q2⟩⟩

theorem rest_facts {a : S12.Address} {e : Stop} (hP : Proper (surfaceInput y ω) (.rest a e)) (hR : Reads (surfaceInput y ω) (mosaicRequests h) u n (.rest a e)) :
    TreeName (surfaceInput y ω) r.address a ∧ ∃ s, Clk y ω a s 1 (fst y ω u h n r) ∧ ∀ τ, s < τ → WorksAt (surfaceInput y ω) (.rest a e) a τ := by
  obtain ⟨A,t,h1,hA,h3⟩ := hR
  cases hr.symm.trans h1
  obtain ⟨s,p,p1,p2,p5,-⟩ := hP
  exact ⟨hA,s,clk_cut S hA (P2151.cut_from S hB h3 p2),fun τ q1 => ⟨rfl,s,p2,q1⟩⟩

theorem jump_facts {P : Part} {a : S12.Address} {i : ℕ} (hj : JumpPart P a i) (hP : Proper (surfaceInput y ω) P) (hR : Reads (surfaceInput y ω) (mosaicRequests h) u n P) :
    TreeName (surfaceInput y ω) r.address a ∧ r.isJump = true ∧ ∃ k τ, BornAt (surfaceInput y ω) a i k τ ∧ Clk y ω a τ 0 (fst y ω u h n r) ∧ Clk y ω a τ 1 (lst y ω u h n r) ∧
      (∀ᶠ j in atTop, lst y ω u h n r j = fst y ω u h n r j + 1) ∧ Happens (surfaceInput y ω) P a τ := by
  obtain ⟨r',f,ε,k,τ,q1,q2,q3,q4,-,q6⟩ := P2169.jump_read S hB hj hP hR
  cases hr.symm.trans q1
  obtain ⟨I,h1,H⟩ := P2169.jump_ev S hr q3 q4 q6
  have b : BornAt (surfaceInput y ω) a i k τ := by obtain ⟨_,_,_,-,-,-,-,-,b⟩ := q6; exact b
  have H' : ∀ᶠ j in atTop, fst y ω u h n r j = I j ∧ lst y ω u h n r j = I j + 1 := by
    filter_upwards [H] with j ⟨e,_,g,g1⟩ using ⟨g1,(P2169.piece_jump q3 g).2.1⟩
  exact ⟨q4,q2,k,τ,b,.inr ⟨⟨i,k,b⟩,I,h1,H'.mono fun _ h => h.1⟩,.inr ⟨⟨i,k,b⟩,I,h1,H'.mono fun _ h => h.2⟩,H'.mono fun _ h => h.2.trans (by rw [h.1]),.inr (.inl ⟨i,k,b,hj⟩)⟩

end kinds
end CriticalFK.P2170
