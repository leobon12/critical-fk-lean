import CriticalFK.P1991Contacts
import CriticalFK.P2005Law

/-! P2008, part 1. This task proves `P1553.Gap4` (roots) and `P1993.Gap8` (rims and roots of one pair). The rims are proved here for one pair too (`P2008Rims`), in a form which also serves `P1553.Gap3` (P2007).
**One caller**: the place of a target on the rim is a difference of two sides (`Spots.spot`): right side of the branch to the goal minus right side of the branch to the target. So no length ALONG the rim
has to be compared. A target is on the rim exactly if it lies on the remnant (`Spots.conv`, `Spots.mem`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2008
open S07 P1862 P1552 P1553
open S10 (MarkSample childDomain)
open S05 (bornRegion rationalPoint parentTrace)
open K13 (Data Met arc)
open P2037 (Split Fan gm)
open P1991 (Good1)

/-- What is used of one caller, on the sphere. -/
structure Spots (D : Data) (n : ℕ) : Prop where
  life : ∀ j i (u : ℝ≥0), (u : ℝ≥0∞) < life D n j → rimSpot D n j u i ≠ none → (u : ℝ≥0∞) < P1552.life D n i
  rest : ∀ j i (u : ℝ≥0), (u : ℝ≥0∞) < P1552.life D n j → rimSpot D n j u i ≠ none → remnant D n i u = remnant D n j u
  spot : ∀ j i (u : ℝ≥0), (u : ℝ≥0∞) < P1552.life D n j → rimSpot D n j u i ≠ none → rimSpot D n j u i = some (side D n j .right u - side D n i .right u)
  conv : ∀ j i (u : ℝ≥0), (u : ℝ≥0∞) < P1552.life D n j → aim D n i ∈ remnant D n j u → rimSpot D n j u i ≠ none
  inj : ∀ i l, aim D n i = aim D n l → i = l
  near : ∀ j i (u : ℝ≥0), (u : ℝ≥0∞) < P1552.life D n j → rimSpot D n j u i ≠ none → ∃ H : ℝ≥0, 0 < H ∧ ∀ x < H, track D n j (u + x) = track D n i (u + x)

/-- Near a target which is cut off there is only the disk which carries it. -/
theorem cap_in {m : MarkSample} {c : ℝ} {J : Fld dWin} (F : Fan m c J) {i j n : ℕ} {x : S05.PinchDisk S05.D} {t T : ℝ≥0} (C : P2037.Cut m c J i j n x t T) :
    ∃ ε > 0, P104.cap (m.2.2 j) ε ⊆ bornRegion (P1904.mark i m) (gm m c J i) (rationalPoint n) := by
  obtain ⟨φ, -, htr, -⟩ := F.prefixes C
  have hoff : ∀ r ≤ x.time, parentTrace (P1904.mark i m) (gm m c J i) r ≠ m.2.2 j := fun r hr h =>
    P112.trace_ne (F.marks j) (F.fair j).1 (φ r) ((htr r hr).trans h)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (P104.trace_closed (d := P1904.mark i m) (F.fair i).1 x.time).isOpen_compl (m.2.2 j) (by
    rintro ⟨r, hr, e⟩; exact hoff r hr.2 e)
  refine ⟨ε, hε, ?_⟩
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.1 C.near ε hε
  have hcut := (P100.raw_iff.1 C.raw).1
  refine P104.comp_sub (P149.bornRegion_component (P149.rawCut_component_data C.raw).2.1) (P104.cap_convex _ _).isPreconnected ?_
    ⟨z, ⟨hcut.sub hz, by rwa [Metric.mem_ball, dist_comm]⟩, hz⟩
  rw [← P2037.time_eq C.raw]
  exact fun z hz => ⟨hz.1, hball hz.2⟩

/-- The same for the piece of the branch at the separation time. -/
theorem cap_piece {m : MarkSample} {c : ℝ} {J : Fld dWin} (F : Fan m c J) {f : ℕ → ℕ → ℝ≥0} (S : Split m c J f) {i j : ℕ} (hij : i ≠ j) :
    ∃ e k, Piece m c J i e k ∧ e.1 = f i j ∧ ∃ ε > 0, P104.cap (m.2.2 j) ε ⊆ childDomain k := by
  obtain ⟨n, x, t, T, C⟩ := F.exists_cut hij
  have hT : T = f i j := by
    refine eq_of_forall_lt_iff fun H => (F.cut_iff C).symm.trans ⟨fun h => ?_, fun h => S.agree i j hij H h⟩
    by_contra hle
    obtain ⟨σ, hσ⟩ := S.apart i j hij
    exact hσ (((h _ (not_lt.1 hle)).2 σ).2 (S.pos i j hij)).2
  obtain ⟨ε, hε, hc⟩ := cap_in F C
  have hn : (br m c J i).exploration.offspring n = some (S05.pinchChild 2 (P1904.mark i m) (gm m c J i) x) := by
    show (S05.rawCut 2 (P1904.mark i m) (gm m c J i) n).map _ = _; rw [C.raw]; rfl
  have hM : MatchedJumps (br m c J i) := (F.sol i).fine.matched
  obtain ⟨σ, h1, h2, -⟩ := hM.1 n _ hn
  have h3 : (S05.pinchChild 2 (P1904.mark i m) (gm m c J i) x).time = T := C.time
  rw [h3] at h2
  refine ⟨(T,σ), _, ⟨h2, P1991.component_eq hM hn h3 h1.symm h2⟩, hT, ε, hε, hc.trans ?_⟩
  exact (P468.pinchRun_image (F.marks i) (F.fair i) hn).superset

/-! ### Arcs -/

/-- Difference of the first right sides of two branches: the signed distance of their goals. -/
theorem first_sides {m : MarkSample} {c : ℝ} {J : Fld dWin} (R : P1991.Rim m c J) {i j : ℕ} (hij : j ≠ i) :
    (between m j .right i < sidePath (branchPath (br m c J j)) .right 0 →
      sidePath (branchPath (br m c J j)) .right 0 - sidePath (branchPath (br m c J i)) .right 0 = between m j .right i) ∧
    (between m j .left i < sidePath (branchPath (br m c J j)) .left 0 →
      sidePath (branchPath (br m c J j)) .right 0 - sidePath (branchPath (br m c J i)) .right 0 = -between m j .left i) := by
  obtain ⟨s, hs, H⟩ := R.len
  have rt : ∀ l, sidePath (branchPath (br m c J l)) .right 0 = arc (m.1.2.2 : Measure ℂ) (m.2.2 l) m.2.1 := fun l => congrArg Prod.snd (R.zero l)
  have lt : sidePath (branchPath (br m c J j)) .left 0 = arc (m.1.2.2 : Measure ℂ) m.2.1 (m.2.2 j) := congrArg Prod.fst (R.zero j)
  -- all arcs from the source
  have a1 := P1860.arcs_of hs H R.src.1 (R.circle j) (R.src.2 j).symm rfl
  have a2 := P1860.arcs_of hs H R.src.1 (R.circle i) (R.src.2 i).symm rfl
  have a3 := P1860.arcs_of hs H (R.circle j) (R.circle i) (fun e => hij (R.inj e)) rfl
  have hc := P468.coord_change hs H (a := m.2.1) R.src.1 (R.circle j) (R.circle i)
  have mj := P468.coord_mem hs H (a := m.2.1) R.src.1 (m.2.2 j)
  have mi := P468.coord_mem hs H (a := m.2.1) R.src.1 (m.2.2 i)
  have bl : between m j .left i = arc (m.1.2.2 : Measure ℂ) (m.2.2 i) (m.2.2 j) := rfl
  have br' : between m j .right i = arc (m.1.2.2 : Measure ℂ) (m.2.2 j) (m.2.2 i) := rfl
  rw [rt j, rt i, lt, bl, br', a1.1, a1.2, a2.2, a3.1, a3.2]
  generalize S04.lengthTurn (m.1.2.2 : Measure ℂ) m.2.1 (m.2.2 j) = p at *
  generalize S04.lengthTurn (m.1.2.2 : Measure ℂ) m.2.1 (m.2.2 i) = q at *
  generalize S04.lengthTurn (m.1.2.2 : Measure ℂ) (m.2.2 j) (m.2.2 i) = v at *
  have hf : v = q - p ∨ (v = q - p + 1 ∧ q < p) := by
    rcases le_or_gt p q with h | h
    · exact .inl (hc.trans (Int.fract_eq_self.2 ⟨by linarith, by linarith [mi.2, mj.1]⟩))
    · refine .inr ⟨hc.trans ?_, h⟩
      rw [← Int.fract_add_one]
      exact Int.fract_eq_self.2 ⟨by linarith [mi.1, mj.2], by linarith⟩
  constructor
  · intro h
    have h' := lt_of_mul_lt_mul_left h hs.le
    rcases hf with e | ⟨e, -⟩
    · rw [e]; ring
    · linarith [mi.1]
  · intro h
    have h' := lt_of_mul_lt_mul_left h hs.le
    rcases hf with e | ⟨e, -⟩
    · linarith [mi.2]
    · rw [e]; ring

/-! ### The caller -/

/-- All that is asked of one caller of a typical exploration. -/
structure Raw (r : P1832.Tour) (n : ℕ) : Prop where
  good : Good1 r n
  fan : P2005.Fan (marks r n) (P1862.height r n) (filling r n)
  fork : Fan (marks r n) (P1862.height r n) (filling r n)

section Caller
variable {r : P1832.Tour} {n : ℕ} (R : Raw r n)
include R

/-- Being on the rim, in words of the separation times. -/
theorem Raw.on_iff {f : ℕ → ℕ → ℝ≥0} (S : Split (marks r n) (P1862.height r n) (filling r n) f) (j i : ℕ) {u : ℝ≥0} (hu : (u : ℝ≥0∞) < life r.2 n j) :
    rimSpot r.2 n j u i ≠ none ↔ j = i ∨ u < f j i := by
  rw [Ne, R.good.gone j hu i]
  constructor
  · intro h
    by_cases hij : j = i
    · exact .inl hij
    refine .inr (not_le.1 fun hle => h ?_)
    obtain ⟨σ, h1, h2, h3⟩ := S.stay j i hij
    exact ⟨_, hle, σ, ⟨h1.1, h1.2.1, h2⟩, by cases σ <;> exact h3⟩
  · rintro h ⟨t, ht, σ, hd, hp⟩
    obtain ⟨h1, h2⟩ := S.of_stay j i (t,σ) ⟨hd.1, hd.2.1, hd.2.2.ne⟩ (by cases σ <;> exact hp)
    rcases h with h | h
    · exact h1 h
    · exact absurd (h2 ▸ ht) (not_le.2 h)

/-- Up to the separation the later pieces of the one branch are filled by those of the other. -/
theorem Raw.rest_sub {f : ℕ → ℕ → ℝ≥0} (S : Split (marks r n) (P1862.height r n) (filling r n) f) {j i : ℕ} (hij : j ≠ i) {u : ℝ≥0} (hu : u < f j i) :
    remnant r.2 n i u ⊆ remnant r.2 n j u := by
  refine closure_minimal (iUnion₂_subset fun e he => ?_) isClosed_closure
  obtain ⟨h1, h2, h3⟩ := he
  have hj : IsJump (branchPath (br (marks r n) (P1862.height r n) (filling r n) i)) e := ⟨pos_of_gt h1, h2, h3⟩
  obtain ⟨k, hk⟩ := P229.component_some (R.fan.matched i) hj
  have hp : Piece (marks r n) (P1862.height r n) (filling r n) i e k := ⟨hj, hk⟩
  rw [P2005.piece_eq (r := r) hp]
  rintro _ ⟨z, hz, rfl⟩
  refine mem_closure_iff.2 fun O hO hzO => ?_
  obtain ⟨-, i2, i3⟩ := R.fan.inside i e k hp
  obtain ⟨e', k', hp', v, ⟨v1, v2⟩, v3⟩ := R.fan.fills j _ ((hO.preimage R.good.cont).inter i3) ⟨z, ⟨hzO, hz⟩, i2 hz⟩
  have hlt : u < e'.1 := by
    by_contra hle
    obtain ⟨-, ha⟩ := S.agree j i hij u hu e'.1 (not_lt.1 hle)
    obtain ⟨-, ha⟩ := ha e'.2
    obtain ⟨a1, a2⟩ := ha hp'.1.1
    -- the piece is cut off by the other branch too
    have b1 : P2037.pieceB (br (marks r n) (P1862.height r n) (filling r n) j) e'.2 e'.1 = childDomain k' := by
      unfold P2037.pieceB; rw [hp'.2]; rfl
    have b2 : IsJump (branchPath (br (marks r n) (P1862.height r n) (filling r n) i)) e' :=
      ⟨hp'.1.1, lt_of_le_of_lt (by exact_mod_cast (not_lt.1 hle).trans h1.le) h2, a1 ▸ hp'.1.2.2⟩
    obtain ⟨k₂, hk₂⟩ := P229.component_some (R.fan.matched i) b2
    have b3 : P2037.pieceB (br (marks r n) (P1862.height r n) (filling r n) i) e'.2 e'.1 = childDomain k₂ := by
      unfold P2037.pieceB; rw [hk₂]; rfl
    have hne : e ≠ e' := fun h => absurd (h ▸ h1) hle
    exact disjoint_left.1 (S.disj i e e' k k₂ hp ⟨b2, hk₂⟩ hne) v2 (b3 ▸ a2 ▸ b1.symm ▸ v3)
  exact ⟨_, v1, mem_iUnion₂.2 ⟨e', ⟨hlt, hp'.1.2.1, hp'.1.2.2⟩, by rw [P2005.piece_eq (r := r) hp']; exact mem_image_of_mem _ v3⟩⟩

/-- **A target which is cut off is not on what is left.** -/
theorem Raw.off {f : ℕ → ℕ → ℝ≥0} (S : Split (marks r n) (P1862.height r n) (filling r n) f) {j i : ℕ} (hij : j ≠ i) {u : ℝ≥0} (hu : f j i ≤ u) :
    aim r.2 n i ∉ remnant r.2 n j u := by
  obtain ⟨e, k, hk, he, ε, hε, hcap⟩ := cap_piece R.fork S hij
  -- the later pieces lie in the closed set of the points of the disk away from the target
  set q := (K13.quantum r.2.1 n).embed with hq
  set K : Set ℂ := closedBall 0 1 \ ball ((marks r n).2.2 i) ε with hK
  have hKc : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).diff isOpen_ball
  have hsub : remnant r.2 n j u ⊆ q '' K := by
    refine closure_minimal (iUnion₂_subset fun e' he' => ?_) (hKc.image R.good.cont).isClosed
    obtain ⟨h1, h2, h3⟩ := he'
    have hj : IsJump (branchPath (br (marks r n) (P1862.height r n) (filling r n) j)) e' := ⟨pos_of_gt h1, h2, h3⟩
    obtain ⟨k', hk'⟩ := P229.component_some (R.fan.matched j) hj
    rw [P2005.piece_eq (r := r) ⟨hj, hk'⟩]
    have hd := S.disj j e e' k k' hk ⟨hj, hk'⟩ fun h => absurd (h ▸ he ▸ hu) (not_le.2 h1)
    refine image_mono fun z hz => ⟨ball_subset_closedBall ((R.fan.inside j e' k' ⟨hj, hk'⟩).2.1 hz), fun hb => ?_⟩
    exact disjoint_left.1 hd (hcap ⟨(R.fan.inside j e' k' ⟨hj, hk'⟩).2.1 hz, hb⟩) hz
  intro h
  obtain ⟨z, hz, e2⟩ := hsub h
  have h1 : (marks r n).2.2 i ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (R.good.rim.circle i).le
  have : z = (marks r n).2.2 i := R.good.inj hz.1 h1 e2
  exact hz.2 (this ▸ mem_ball_self hε)

/-- **One caller of a typical exploration.** -/
theorem Raw.spots : Spots r.2 n := by
  obtain ⟨f, S⟩ := R.good.rim.split
  have hz : ∀ l a, P1553.height r.2 n l a l = 0 := fun l a => by
    obtain ⟨s, hs, H⟩ := R.good.rim.len
    rw [P2005.height_eq]; exact P1904.between_self (m := marks r n) hs H (R.good.rim.circle l) _
  refine ⟨fun j i u hu h => ?_, fun j i u hu h => ?_, fun j i u hu h => ?_, fun j i u hu h => ?_, fun i l h => ?_, fun j i u hu h => ?_⟩
  · rcases (R.on_iff S j i hu).1 h with rfl | h
    · exact hu
    · by_cases hij : j = i
      · exact hij ▸ hu
      · exact lt_trans (by rw [S.symm] at h; exact_mod_cast h) (S.life i j (Ne.symm hij))
  · rcases (R.on_iff S j i hu).1 h with rfl | h
    · rfl
    · by_cases hij : j = i
      · rw [hij]
      · exact (R.rest_sub S hij h).antisymm (R.rest_sub S (Ne.symm hij) (S.symm j i ▸ h))
  · have h' := h
    by_cases hij : j = i
    · subst hij
      unfold rimSpot at h ⊢
      rw [hz, hz] at h ⊢
      rw [sub_self]
      split_ifs at h ⊢
      · rfl
      · rw [neg_zero]
      · exact absurd rfl h
    · have hs := ((R.on_iff S j i hu).1 h).resolve_left hij
      have hd : side r.2 n j .right u - side r.2 n i .right u = side r.2 n j .right 0 - side r.2 n i .right 0 := by
        have := ((S.agree j i hij u hs u le_rfl).2 .right).1
        change side r.2 n j .right u - side r.2 n j .right 0 = side r.2 n i .right u - side r.2 n i .right 0 at this
        linarith
      have hb : ∀ a, sInf (side r.2 n j a '' Iic u) ≤ side r.2 n j a 0 := fun a =>
        csInf_le ⟨0, by rintro _ ⟨r, -, rfl⟩; exact P1904.side_nonneg (S.corner j) a r⟩ ⟨0, mem_Iic.2 zero_le, rfl⟩
      obtain ⟨g1, g2⟩ := first_sides R.good.rim hij
      rw [hd]
      unfold rimSpot at h ⊢
      split_ifs at h ⊢ with a b
      · exact congrArg some (g1 (a.trans_le (hb .right))).symm
      · exact congrArg some (g2 (b.trans_le (hb .left))).symm
      · exact absurd rfl h
  · rw [R.on_iff S j i hu]
    by_contra hc
    push Not at hc
    exact R.off S hc.1 hc.2 h
  · refine R.good.rim.inj (R.good.inj ?_ ?_ h) <;> exact mem_closedBall_zero_iff.2 (R.good.rim.circle _).le
  · rcases (R.on_iff S j i hu).1 h with rfl | h
    · exact ⟨1, one_pos, fun _ _ => rfl⟩
    by_cases hij : j = i
    · exact ⟨1, one_pos, fun _ _ => by rw [hij]⟩
    · refine ⟨f j i - u, tsub_pos_of_lt h, fun x hx => ?_⟩
      have := (S.agree j i hij (u + x) (by rw [add_comm]; exact lt_tsub_iff_right.1 hx) (u + x) le_rfl).1
      exact congrArg (K13.quantum r.2.1 n).embed this

/-- Branches which agree beyond u are not separated at u. -/
theorem Raw.agree {j i : ℕ} {u v : ℝ≥0} (huv : u < v) (hv : (v : ℝ≥0∞) < life r.2 n j) (h : Agree r.2 n j i v) : rimSpot r.2 n j u i ≠ none := by
  obtain ⟨f, S⟩ := R.good.rim.split
  rw [R.on_iff S j i (lt_trans (by exact_mod_cast huv) hv)]
  by_contra hc
  push Not at hc
  obtain ⟨σ, hσ⟩ := S.apart j i hc.1
  have h1 := (((h _ (hc.2.trans huv.le)).2 σ).2 (S.pos j i hc.1)).2
  rw [P2037.piece_image (r := r), P2037.piece_image (r := r)] at h1
  exact hσ ((R.good.inj.image_eq_image_iff ((S.inside _ _ _).trans ball_subset_closedBall) ((S.inside _ _ _).trans ball_subset_closedBall)).1 h1)
end Caller

end CriticalFK.P2008
#print axioms CriticalFK.P2008.Raw.spots
