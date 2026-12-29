import CriticalFK.P1862Defs
import CriticalFK.K13Unique
import CriticalFK.P214Sweep
import CriticalFK.P212Image

/-! P1862: every loop off the central one bounds the cell of a positive visit (`found`): go down in the tour as long as the
inside of the loop is contained in the visit. Deterministic. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1862
open I01 P704 K13 P1832

variable {r : Tour}

/-- The part of the sphere which a visit has. -/
def reg (r : Tour) (V : Visit) : Set Sph := (quantum r.2.1 V.caller).embed '' V.part

/-- A visit begins with the whole disk, or with a disk which was cut off, on which its goal stays. -/
def Begun (r : Tour) (V : Visit) : Prop :=
  Met r.2.1 V.caller ∧ ((V.fresh = true ∧ V.start = 0 ∧ V.goal = 0 ∧ V.part = Metric.ball 0 1) ∨
    V.fresh = false ∧ ∃ g e k, Piece (marks r V.caller) (height r V.caller) (filling r V.caller) g e k ∧
      ¬0 < S07.sideJump (S07.branchPath (br (marks r V.caller) (height r V.caller) (filling r V.caller) g)) e.2 e.1 ∧
      Stay (marks r V.caller) (height r V.caller) (filling r V.caller) g e V.goal ∧ V.start = e.1 ∧ V.part = S10.childDomain k)

theorem Begun.enters {V : Visit} {n : ℕ} {p u : Bool} {z : Sph} (hn : Met r.2.1 n) (h : V.Enters r.2.1 n p u z) : Begun r V := by
  refine ⟨by rw [h.caller]; exact hn, Or.inl ⟨h.fresh, h.start, h.goal, h.part⟩⟩

/-- What a later jump cuts off is a proper part of what the visit has. -/
theorem Begun.sub (G : Good r) {V : Visit} (hV : Begun r V) {e : ℝ≥0 × S07.Side} {k : S05.PinchDisk S05.D} (he : V.Later r.2.1 e)
    (hk : S07.jumpComponent (V.branch r.2.1) e.1 e.2 = some k) : S10.childDomain k ⊆ V.part := by
  have hP : Piece (marks r V.caller) (height r V.caller) (filling r V.caller) V.goal e k := ⟨he.1, hk⟩
  rcases hV.2 with ⟨-, -, -, h⟩ | ⟨-, g, e₀, k₀, h1, h2, h3, h4, h5⟩
  · rw [h]; exact ((G.pieces _ hV.1).sub _ _ _ hP).1
  · rw [h5]
    exact (G.pieces _ hV.1).nest _ _ _ _ _ _ h1 h2 h3 (by rw [← h4]; exact he.2) hP

/-- One step down. -/
structure Step (r : Tour) (V W : Visit) (e : ℝ≥0 × S07.Side) (k : S05.PinchDisk S05.D) : Prop where
  later : V.Later r.2.1 e
  piece : Piece (marks r V.caller) (height r V.caller) (filling r V.caller) V.goal e k
  place : reg r W = (quantum r.2.1 V.caller).embed '' S10.childDomain k
  begun : Begun r W
  kind : (W.fresh = true ∧ (0 < S07.sideJump (S07.branchPath (br (marks r V.caller) (height r V.caller) (filling r V.caller) V.goal)) e.2 e.1 →
      ∃ n z, Met r.2.1 n ∧ (caller r.2.1 n).kind = 0 ∧ W.Enters r.2.1 n true (caller r.2.1 n).interiorSide z)) ∨
    (W.fresh = false ∧ W.caller = V.caller ∧ W.start = e.1 ∧
      ¬0 < S07.sideJump (S07.branchPath (br (marks r V.caller) (height r V.caller) (filling r V.caller) V.goal)) e.2 e.1 ∧
      (∃ i, Stay (marks r V.caller) (height r V.caller) (filling r V.caller) V.goal e i) ∧
      W.goal = sInf {i | Stay (marks r V.caller) (height r V.caller) (filling r V.caller) V.goal e i})

theorem reg_enters {V : Visit} {n : ℕ} {p u : Bool} {z : Sph} (h : V.Enters r.2.1 n p u z) : reg r V = region r n := by
  rw [reg, h.caller, h.part]; rfl

theorem step {V W : Visit} (hV : Begun r V) {i : ℕ} {e : ℝ≥0 × S07.Side} (he : V.Cut r.2.1 i e) (h : Child r.2.1 V e W) :
    ∃ k, Step r V W e k := by
  obtain ⟨k, hk, h⟩ := h
  have hP : Piece (marks r V.caller) (height r V.caller) (filling r V.caller) V.goal e k := ⟨he.1.1, hk⟩
  refine ⟨k, ?_⟩
  dsimp only at h
  split_ifs at h with h1 h2
  · obtain ⟨n, hn, hW⟩ := h
    have hR : reg r W = (quantum r.2.1 V.caller).embed '' S10.childDomain k := (reg_enters hW).trans hn.1.2.2
    exact ⟨he.1, hP, hR, .enters hn.1.1 hW, Or.inl ⟨hW.fresh, fun _ => ⟨n, _, hn.1.1, hn.1.2.1.2 rfl, hW⟩⟩⟩
  · have hs : {i | V.Stays r.2.1 e i} = {i | Stay (marks r V.caller) (height r V.caller) (filling r V.caller) V.goal e i} :=
      Set.ext fun i => stays_iff
    have h2' : ∃ i, Stay (marks r V.caller) (height r V.caller) (filling r V.caller) V.goal e i := h2.imp fun i hi => stays_iff.1 hi
    rw [hs] at h
    subst h
    exact ⟨he.1, hP, rfl, ⟨hV.1, Or.inr ⟨rfl, V.goal, e, k, hP, h1, Nat.sInf_mem (s := {i | Stay _ _ _ V.goal e i}) h2', rfl, rfl⟩⟩,
      Or.inr ⟨rfl, rfl, rfl, h1, h2', rfl⟩⟩
  · obtain ⟨n, hn, hW⟩ := h
    have hR : reg r W = (quantum r.2.1 V.caller).embed '' S10.childDomain k := (reg_enters hW).trans hn.1.2.2
    exact ⟨he.1, hP, hR, .enters hn.1.1 hW, Or.inl ⟨hW.fresh, fun h3 => absurd h3 h1⟩⟩

theorem Step.sub (G : Good r) {V W : Visit} {e k} (hV : Begun r V) (h : Step r V W e k) : reg r W ⊆ reg r V := by
  rw [h.place]; exact image_mono (hV.sub G h.later h.piece.2)

theorem inj (G : Good r) {n : ℕ} (hn : Met r.2.1 n) : InjOn (quantum r.2.1 n).embed (Metric.ball 0 1) :=
  (G.shown.charts n hn).2.1.mono subset_closure

theorem Begun.part_sub (G : Good r) {V : Visit} (hV : Begun r V) : V.part ⊆ Metric.ball 0 1 := by
  rcases hV.2 with ⟨-, -, -, h⟩ | ⟨-, g, e₀, k₀, h1, -, -, -, h5⟩
  · rw [h]
  · rw [h5]; exact ((G.pieces _ hV.1).sub _ _ _ h1).1

theorem Begun.reg_sub (G : Good r) {V : Visit} (hV : Begun r V) : reg r V ⊆ region r V.caller := image_mono (hV.part_sub G)

/-- The step makes the region of the caller smaller. -/
theorem Step.ne (G : Good r) {V W : Visit} {e k} (h : Step r V W e k) (hV : Begun r V) : reg r W ≠ region r V.caller := by
  rw [h.place, region_eq]
  have hs := (G.pieces _ hV.1).sub _ _ _ h.piece
  exact fun he => hs.2 ((inj G hV.1).image_eq_image_iff hs.1 subset_rfl |>.1 he)

section Tour
variable {V : S12.Address → Visit}

theorem begun (hV : IsTour r.2 V) : ∀ a, Begun r (V a) := by
  refine address_cases _ (.enters (hV.roots true).1 hV.blue) (.enters (hV.roots false).1 hV.red) fun a i h => ?_
  obtain ⟨e, he, hc⟩ := hV.children a i
  exact (step h he hc).choose_spec.begun

theorem kid_step (hV : IsTour r.2 V) (a : S12.Address) (i : ℕ) : ∃ e k, Step r (V a) (V (kid a i)) e k := by
  obtain ⟨e, he, hc⟩ := hV.children a i
  exact ⟨e, step (begun hV a) he hc⟩

theorem below_sub (G : Good r) (hV : IsTour r.2 V) (a : S12.Address) (i : ℕ) (l : List ℕ) :
    reg r (V (below' a (i :: l))) ⊆ reg r (V (kid a i)) := by
  induction l using List.reverseRecOn with
  | nil => exact subset_rfl
  | append_singleton l j ih =>
    refine Subset.trans ?_ ih
    have he : below' a (i :: (l ++ [j])) = kid (below' a (i :: l)) j := by
      by_cases ha : a = []
      · subst ha; simp [below', kid]
      · simp [below', kid, ha]
    rw [he]
    obtain ⟨e, k, h⟩ := kid_step hV (below' a (i :: l)) j
    exact h.sub G (begun hV _)

/-- An open set in a visit meets one of its children. -/
theorem meets_kid (G : Good r) (hV : IsTour r.2 V)
    (hs : ∀ a, core r.1 a = closure (reg r (V a)) ∧ frame r.1.2.1.1.1 '' placed r.1 a = closure (reg r (V a)))
    {a : S12.Address} {I : Set Sph} (hI : IsOpen I) (hne : I.Nonempty) (hsub : I ⊆ reg r (V a)) :
    ∃ i, (I ∩ reg r (V (kid a i))).Nonempty := by
  obtain ⟨z, hz⟩ := hne
  have h1 : z ∈ core r.1 a := by rw [(hs a).1]; exact subset_closure (hsub hz)
  obtain ⟨w, hw, rfl⟩ := h1
  have h2 := mem_iInter.1 hw (Encodable.encode ([] : S12.Address) + 1)
  obtain ⟨u, hu, hu'⟩ := mem_closure_iff.1 h2 _ (hI.preimage (frame r.1.2.1.1.1).continuous) hz
  obtain ⟨e, ⟨he, -⟩, hu'⟩ := mem_iUnion₂.1 hu'
  cases e with
  | nil => exact absurd he (by omega)
  | cons i l =>
    refine ⟨i, ?_⟩
    have h3 : frame r.1.2.1.1.1 u ∈ closure (reg r (V (below' a (i :: l)))) := by
      rw [← (hs _).2]; exact mem_image_of_mem _ hu'
    obtain ⟨p, hp, hp'⟩ := mem_closure_iff.1 h3 I hI hu
    exact ⟨p, hp, below_sub G hV a i l hp'⟩

/-- One step down around I. -/
theorem go_down (G : Good r) (hV : IsTour r.2 V)
    (hs : ∀ a, core r.1 a = closure (reg r (V a)) ∧ frame r.1.2.1.1.1 '' placed r.1 a = closure (reg r (V a)))
    {a : S12.Address} {I : Set Sph} (hI : Inner r I) (hsub : I ⊆ reg r (V a)) (hne : I ≠ reg r (V a)) :
    ∃ i, I ⊆ reg r (V (kid a i)) ∧ (I = reg r (V (kid a i)) → ∃ n z, Met r.2.1 n ∧ (caller r.2.1 n).kind = 0 ∧
      (V (kid a i)).Enters r.2.1 n true (caller r.2.1 n).interiorSide z) := by
  have hB := begun hV a
  obtain ⟨_, B, -, hT, -⟩ := id hI
  have hIr := hsub.trans (hB.reg_sub G)
  have hIne : I ≠ region r (V a).caller := fun h => hne (hsub.antisymm (by rw [h]; exact hB.reg_sub G))
  obtain ⟨j, hj, hF⟩ := G.layer _ hB.1 I hI hIr hIne
  obtain ⟨i, p, hpI, hp⟩ := meets_kid G hV hs hT.openA hT.connA.nonempty hsub
  obtain ⟨e, k, h⟩ := kid_step hV a i
  have hkept := G.kept _ hB.1 j hj _ _ _ h.piece
  have hk := ((G.pieces _ hB.1).sub _ _ _ h.piece).1
  have hc : points (S10.cell dWin (S10.fullLayer dWin (height r (V a).caller) (filling r (V a).caller)) j) ⊆ Metric.ball 0 1 := by
    exact ((P214.cell_subset _ _ _).trans sdiff_subset).trans P212.pD.subset
  have hsub2 : points (S10.cell dWin (S10.fullLayer dWin (height r (V a).caller) (filling r (V a).caller)) j) ⊆ S10.childDomain k := by
    refine hkept.1.resolve_right fun hd => ?_
    rw [h.place] at hp
    obtain ⟨x, hx, hx'⟩ := hF hpI
    obtain ⟨y, hy, hy'⟩ := hp
    have : x = y := inj G hB.1 (hc hx) (hk hy) (hx'.trans hy'.symm)
    exact disjoint_left.1 hd hx (this ▸ hy)
  refine ⟨i, ?_, fun he => ?_⟩
  · rw [h.place]; exact hF.trans (image_mono hsub2)
  · have h1 : S10.childDomain k ⊆ points (S10.cell dWin (S10.fullLayer dWin (height r (V a).caller) (filling r (V a).caller)) j) := by
      refine ((inj G hB.1).image_subset_image_iff hk hc).1 ?_
      rw [← h.place, ← he]; exact hF
    have hpos := hkept.2 (h1.antisymm hsub2)
    rcases h.kind with ⟨-, h3⟩ | ⟨-, -, -, h3, -⟩
    · exact h3 hpos
    · exact absurd hpos h3

/-- **Every loop off the central one is found.** -/
theorem found (G : Good r) (hV : IsTour r.2 V)
    (hs : ∀ a, core r.1 a = closure (reg r (V a)) ∧ frame r.1.2.1.1.1 '' placed r.1 a = closure (reg r (V a)))
    {I : Set Sph} (hI : Inner r I) {a₀ : S12.Address} (h0 : I ⊆ reg r (V a₀)) (h0' : I ≠ reg r (V a₀)) :
    ∃ a n z, a ≠ [] ∧ Met r.2.1 n ∧ (caller r.2.1 n).kind = 0 ∧ (V a).Enters r.2.1 n true (caller r.2.1 n).interiorSide z ∧
      region r n = I := by
  by_contra hno
  have key : ∀ a, I ⊆ reg r (V a) ∧ I ≠ reg r (V a) → ∃ i, I ⊆ reg r (V (kid a i)) ∧ I ≠ reg r (V (kid a i)) := by
    rintro a ⟨h1, h2⟩
    obtain ⟨i, h3, h4⟩ := go_down G hV hs hI h1 h2
    refine ⟨i, h3, fun he => hno ?_⟩
    obtain ⟨n, z, hn, hk, hE⟩ := h4 he
    exact ⟨_, n, z, by simp only [kid, below']; split_ifs <;> simp, hn, hk, hE, by rw [he, reg_enters hE]⟩
  choose! nx hnx using key
  let A : ℕ → S12.Address := fun l => Nat.rec a₀ (fun _ a => kid a (nx a)) l
  have hA : ∀ l, I ⊆ reg r (V (A l)) ∧ I ≠ reg r (V (A l)) := fun l => by
    induction l with
    | zero => exact ⟨h0, h0'⟩
    | succ l ih => exact hnx _ ih
  have hst : ∀ l, ∃ e k, Step r (V (A l)) (V (A (l + 1))) e k := fun l => kid_step hV (A l) (nx (A l))
  have hB := fun l => begun hV (A l)
  choose e k hek using hst
  have hanti : Antitone fun l => reg r (V (A l)) := antitone_nat_of_succ_le fun l => (hek l).sub G (hB l)
  by_cases hfin : {l | (V (A l)).fresh = true}.Finite
  · -- one caller from some time on
    obtain ⟨N, hN⟩ := hfin.bddAbove
    have hold : ∀ l, N < l → (V (A l)).fresh = false := fun l hl => by
      by_contra h
      exact absurd (hN (show l ∈ {l | (V (A l)).fresh = true} by simpa using h)) (not_le.2 hl)
    have hkind : ∀ l, N ≤ l → _ := fun l hl => (hek l).kind.resolve_left fun h => by
      rw [hold (l + 1) (by omega)] at h; exact absurd h.1 (by simp)
    set n := (V (A N)).caller with hn
    have hcal : ∀ l, (V (A (N + l))).caller = n := fun l => by
      induction l with
      | zero => rfl
      | succ l ih => rw [← ih]; exact (hkind (N + l) (by omega)).2.1
    obtain ⟨_, B, -, hT, -⟩ := id hI
    have hIn : I ⊆ region r n := by have := (hA N).1.trans ((hB N).reg_sub G); rwa [← hn] at this
    obtain ⟨l, hl⟩ := G.chain n (hB N).1 (fun l => (V (A (N + l))).goal) (fun l => e (N + l)) (fun l => k (N + l)) (fun l => by
      have h1 := hkind (N + l) (by omega)
      have h2 := (hek (N + l)).piece
      have h3 := (hek (N + (l + 1))).later.2
      rw [show N + (l + 1) = N + l + 1 by omega, h1.2.2.1] at h3
      rw [hcal l] at h1 h2
      exact ⟨h2, h1.2.2.2.1, by rw [show N + (l + 1) = N + l + 1 by omega]; exact h3, h1.2.2.2.2.1, h1.2.2.2.2.2⟩)
      ((quantum r.2.1 n).embed ⁻¹' I ∩ Metric.ball 0 1)
      ((hT.openA.preimage (quantum r.2.1 n).continuous_embed).inter Metric.isOpen_ball) (by
        obtain ⟨z, hz⟩ := hT.connA.nonempty
        obtain ⟨w, hw, rfl⟩ := hIn hz
        exact ⟨w, hz, hw⟩)
    refine hl fun w hw => ?_
    have h4 := (hA (N + l + 1)).1 hw.1
    have hp := (hek (N + l)).piece
    rw [(hek (N + l)).place, hcal l] at h4
    rw [hcal l] at hp
    obtain ⟨y, hy, hy'⟩ := h4
    have : y = w := inj G (hB N).1 (((G.pieces _ (hB N).1).sub _ _ _ hp).1 hy) hw.2 hy'
    exact this ▸ hy
  · -- infinitely many callers
    have hinf : {l | (V (A l)).fresh = true}.Infinite := hfin
    refine (G.few I hI).not_infinite ?_
    refine (hinf.image (f := fun l => region r (V (A l)).caller) ?_).mono ?_
    · have hlt : ∀ l l', (V (A l)).fresh = true → (V (A l')).fresh = true → l < l' → region r (V (A l)).caller ≠ region r (V (A l')).caller := by
        intro l l' hl hl' hll he
        have hf : ∀ l, (V (A l)).fresh = true → reg r (V (A l)) = region r (V (A l)).caller := fun l hl => by
          rcases (hB l).2 with ⟨-, -, -, h⟩ | h
          · rw [reg, h]; rfl
          · rw [h.1] at hl; exact absurd hl (by simp)
        have h1 : reg r (V (A l')) ⊆ reg r (V (A (l + 1))) := hanti hll
        rw [hf l' hl', ← he] at h1
        exact (hek l).ne G (hB l) (((hek l).sub G (hB l)).trans ((hB l).reg_sub G) |>.antisymm h1)
      intro l hl l' hl' he
      rcases lt_trichotomy l l' with h | h | h
      · exact absurd he (hlt l l' hl hl' h)
      · exact h
      · exact absurd he.symm (hlt l' l hl' hl h)
    · rintro _ ⟨l, -, rfl⟩
      exact ⟨_, (hB l).1, (hA l).1.trans ((hB l).reg_sub G), rfl⟩

end Tour
end CriticalFK.P1862
