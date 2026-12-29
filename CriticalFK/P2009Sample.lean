import CriticalFK.P2009Trans
import CriticalFK.P1491Goals
import CriticalFK.P1491Fine
import CriticalFK.P1742Corner
import CriticalFK.P1494Read
import CriticalFK.P1492Sample

/-! P2009: the disk in use of a sample with helper and the main disk of the sample `IsCore`: `Trans` for the inner exploration, and the
pieces of `P579.nearHelper`, `P579.farHelper` as pieces of the main exploration of the second sample. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2009
open ST1 I01 S03 S08 P490 P506 P579 P1491

theorem target_lengths (k : ℕ) (T : S08.Filling) (x : ℕ) (c : List Bool) :
    ∃ b : SideLengths, ((targetedSteps k T x c).1 ≠ [] → b.perimeter = T.1) ∧ (runLengths b ((targetedSteps k T x c).1.map Prod.fst)).isSome := by
  refine ⟨⟨x-1, T.1-1-x⟩, ?_⟩
  cases k with
  | zero => exact ⟨fun h => absurd rfl h, by simp [targetedSteps, runLengths]⟩
  | succ k =>
    rcases steps_cases k T x c with h | ⟨z, hz, -, -⟩
    · rw [h]; exact ⟨fun h => absurd rfl h, by simp [runLengths]⟩
    · have h1 := hz.2.1.low
      have h2 := hz.2.1.high
      exact ⟨fun _ => by unfold SideLengths.perimeter; dsimp only; omega, steps_lengths _ T x c h1 h2⟩

variable {n : ℕ+} {M : Decorated n}

theorem targeted_good {T : EmbeddedDisk M} (hT : DiskGeometry T) {tr : SegmentTrace} {F : S08.Filling} {x : ℕ} {c : List Bool}
    (hF : T.filling = F) (ht : tr = targetedTrace F x c) : Good (drawTrace tr T) tr.steps ∧ (drawTrace tr T).state 0 = T ∧
      (drawTrace tr T).last.filling = tr.survivor := by
  subst ht; subst hF
  obtain ⟨b, h1, h2⟩ := target_lengths (Nat.card (DiskDart T.filling.2) + 1) T.filling x c
  have hR := P1492.targeted_runs (Nat.card (DiskDart T.filling.2) + 1) T.filling x c
  obtain ⟨h3, h4⟩ := good_of (tr := targetedTrace T.filling x c) hT hR h1 h2
  exact ⟨h3, h4, run_last _ T _ hT hR⟩

/-- The child number `k` has the filling of the trace. -/
theorem child_filling {T : EmbeddedDisk M} (hT : DiskGeometry T) {F : S08.Filling} {x : ℕ} {c : List Bool} (hF : T.filling = F) (k : ℕ) :
    ((drawTrace (targetedTrace F x c) T).child k).filling = (targetedTrace F x c).fillingAt k := by
  subst hF
  have hR := P1492.targeted_runs (Nat.card (DiskDart T.filling.2) + 1) T.filling x c
  obtain ⟨h1, h2, h3, h4⟩ := P1487.run_facts (targetedTrace T.filling x c).steps T _ (targetedTrace T.filling x c) hT hR
  change (drawTrace (targetedTrace T.filling x c) T).states.length = _ at h1
  unfold SegmentTrace.fillingAt
  cases hk : (targetedTrace T.filling x c).steps[k]? with
  | some a => exact (h4 k a hk).2.1
  | none =>
    unfold DrawnTrace.child
    rw [List.getElem?_eq_none (h1.trans_le (List.getElem?_eq_none_iff.1 hk))]
    exact run_last _ T _ hT hR

theorem faith_interior {red : Bool} {p : ℕ} {D : Disk p} {J : JoinedDisk p D} (h : Coloured.ExactAt red J) : Faith (Coloured.interiorAt red J) :=
  fun _ _ hab => P1742.corner_eq_of (red := red) h (fun a => diskVertex D a) (fun a => P487.vertex_step D a) hab

/-- The charge of a tested sample. -/
theorem tested_charge {e : PassageCase} {r P : ℝ} {y : TargetedSample} (h : Tested e r P y) (hh : e.hasHelper = true) :
    ∃ x E, y.trace.apertureSlot (y.aperture e r).step (y.trace.label y.base e.half.coordinate) = some x ∧
      reroot (y.offspring e r).2 y.source = some E ∧ y.source < (y.offspring e r).1 ∧
      (targetedView e r y).charge.map (fun q => q.run.trace) = some (targetedTrace ⟨(y.offspring e r).1, E⟩ y.innerTarget y.innerCoins) := by
  have h1 := h.2.2.2.2.2.2.2.2.2.2.2.2
  rw [ite_eq_left hh] at h1
  obtain ⟨B, hB, -⟩ := h1
  have h2 : ∃ q, (targetedView e r y).charge = some q := by
    unfold passageRecord at hB
    dsimp only at hB
    rw [ite_eq_left hh] at hB
    obtain ⟨q, hq, -⟩ := Option.map_eq_some_iff.1 hB
    exact ⟨q, hq⟩
  obtain ⟨q, hq⟩ := h2
  rw [hq]
  unfold targetedView at hq
  dsimp only at hq
  cases hx : y.trace.apertureSlot (y.aperture e r).step (y.trace.label y.base e.half.coordinate) with
  | none => rw [hx] at hq; simp at hq
  | some x =>
    cases hE : reroot (y.offspring e r).2 y.source with
    | none => rw [hx, hE] at hq; simp at hq
    | some E =>
      rw [hx, hE] at hq
      simp only [Option.bind_eq_bind, Option.bind_some] at hq
      split_ifs at hq with hl
      cases hq
      exact ⟨x, E, rfl, rfl, not_le.1 hl, rfl⟩

theorem mod_shift {q s x i : ℕ} (hi : i < q) :
    (i + (q - ((x + (q - s % q)) % q) % q)) % q = ((i + s) % q + (q - x % q)) % q ∧
      ((x + (q - s % q)) % q + (q - i)) % q = (x + (q - (i + s) % q)) % q := by
  have hq : 0 < q := by omega
  have h1 := (Nat.mod_lt x hq).le
  have h2 := (Nat.mod_lt s hq).le
  have h3 := (Nat.mod_lt (i + s) hq).le
  have h4 := (Nat.mod_lt ((x + (q - s % q)) % q) hq).le
  constructor <;> rw [← ZMod.natCast_eq_natCast_iff'] <;>
    simp only [Nat.cast_add, Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3, Nat.cast_sub h4, Nat.cast_sub hi.le, ZMod.natCast_mod,
      ZMod.natCast_self] <;> ring

theorem reroot_filling {K K₀ : EmbeddedDisk M} {s : ℕ} {F : S08.Filling} {E : Disk F.1} (hO : EmbeddedReroot K K₀ s) (hK : K.filling = F)
    (hR : I01.IsReroot F.2 E s) : K₀.filling = ⟨F.1, E⟩ := by
  obtain ⟨A, h1, h2⟩ := P1487.reroot_is hO
  rw [hK] at h1
  clear hK hO
  revert A
  generalize K₀.filling = B
  obtain ⟨q, B⟩ := B
  intro A h1 h2
  dsimp only at A h1 h2
  subst h1
  exact congrArg _ (P503.isReroot_unique h2 hR)

theorem reroot_same {K K₀ : EmbeddedDisk M} (gO : DiskGeometry K₀) (gK : DiskGeometry K) (hO : K₀.filling.1 = K.filling.1) (hq : 0 < K.filling.1)
    {ε : DiskDart K₀.filling.2 ≃ DiskDart K.filling.2} (h1 : ∀ a, K₀.dart a = K.dart (ε a)) : K₀.cell = K.cell ∧ K₀.flags ⊆ K.flags := by
  have hfl : ∀ t, t ∈ K₀.flags ↔ t ∈ K.flags := fun t => by
    refine ((P1487.good gO).flags_iff _).trans (Iff.trans ?_ ((P1487.good gK).flags_iff _).symm)
    constructor
    · rintro ⟨a, ha⟩; exact ⟨ε a, by rw [← h1]; exact ha⟩
    · rintro ⟨a, ha⟩; exact ⟨ε.symm a, by rw [h1, ε.apply_symm_apply]; exact ha⟩
  refine ⟨?_, fun t => (hfl t).1⟩
  unfold EmbeddedDisk.cell EmbeddedDisk.edgeSkeleton
  congr 1
  · congr 1
    · exact iUnion_congr fun t => iUnion_congr_Prop (hfl t) fun _ => rfl
    · rw [← ε.surjective.iUnion_comp]; exact iUnion_congr fun a => by rw [h1]
  · ext z; constructor <;> rintro ⟨h0, -⟩
    · rw [hO] at h0; omega
    · omega

/-- Arcs after a rerooting. -/
theorem reroot_arc {K K₀ : EmbeddedDisk M} {s : ℕ} (h : EmbeddedReroot K K₀ s) (hs : s < K.filling.1) (x : ℕ) (S : Set ℕ) :
    K₀.arc ((x + (K.filling.1 - s % K.filling.1)) % K.filling.1) S = K.arc x S := by
  obtain ⟨-, -, -, h1⟩ := P1487.reroot_dart h (by omega)
  have hq := h.1
  have hq0 : 0 < K.filling.1 := by omega
  unfold EmbeddedDisk.arc
  dsimp only
  rw [hq]
  rw [hq] at h1
  ext z
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, ⟨hi, h2⟩, hz⟩
    obtain ⟨e1, e2⟩ := mod_shift (s := s) (x := x) hi
    rw [e1, e2] at h2
    rw [h1 i hi] at hz
    exact ⟨_, ⟨Nat.mod_lt _ hq0, h2⟩, hz⟩
  · rintro ⟨j, ⟨hj, h2⟩, hz⟩
    have hij : ((j + (K.filling.1 - s)) % K.filling.1 + s) % K.filling.1 = j := by
      rw [Nat.mod_add_mod, show j + (K.filling.1 - s) + s = j + K.filling.1 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    have hi := Nat.mod_lt (j + (K.filling.1 - s)) hq0
    obtain ⟨e1, e2⟩ := mod_shift (s := s) (x := x) hi
    rw [hij] at e1 e2
    refine ⟨_, ⟨hi, ?_⟩, ?_⟩
    · rw [e1, e2]; exact h2
    · rw [h1 _ hi, hij]; exact hz

/-- What the map `Φ` from the main disk of `y'` to the disk in use of `y` does. -/
structure Core (red : Bool) (e : PassageCase) (r P : ℝ) (y y' : TargetedSample) (J : JoinedDisk y.main.1 y.main.2)
    (J' : JoinedDisk y'.main.1 y'.main.2) (tw : Bool)
    (Φ : FlagSphere (representative J'.sample.1).1.val → FlagSphere (representative J.sample.1).1.val) : Prop where
  sub : (usedDisk red e r y J).cell ⊆ (Coloured.interiorAt red J).cell
  dart : ∀ a, ∃ c, (usedDisk red e r y J).dart a = (Coloured.interiorAt red J).dart c
  cont : ContinuousOn Φ (Coloured.interiorAt red J').cell
  inj : InjOn Φ (Coloured.interiorAt red J').cell
  cell : Φ '' (Coloured.interiorAt red J').cell = (usedDisk red e r y J).cell
  flag : ∀ t ∈ (Coloured.interiorAt red J').flags, ∃ t' ∈ (usedDisk red e r y J).flags, t'.2 = (t.2 ^^ tw) ∧
    ∀ p, Φ (flagInclusion _ t p) = flagInclusion _ t' (gt tw p)
  side : ∀ a, ∃ a', Φ '' tutteSideTrace _ ((Coloured.interiorAt red J').dart a) = tutteSideTrace _ ((usedDisk red e r y J).dart a')
  size : (Coloured.interiorAt red J').filling.1 = (usedDisk red e r y J).filling.1
  slot : ∃ s, ∀ i < (usedDisk red e r y J).filling.1, Φ '' (Coloured.interiorAt red J').slotTrace i =
    (usedDisk red e r y J).slotTrace ((i + s) % (usedDisk red e r y J).filling.1)
  arc : ∀ S, Φ '' (Coloured.interiorAt red J').arc (coreSlot e r y) S = usedArc red e r y J S
  near : Φ '' nearStart e r P (drawnMain red y' J') = nearHelper red e r P y J
  far : Φ '' farStart e r (drawnMain red y' J') = farHelper red e r P y J

theorem core_exists {red : Bool} {e : PassageCase} {r P : ℝ} {y y' : TargetedSample} {J : JoinedDisk y.main.1 y.main.2}
    {J' : JoinedDisk y'.main.1 y'.main.2} (hT : Tested e r P y) (hh : e.hasHelper = true) (hC : IsCore e r y y')
    (hJ : Coloured.joinedAt red y.main.2 = some J) (hJ' : Coloured.joinedAt red y'.main.2 = some J') : ∃ tw Φ, Core red e r P y y' J J' tw Φ := by
  have hJ := P1491.joinedAt_exact hJ
  have hJ' := P1491.joinedAt_exact hJ'
  obtain ⟨x, E, c1, c2, c3, c4⟩ := tested_charge hT hh
  obtain ⟨E', d1, d2, d3, d4⟩ := hC
  rw [c2] at d1; cases d1
  have gI := P1742.geo hJ
  have gI' := P1742.geo hJ'
  obtain ⟨m1, m2, -⟩ := targeted_good (tr := y.trace) gI (F := y.main) rfl rfl
  change Good (drawnMain red y J) _ at m1
  change (drawnMain red y J).state 0 = _ at m2
  have hf := (m1.faith (by rw [m2]; exact faith_interior hJ)).2 (y.aperture e r).step
  have gK := m1.geoC (y.aperture e r).step
  have hK : (usedDisk red e r y J).filling = y.offspring e r := child_filling (T := Coloured.interiorAt red J) gI (F := y.main) rfl _
  -- the disk in use, read from the source
  have hR : I01.IsReroot (y.offspring e r).2 E y.source := by
    unfold reroot at c2
    split_ifs at c2 with h
    exact (Option.some.inj c2) ▸ h.choose_spec
  have hex : ∃ K₀, EmbeddedReroot (usedDisk red e r y J) K₀ y.source := by
    obtain ⟨v, hv⟩ := refit _ hK
    have hi : Function.Injective v := by have := gK.injective; change Function.Injective (usedDisk red e r y J).dart at this; rw [hv] at this; exact this
    obtain ⟨f', -, h⟩ := P1282.reroot_lifting _ _ _ _ _ v (usedDisk red e r y J).anchor (usedDisk red e r y J).blue _ hi hR
    exact ⟨_, by rw [hv]; exact h⟩
  have hO : EmbeddedReroot (usedDisk red e r y J) (drawnOffspring red e r y J) y.source := by
    unfold drawnOffspring; dsimp only
    split_ifs with h
    · exact h.choose_spec
    · exact absurd hex h
  have hsrc : y.source < (usedDisk red e r y J).filling.1 := by rw [hK]; exact c3
  have hOf : (drawnOffspring red e r y J).filling = y'.main := by
    rw [d2]; exact reroot_filling hO hK hR
  obtain ⟨gO, -⟩ := P1284.reroot_inheritance _ _ _ _ _ hO gK
  obtain ⟨-, -, -, -, -, hfO⟩ := reroot_data hO
  have hfO := hfO hf
  -- the two explorations
  have htr : y'.trace = targetedTrace ⟨(y.offspring e r).1, E⟩ y.innerTarget y.innerCoins := by
    unfold TargetedSample.trace; rw [d2, d3, d4]
  have hH : drawnHelper red e r y J = drawTrace y'.trace (drawnOffspring red e r y J) := by
    unfold drawnHelper; rw [c4, htr]; rfl
  obtain ⟨a1, a2, -⟩ := targeted_good (tr := y'.trace) gI' (F := y'.main) rfl rfl
  obtain ⟨b1, b2, -⟩ := targeted_good (tr := y'.trace) gO (F := y'.main) hOf rfl
  change Good (drawnMain red y' J') _ at a1
  change (drawnMain red y' J').state 0 = _ at a2
  rw [← hH] at b1 b2
  have hsize : (Coloured.interiorAt red J').filling.1 = (usedDisk red e r y J).filling.1 := by
    rw [← hO.1, hOf]; rfl
  obtain ⟨tw, Φ, H⟩ := trans_exists a1 b1 (by rw [hH]; rfl) (by rw [a2]; exact hsize ▸ (Nat.zero_le _).trans_lt hsrc) (by rw [a2, b2, hOf]; rfl)
    (by rw [a2]; exact faith_interior hJ') (by rw [b2]; exact hfO)
  rw [a2, b2] at H
  obtain ⟨ε, h1, -, h3⟩ := P1487.reroot_dart hO (by omega)
  have hcell := reroot_same gO gK hO.1 ((Nat.zero_le _).trans_lt hsrc) h1
  have hsub : ∀ k, ((drawnMain red y J).child k).cell ⊆ (Coloured.interiorAt red J).cell ∧
      ∀ a, ∃ c, ((drawnMain red y J).child k).dart a = (Coloured.interiorAt red J).dart c := by
    have hst : ∀ k ≤ y.trace.steps.length, ((drawnMain red y J).state k).cell ⊆ (Coloured.interiorAt red J).cell ∧
        ∀ a, ∃ c, ((drawnMain red y J).state k).dart a = (Coloured.interiorAt red J).dart c := by
      intro k
      induction k with
      | zero => intro _; rw [m2]; exact ⟨Subset.rfl, fun a => ⟨a, rfl⟩⟩
      | succ k ih =>
        intro hk
        obtain ⟨i1, i2⟩ := ih (by omega)
        have hx := List.getElem?_eq_getElem (l := y.trace.steps) (show k < _ by omega)
        have hs := m1.step k _ hx
        obtain ⟨b, b', e1, -⟩ := m1.size k _ hx
        obtain ⟨κ, l, D⟩ := step_data (m1.geo k (by omega)) (by rw [← e1]; unfold SideLengths.perimeter; omega) hs
        exact ⟨(P1487.step_facts (m1.geo k (by omega)) hs).1.subE.trans i1, fun a => by rw [D.next]; exact i2 _⟩
    intro k
    rcases Nat.lt_or_ge k y.trace.steps.length with hk | hk
    · obtain ⟨i1, i2⟩ := hst k hk.le
      have hx := List.getElem?_eq_getElem (l := y.trace.steps) hk
      have hs := m1.step k _ hx
      obtain ⟨b, b', e1, -⟩ := m1.size k _ hx
      obtain ⟨κ, l, D⟩ := step_data (m1.geo k hk.le) (by rw [← e1]; unfold SideLengths.perimeter; omega) hs
      exact ⟨(P1487.step_facts (m1.geo k hk.le) hs).1.subC.trans i1, fun a => by rw [D.child]; exact i2 _⟩
    · rw [m1.late k hk, m1.last]; exact hst _ le_rfl
  refine ⟨tw, Φ, (hsub _).1, (hsub _).2, H.cont, H.inj, H.cell.trans hcell.1, fun t ht => ?_, fun a => ?_, hsize, ⟨y.source, fun i hi => ?_⟩,
    fun S => ?_, ?_, ?_⟩
  · obtain ⟨t', e1, e2, e3⟩ := H.flag t ht
    exact ⟨t', hcell.2 e1, e2, e3⟩
  · obtain ⟨a', ha⟩ := H.side a
    exact ⟨ε a', by rw [ha, h1]⟩
  · rw [H.slot i]; exact h3 i (by rw [hO.1]; exact hi)
  · rw [H.arc]
    unfold usedArc coreSlot
    rw [c1, Option.getD_some]
    have := reroot_arc hO hsrc x S
    rw [hK] at this
    exact this
  · unfold nearStart P579.nearHelper passagePieces
    simp only [hh, ite_true]
    rw [image_union, image_union, image_union, H.trunk, H.born, H.frontier, H.frontier]
    have : ∀ q, (drawnMain red y' J').tipBand 0 q = (drawnHelper red e r y J).tipBand 0 q := fun q => by
      unfold DrawnTrace.tipBand; rw [hH]; rfl
    rw [this]
  · unfold farStart P579.farHelper passagePieces
    simp only [hh, ite_true]
    rw [image_union, image_union, H.trunk, H.born, H.last, hH]; rfl

end CriticalFK.P2009
#print axioms CriticalFK.P2009.core_exists
