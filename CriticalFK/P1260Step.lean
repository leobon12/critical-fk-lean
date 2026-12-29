import CriticalFK.P1260Links
import CriticalFK.P504Step

/-! P1260: one step of the balanced recursion in the original map. The tips of the two children
are at most three Tutte edges from the tip of the parent, and every corner of the parent is a
corner of a child or at most three edges from the tip. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1260
open S03 I01 F14 P504

variable {n : ℕ+} {M : ST1.Decorated n}

/-- The corner points of an embedded disk. -/
def Has (T : EmbeddedDisk M) (z : ST1.FlagSphere M.1.val) : Prop :=
  (∃ a, sideOrigin M (T.dart a) = z) ∨ (T.filling.1 = 0 ∧ T.tip = z)

theorem tip_has (T : EmbeddedDisk M) : Has T T.tip := by
  rcases Nat.eq_zero_or_pos T.filling.1 with h | h
  · exact .inr ⟨h, rfl⟩
  · obtain ⟨a, ha⟩ := P487.bd_exists T.filling.2 h 0
    exact .inl ⟨a, (P506.tip_eq_origin T ha).symm⟩

theorem reroot_has {E E' : EmbeddedDisk M} {i : ℕ} (h : EmbeddedReroot E E' i) :
    (∀ z, Has E z → Has E' z) ∧ (E.filling.1 = 0 → E' = E) ∧
    ∀ a, boundaryDart E.filling.2 i = some a → E'.tip = sideOrigin M (E.dart a) := by
  obtain ⟨hp, -, -, h⟩ := h
  rcases Nat.eq_zero_or_pos E.filling.1 with h0 | h0
  · rw [ite_eq_left h0] at h
    subst h
    exact ⟨fun _ h => h, fun _ => rfl, fun a ha => absurd (P487.pos_of_bd ha) (by omega)⟩
  · rw [ite_eq_right h0.ne'] at h
    obtain ⟨r, e, hr, hr', -, -, -, hd⟩ := h
    obtain ⟨u, hu, hur⟩ := Option.map_eq_some_iff.1 hr'
    refine ⟨?_, fun h => absurd h h0.ne', fun a ha => ?_⟩
    · rintro z (⟨a, rfl⟩ | ⟨h, -⟩)
      · exact .inl ⟨e.symm a, by rw [hd, e.apply_symm_apply]⟩
      · exact absurd h h0.ne'
    · obtain rfl : r = a := Option.some.inj (hr.symm.trans ha)
      rw [P506.tip_eq_origin E' hu, hd, hur]

/-- Consecutive corners of the rim are joined by one Tutte edge. -/
theorem rim_link {T : EmbeddedDisk M} (gT : P506.DiskGeometry T) {i : ℕ}
    {a b : DiskDart T.filling.2} (ha : boundaryDart T.filling.2 i = some a)
    (hb : boundaryDart T.filling.2 (i+1) = some b) :
    Link M 1 (sideOrigin M (T.dart a)) (sideOrigin M (T.dart b)) := by
  have h := link_flip (T.dart a)
  rw [P1286.flip_next gT] at h
  have h1 := P487.bd_next T.filling.2 ha
  rw [Option.some.inj (h1.symm.trans hb)] at h
  exact h

theorem root_eq {T : EmbeddedDisk M} (gT : P506.DiskGeometry T) {y : DiskDart T.filling.2}
    (hy : sideNumber (T.dart y) = T.rootState.frame.active) :
    T.tip = sideOrigin M (T.dart y) := by
  have hp : 0 < T.filling.1 := P490.pos_of_dart y
  obtain ⟨r, hr⟩ := P487.bd_exists T.filling.2 hp 0
  have h : y = r := by
    apply gT.injective
    apply P656.sideNumber_injective
    rw [← P1285.root_active T hp hr]; exact hy
  rw [P506.tip_eq_origin T hr, h]

theorem bd_mod {p : ℕ} (D : Disk p) (i : ℕ) : boundaryDart D (i % p) = boundaryDart D i := by
  have h : ∀ k j, boundaryDart D (j + k * p) = boundaryDart D j := by
    intro k
    induction k with
    | zero => intro j; simp
    | succ k ih => intro j; rw [Nat.succ_mul, ← Nat.add_assoc, P160.boundary_period, ih]
  have h1 := h (i / p) (i % p)
  rw [Nat.mul_comm, Nat.mod_add_div] at h1
  exact h1.symm

theorem face_link {T D E : EmbeddedDisk M} {side : Side} {runs : List ℕ}
    (gT : P506.DiskGeometry T) (gD : P506.DiskGeometry D) (gE : P506.DiskGeometry E)
    (h : EmbeddedFaceModel T D E side runs) :
    (0 < D.filling.1 → Link M 3 T.tip D.tip) ∧
    (∀ E', EmbeddedReroot E E' (ringRoot side runs.length E.filling.1) → Link M 3 T.tip E'.tip) ∧
    ∀ z, Has T z → Has E z ∨ (0 < D.filling.1 ∧ Has D z) ∨ Link M 3 T.tip z := by
  obtain ⟨h0, hl, hq, e, h1, h2, h3, hD, hE, hEp⟩ : 0 < runs.length ∧ runs.sum = D.filling.1 ∧
      E.filling.1 + 2 = T.filling.1 + runs.length ∧
      ∃ e : FaceDart D.filling.2 E.filling.2 (runWord side runs).length ≃ DiskDart T.filling.2,
        (∀ a, e (faceFlip D.filling.2 E.filling.2 a) = diskFlip T.filling.2 (e a)) ∧
        (∀ a, e (faceNext D.filling.2 E.filling.2 (runWord side runs) a) =
          diskNext T.filling.2 (e a)) ∧
        sideNumber (T.dart (e (.inl (.inr false)))) = T.rootState.frame.active ∧
        (∀ a, D.dart a = T.dart (e (.inl (.inl (.inl a))))) ∧
        (∀ a, E.dart a = T.dart (e (.inl (.inl (.inr a))))) ∧
        (E.filling.1 = 0 → E.point = sideOrigin M (T.dart (e (.inl (.inr false))))) := by
    obtain ⟨h0, hl, hq, e, ⟨h1, h2, -, h3⟩, hD, hE, -, -, hEp, -⟩ := h
    exact ⟨h0, hl, hq, e, h1, h2, h3, hD, hE, hEp⟩
  have hTp : 0 < T.filling.1 := P490.pos_of_dart (e (.inl (.inr false)))
  have H := run_word side h0 hl hq hTp
  have hK := P487.run_ct side runs
  have hroot := root_eq gT h3
  revert e
  generalize runWord side runs = w at H hK
  intro e h1 h2 h3 hD hE hEp hroot
  let s : FaceDart D.filling.2 E.filling.2 w.length → ST1.FlagSphere M.1.val :=
    fun x => sideOrigin M (T.dart (e x))
  have hs : ∀ x, s (faceNext D.filling.2 E.filling.2 w (faceFlip D.filling.2 E.filling.2 x)) = s x := by
    intro x
    change sideOrigin M (T.dart (e _)) = sideOrigin M (T.dart (e x))
    rw [h2, h1]; exact gT.turn _
  have nf : ∀ x, Link M 1 (s x) (s (faceFlip D.filling.2 E.filling.2 x)) := by
    intro x
    change Link M 1 (sideOrigin M (T.dart (e x))) (sideOrigin M (T.dart (e _)))
    rw [h1, gT.flip]; exact link_flip _
  change T.tip = s (.inl (.inr false)) at hroot
  have sD : ∀ a, s (.inl (.inl (.inl a))) = sideOrigin M (D.dart a) := fun a => by rw [hD]
  have sE : ∀ a, s (.inl (.inl (.inr a))) = sideOrigin M (E.dart a) := fun a => by rw [hE]
  have nroot : Link M 1 T.tip (s (.inl (.inr true))) := hroot ▸ nf _
  have n0 : Link M 2 T.tip (s (.inr (⟨0, H.pos⟩, false))) := by
    have hp := H.pos
    have h4 := nf (.inr (⟨w.length - 1, by omega⟩, true))
    rw [last_link s H hs (by simp only; omega)] at h4
    have h5 : cyclicNext (⟨w.length - 1, by omega⟩ : Fin w.length) = ⟨0, hp⟩ := Fin.ext (by
      change (w.length - 1 + 1) % w.length = 0
      rw [Nat.sub_add_cancel hp, Nat.mod_self])
    change Link M 1 _ (s (.inr (cyclicNext (⟨w.length - 1, by omega⟩ : Fin w.length), false))) at h4
    rw [h5] at h4
    exact nroot.trans h4
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    obtain ⟨r, hr⟩ := P487.bd_exists D.filling.2 hz 0
    obtain ⟨a, ha⟩ := P487.bd_exists D.filling.2 hz 1
    rw [inner_first s H hs ha, sD] at n0
    rw [P506.tip_eq_origin D hr]
    exact n0.trans (rim_link gD hr ha).symm
  · intro E' hre
    obtain ⟨-, r0, r1⟩ := reroot_has hre
    rcases Nat.eq_zero_or_pos E.filling.1 with hz | hz
    · rw [r0 hz, P1285.tip_none E hz, hEp hz, hroot]; exact .refl _ _
    · obtain ⟨b, hb⟩ := P487.bd_exists E.filling.2 hz (ringRoot side runs.length E.filling.1)
      rw [r1 b hb]
      by_cases hside : side = .left
      · rw [ringRoot, ite_eq_left hside] at hb
        rw [← sE b, ← root_outer s H hs hb, hroot]
        exact .refl _ _
      · rw [ringRoot, ite_eq_right hside] at hb
        obtain ⟨a, ha⟩ := P487.bd_exists E.filling.2 hz (runs.length - 1)
        obtain ⟨c, hc⟩ := P487.bd_exists E.filling.2 hz ((runs.length + E.filling.1 - 2) % E.filling.1 + 1)
        have h4 := rim_link gE hb hc
        have hca : c = a := by
          rw [← bd_mod, Nat.mod_add_mod, show runs.length + E.filling.1 - 2 + 1 =
            runs.length - 1 + E.filling.1 by omega, Nat.add_mod_right, bd_mod, ha] at hc
          exact (Option.some.inj hc).symm
        rw [hca, ← sE a, ← flip_root_outer s H hs (by rw [hK]; exact ha)] at h4
        exact (nroot.trans h4.symm).mono (by omega)
  · have hr2 : Has E (s (.inl (.inr true))) ∨ Link M 3 T.tip (s (.inl (.inr true))) :=
      .inr (nroot.mono (by omega))
    have key : ∀ x, Has E (s x) ∨ (0 < D.filling.1 ∧ Has D (s x)) ∨ Link M 3 T.tip (s x) := by
      rintro (((a | a) | (_ | _)) | ⟨i, (_ | _)⟩)
      · exact .inr (.inl ⟨P490.pos_of_dart a, .inl ⟨a, (sD a).symm⟩⟩)
      · exact .inl (.inl ⟨a, (sE a).symm⟩)
      · exact .inr (.inr (hroot ▸ .refl _ _))
      · exact .inr (.inr (nroot.mono (by omega)))
      · rcases Nat.eq_zero_or_pos D.filling.1 with hz | hz
        · refine .inr (.inr ?_)
          rw [inner_link_zero s H hs i.val i.isLt (by
            have := cf_mono w (show i.val ≤ w.length from i.isLt.le)
            have := H.inner; omega)]
          exact n0.mono (by omega)
        · obtain ⟨a, ha⟩ := P487.bd_exists D.filling.2 hz (D.filling.1 - cf w i.val + 1)
          exact .inr (.inl ⟨hz, .inl ⟨a, by rw [← sD, inner_link s H hs i ha]⟩⟩)
      · rcases Nat.eq_zero_or_pos E.filling.1 with hz | hz
        · have h4 : 0 < P487.ct w (i.val + 1) := ct_pos H (Nat.succ_pos i.val)
          have h5 := P487.ct_mono w (show i.val + 1 ≤ w.length from i.isLt)
          have h6 := H.outer
          rw [outer_link_eq s H hs (w.length - (i.val + 1)) i (by have := i.isLt; omega) (by omega)]
          exact .inr (.inr (nroot.mono (by omega)))
        · obtain ⟨a, ha⟩ := P487.bd_exists E.filling.2 hz (P487.ct w (i.val + 1) - 1)
          exact .inl (.inl ⟨a, by rw [← sE, outer_link s H hs i ha]⟩)
    rintro z (⟨a, rfl⟩ | ⟨h, -⟩)
    · have h4 := key (e.symm a)
      simpa only [s, e.apply_symm_apply] using h4
    · exact absurd h hTp.ne'

theorem bridge_link {T A B : EmbeddedDisk M}
    (gT : P506.DiskGeometry T) (gA : P506.DiskGeometry A)
    (h : EmbeddedBridge T.rootState A B) :
    Link M 3 T.tip B.tip ∧
    (∀ A' i, i = 0 ∨ i = A.filling.1 - 1 → EmbeddedReroot A A' i → Link M 3 T.tip A'.tip) ∧
    ∀ z, Has T z → (0 < B.filling.1 ∧ Has B z) ∨ (0 < A.filling.1 ∧ Has A z) ∨ Link M 3 T.tip z := by
  obtain ⟨e, h1, h2, h3, hA, hB, hAp, hBp⟩ :
      ∃ e : BridgeDart A.filling.2 B.filling.2 ≃ DiskDart T.filling.2,
        (∀ a, e (bridgeFlip A.filling.2 B.filling.2 a) = diskFlip T.filling.2 (e a)) ∧
        (∀ a, e (bridgeNext A.filling.2 B.filling.2 a) = diskNext T.filling.2 (e a)) ∧
        sideNumber (T.dart (e (.inr false))) = T.rootState.frame.active ∧
        (∀ a, A.dart a = T.dart (e (.inl (.inl a)))) ∧
        (∀ a, B.dart a = T.dart (e (.inl (.inr a)))) ∧
        (A.filling.1 = 0 → A.point = sideOrigin M (T.dart (e (.inr true)))) ∧
        (B.filling.1 = 0 → B.point = sideOrigin M (T.dart (e (.inr false)))) := by
    obtain ⟨e, ⟨h1, h2, -, h3⟩, hA, hB, -, -, hAp, hBp⟩ := h
    exact ⟨e, h1, h2, h3, hA, hB, hAp, hBp⟩
  have hTp : 0 < T.filling.1 := P490.pos_of_dart (e (.inr false))
  have hroot := root_eq gT h3
  let s : BridgeDart A.filling.2 B.filling.2 → ST1.FlagSphere M.1.val :=
    fun x => sideOrigin M (T.dart (e x))
  have hs : ∀ x, s (bridgeNext A.filling.2 B.filling.2 (bridgeFlip A.filling.2 B.filling.2 x)) = s x := by
    intro x
    change sideOrigin M (T.dart (e _)) = sideOrigin M (T.dart (e x))
    rw [h2, h1]; exact gT.turn _
  change T.tip = s (.inr false) at hroot
  have nroot : Link M 1 T.tip (s (.inr true)) := by
    rw [hroot]
    change Link M 1 (sideOrigin M (T.dart (e _)))
      (sideOrigin M (T.dart (e (bridgeFlip A.filling.2 B.filling.2 (.inr false)))))
    rw [h1, gT.flip]; exact link_flip _
  obtain ⟨-, l2⟩ := P487.bridge_left_inv s hs
  obtain ⟨-, r2⟩ := P487.bridge_right_inv s hs
  have sA : ∀ a, s (.inl (.inl a)) = sideOrigin M (A.dart a) := fun a => by rw [hA]
  have sB : ∀ a, s (.inl (.inr a)) = sideOrigin M (B.dart a) := fun a => by rw [hB]
  refine ⟨?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos B.filling.1 with hz | hz
    · rw [P1285.tip_none B hz, hBp hz, hroot]; exact .refl _ _
    · obtain ⟨a, ha⟩ := P487.bd_exists B.filling.2 hz 0
      rw [P506.tip_eq_origin B ha, ← sB, r2 a ha, hroot]; exact .refl _ _
  · intro A' i hi hre
    obtain ⟨-, r0, r1⟩ := reroot_has hre
    rcases Nat.eq_zero_or_pos A.filling.1 with hz | hz
    · rw [r0 hz, P1285.tip_none A hz, hAp hz]; exact nroot.mono (by omega)
    · obtain ⟨b, hb⟩ := P487.bd_exists A.filling.2 hz i
      rw [r1 b hb]
      rcases hi with rfl | rfl
      · rw [← sA, l2 b hb]; exact nroot.mono (by omega)
      · have h4 := P487.bd_last hb
        have h5 := link_flip (A.dart b)
        rw [P1286.flip_next gA, ← sA (diskNext _ b), l2 _ h4] at h5
        exact (nroot.trans h5.symm).mono (by omega)
  · rintro z (⟨a, rfl⟩ | ⟨h, -⟩)
    · have key : ∀ x, (0 < B.filling.1 ∧ Has B (s x)) ∨ (0 < A.filling.1 ∧ Has A (s x)) ∨
          Link M 3 T.tip (s x) := by
        rintro ((a | a) | (_ | _))
        · exact .inr (.inl ⟨P490.pos_of_dart a, .inl ⟨a, (sA a).symm⟩⟩)
        · exact .inl ⟨P490.pos_of_dart a, .inl ⟨a, (sB a).symm⟩⟩
        · exact .inr (.inr (hroot ▸ .refl _ _))
        · exact .inr (.inr (nroot.mono (by omega)))
      have h4 := key (e.symm a)
      simpa only [s, e.apply_symm_apply] using h4
    · exact absurd h hTp.ne'

/-- One step of the recursion. -/
theorem split_link {c : DiskCode} {T : EmbeddedDisk M} (hz : P1253.Good (c, T)) {q}
    (hq : embeddedSplit c T = some q) :
    Link M 3 T.tip (P1253.ordered c q).2.tip ∧
    (0 < (P1253.ordered c q).1.filling.1 → Link M 3 T.tip (P1253.ordered c q).1.tip) ∧
    ∀ z, Has T z → Has (P1253.ordered c q).2 z ∨
      (0 < (P1253.ordered c q).1.filling.1 ∧ Has (P1253.ordered c q).1 z) ∨ Link M 3 T.tip z := by
  have hs := P506.embeddedSplit_certificate hq
  obtain ⟨-, -, -, -, hs⟩ := hs
  cases c with
  | point => exact hs.elim
  | bridge a b =>
    obtain ⟨ha, hb, A, hre, hbr⟩ := hs
    have hper0 : A.filling.1 + q.2.filling.1 + 2 = T.filling.1 := by
      have hp : a.perimeter + b.perimeter + 2 = T.filling.1 := P503.represents_perimeter hz.rep
      rw [← hre.1, ← P503.represents_perimeter ha, ← P503.represents_perimeter hb]; exact hp
    have gA := (P1284.bridge_inheritance n M _ _ _ hper0 hz.geo hbr).1
    obtain ⟨h1, h2, h3⟩ := bridge_link hz.geo gA hbr
    have hper : A.filling.1 = a.perimeter := hre.1.symm.trans (P503.represents_perimeter ha).symm
    have h4 := h2 q.1 _ (by rw [hper]; split_ifs <;> simp) hre
    have h5 := (reroot_has hre).1
    have h6 := hre.1
    simp only [P1253.ordered]
    split_ifs
    · refine ⟨h1, fun _ => h4, fun z hz => ?_⟩
      rcases h3 z hz with h | h | h
      · exact .inl h.2
      · exact .inr (.inl ⟨h6 ▸ h.1, h5 z h.2⟩)
      · exact .inr (.inr h)
    · refine ⟨h4, fun _ => h1, fun z hz => ?_⟩
      rcases h3 z hz with h | h | h
      · exact .inr (.inl h)
      · exact .inl (h5 z h.2)
      · exact .inr (.inr h)
  | ring p s runs a b =>
    obtain ⟨ha, hb, E, hre, hf⟩ := hs
    obtain ⟨gD, gE, -⟩ := P1284.face_inheritance_plan P1328.Gap1_of P1329.Gap2_of n M _ _ _ _ _ hz.geo hf
    obtain ⟨h1, h2, h3⟩ := face_link hz.geo gD gE hf
    have hper : b.perimeter = E.filling.1 := (P503.represents_perimeter hb).trans hre.1
    rw [hper] at hre
    refine ⟨h2 _ hre, h1, fun z hz => ?_⟩
    rcases h3 z hz with h | h | h
    · exact .inl ((reroot_has hre).1 z h)
    · exact .inr (.inl h)
    · exact .inr (.inr h)

end CriticalFK.P1260
