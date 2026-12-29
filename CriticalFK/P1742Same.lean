import CriticalFK.P1254
import CriticalFK.P1260Segment
import CriticalFK.P487Unique

/-! P1742: the same code read on two embeddings of the same filling. The states of the two segments
correspond: they are read through the same map into the darts of the filling, and their tips are at
the same dart. No hypotheses. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1742
open ST1 S03 I01 F14 P490

/-- Two maps into a disk which respect both permutations and agree at one point above the root. -/
theorem maps_eq {p : ℕ} (F : Disk p) {α : Type} (fl nx : α → α) (e e' : α ≃ DiskDart F)
    (h1 : ∀ x, e (fl x) = diskFlip F (e x)) (h2 : ∀ x, e (nx x) = diskNext F (e x))
    (h1' : ∀ x, e' (fl x) = diskFlip F (e' x)) (h2' : ∀ x, e' (nx x) = diskNext F (e' x))
    {r : α} (hr : boundaryDart F 0 = some (e r)) (hr' : e' r = e r) : e = e' := by
  have key := P487.auto_id F (fun a => e' (e.symm a))
    (fun a => by
      obtain ⟨x, rfl⟩ := e.surjective a
      rw [← h1, e.symm_apply_apply, e.symm_apply_apply, h1'])
    (fun a => by
      obtain ⟨x, rfl⟩ := e.surjective a
      rw [← h2, e.symm_apply_apply, e.symm_apply_apply, h2'])
    (by rw [hr, Option.map_some, e.symm_apply_apply, hr'])
  ext x
  have := key (e x)
  rw [e.symm_apply_apply] at this
  exact this.symm

/-- Maps from a disk, the same with source and target exchanged. -/
theorem maps_eq' {p q : ℕ} (F : Disk p) (G : Disk q) (e e' : DiskDart F ≃ DiskDart G)
    (h1 : ∀ x, e (diskFlip F x) = diskFlip G (e x)) (h2 : ∀ x, e (diskNext F x) = diskNext G (e x))
    (h1' : ∀ x, e' (diskFlip F x) = diskFlip G (e' x)) (h2' : ∀ x, e' (diskNext F x) = diskNext G (e' x))
    (hr : (boundaryDart F 0).map e = (boundaryDart F 0).map e') : e = e' := by
  have key := P487.auto_id F (fun a => e.symm (e' a))
    (fun a => by apply e.injective; rw [h1, e.apply_symm_apply, e.apply_symm_apply, h1'])
    (fun a => by apply e.injective; rw [h2, e.apply_symm_apply, e.apply_symm_apply, h2'])
    (by
      have := congrArg (Option.map e.symm) hr
      rw [Option.map_map, Option.map_map] at this
      refine Eq.trans this.symm ?_
      cases boundaryDart F 0 <;> simp)
  ext x
  exact (e.symm_apply_eq.1 (key x)).symm

theorem reroot_code {q : ℕ} {E E' : Disk q} {i : ℕ} (hq : q ≠ 0)
    {r : DiskDart E} {e : DiskDart E' ≃ DiskDart E} (hr : boundaryDart E i = some r)
    (h0 : (boundaryDart E' 0).map e = some r) (hf : ∀ a, e (diskFlip E' a) = diskFlip E (e a))
    (hn : ∀ a, e (diskNext E' a) = diskNext E (e a)) (hc : ∀ a, diskCrossed E' a ↔ diskCrossed E (e a)) :
    I01.IsReroot E E' i := by
  unfold I01.IsReroot
  rw [ite_eq_right hq]
  refine ⟨r, hr, e, hf, hn, hc, h0, fun j _ => ?_⟩
  obtain ⟨a, ha, hroot⟩ := Option.map_eq_some_iff.mp h0
  have hs : Function.Semiconj e (diskNext E') (diskNext E) := hn
  have hem := P487.bd_iter E' ha j
  rw [Nat.zero_add] at hem
  rw [hem, Option.map_some, (hs.iterate_right j).eq, hroot]

section
variable {m n : ℕ+} {M : Decorated m} {N : Decorated n} {G : S08.Filling}
variable (u : DiskDart G.2 → TutteSide M) (v : DiskDart G.2 → TutteSide N)

/-- Two embedded disks which are the same part of the common filling, with the same tip. -/
def Same (T : EmbeddedDisk M) (U : EmbeddedDisk N) : Prop :=
  (∃ (F : S08.Filling) (i : DiskDart F.2 → DiskDart G.2) (s : Flag m) (t : Flag n) (b : Bool),
    T = ⟨F, fun a => u (i a), s, b⟩ ∧ U = ⟨F, fun a => v (i a), t, b⟩) ∧
  ∃ a, T.tip = sideOrigin M (u a) ∧ U.tip = sideOrigin N (v a) ∧ P70.sideColor M (u a) = T.blue

variable {u v}

theorem same_pos {T : EmbeddedDisk M} {U : EmbeddedDisk N} (hT : P506.DiskGeometry T)
    (h : ∃ (F : S08.Filling) (i : DiskDart F.2 → DiskDart G.2) (s : Flag m) (t : Flag n) (b : Bool),
      T = ⟨F, fun a => u (i a), s, b⟩ ∧ U = ⟨F, fun a => v (i a), t, b⟩) (hp : 0 < T.filling.1) :
    Same u v T U := by
  refine ⟨h, ?_⟩
  obtain ⟨F, i, s, t, b, rfl, rfl⟩ := h
  obtain ⟨r, hr⟩ := P487.bd_exists F.2 hp 0
  exact ⟨i r, P506.tip_eq_origin _ hr, P506.tip_eq_origin (⟨F, _, _, _⟩ : EmbeddedDisk N) hr,
    P1284.geometry_rim hT (a := r) ⟨0, hr⟩⟩

theorem root_at {T : EmbeddedDisk M} (gT : P506.DiskGeometry T) {α : Type} {e : α → DiskDart T.filling.2} {x : α}
    (h : sideNumber (T.dart (e x)) = T.rootState.frame.active) : boundaryDart T.filling.2 0 = some (e x) := by
  have hTp : 0 < T.filling.1 := pos_of_dart (e x)
  obtain ⟨r, hr⟩ := bd_exists T.filling.2 hTp 0
  have her : e x = r := by
    apply gT.injective
    apply P656.sideNumber_injective
    rw [← P1285.root_active T hTp hr]; exact h
  rw [her]; exact hr

theorem same_bridge {a b : DiskCode} {T T' : EmbeddedDisk M} {U U' : EmbeddedDisk N}
    (gT : P506.DiskGeometry T) (gU : P506.DiskGeometry U) (gT' : P506.DiskGeometry T')
    (h : Same u v T U) (hT : retainedEmbedding (.bridge a b) T = some T')
    (hU : retainedEmbedding (.bridge a b) U = some U') : Same u v T' U' := by
  obtain ⟨⟨A, B⟩, hs⟩ : ∃ q, embeddedSplit (.bridge a b) T = some q := by
    cases hs : embeddedSplit (.bridge a b) T with
    | none => simp [retainedEmbedding, hs] at hT
    | some q => exact ⟨q, rfl⟩
  obtain ⟨⟨A', B'⟩, hs'⟩ : ∃ q, embeddedSplit (.bridge a b) U = some q := by
    cases hs' : embeddedSplit (.bridge a b) U with
    | none => simp [retainedEmbedding, hs'] at hU
    | some q => exact ⟨q, rfl⟩
  have hT' : (if a.perimeter ≤ b.perimeter then B else A) = T' := by
    simpa [retainedEmbedding, hs] using hT
  have hU' : (if a.perimeter ≤ b.perimeter then B' else A') = U' := by
    simpa [retainedEmbedding, hs'] using hU
  obtain ⟨-, -, -, -, hA, hB, A₀, hre, e, ⟨e1, e2, -, e3⟩, eA, eB, cA, cB, -, eP⟩ :=
    P506.embeddedSplit_certificate hs
  obtain ⟨-, -, -, -, hA', hB', A₀', hre', e', ⟨e1', e2', -, e3'⟩, eA', eB', cA', cB', -, eP'⟩ :=
    P506.embeddedSplit_certificate hs'
  have r0 := root_at gT (e := e) e3
  have r0' := root_at gU (e := e') e3'
  obtain ⟨⟨F, i, s, t, d, rfl, rfl⟩, -⟩ := h
  have hAF : A.filling = A'.filling := P503.represents_unique a hA hA'
  have hBF : B.filling = B'.filling := P503.represents_unique b hB hB'
  obtain ⟨hp, -, cr1, hre⟩ := hre
  obtain ⟨hp', -, cr1', hre'⟩ := hre'
  have hpa : a.perimeter = A.filling.1 := P503.represents_perimeter hA
  have hpb : b.perimeter = B.filling.1 := P503.represents_perimeter hB
  obtain ⟨FA, dA, tA, bA⟩ := A
  obtain ⟨FA', dA', tA', bA'⟩ := A'
  obtain ⟨FB, dB, tB, bB⟩ := B
  obtain ⟨FB', dB', tB', bB'⟩ := B'
  obtain ⟨FC, dC, tC, bC⟩ := A₀
  obtain ⟨FC', dC', tC', bC'⟩ := A₀'
  dsimp only at *
  subst hAF hBF
  change bC = d at cA; change bC' = d at cA'; change bB = d at cB; change bB' = d at cB'
  -- the first side before its new root
  have hC : FC = FC' := by
    obtain ⟨p, FA⟩ := FA
    obtain ⟨q, FC⟩ := FC
    obtain ⟨q', FC'⟩ := FC'
    dsimp only at hp hp'
    subst hp hp'
    by_cases h0 : p = 0
    · rw [ite_eq_left h0] at hre hre'
      cases hre; cases hre'; rfl
    · rw [ite_eq_right h0] at hre hre'
      obtain ⟨r, f, h1, h2, h3, h4, h5, -⟩ := hre
      obtain ⟨r', f', h1', h2', h3', h4', h5', -⟩ := hre'
      exact congrArg (Sigma.mk p) (P503.reroot_source_unique (reroot_code h0 h1 h2 h3 h4 h5)
        (reroot_code h0 h1' h2' h3' h4' h5'))
  subst hC
  have he : e = e' := maps_eq F.2 _ _ e e' e1 e2 e1' e2' r0
    (Option.some.inj (r0'.symm.trans r0))
  subst he
  by_cases hab : a.perimeter ≤ b.perimeter
  · rw [ite_eq_left hab] at hT' hU'
    subst hT' hU'
    have hw : ∃ (F : S08.Filling) (i : DiskDart F.2 → DiskDart G.2) (s : Flag m) (t : Flag n) (b : Bool),
        (⟨FB, dB, tB, bB⟩ : EmbeddedDisk M) = ⟨F, fun a => u (i a), s, b⟩ ∧
        (⟨FB, dB', tB', bB'⟩ : EmbeddedDisk N) = ⟨F, fun a => v (i a), t, b⟩ := by
      refine ⟨FB, fun x => i (e (.inl (.inr x))), tB, tB', bB, ?_, ?_⟩
      · congr 1; exact funext eB
      · rw [cB, ← cB']; congr 1; exact funext eB'
    rcases Nat.eq_zero_or_pos FB.1 with h0 | h0
    · refine ⟨hw, i (e (.inr false)), ?_, ?_, ?_⟩
      · rw [P1285.tip_none _ h0]; exact eP h0
      · rw [P1285.tip_none _ h0]; exact eP' h0
      · change _ = bB
        rw [cB]; exact P1284.geometry_rim gT ⟨0, r0⟩
    · exact same_pos gT' hw h0
  · rw [ite_eq_right hab] at hT' hU'
    subst hT' hU'
    have h0 : 0 < FA.1 := by omega
    have h0' : FC.1 ≠ 0 := by omega
    rw [ite_eq_right h0'] at hre hre'
    obtain ⟨r, f, h1, h2, h3, h4, -, h6⟩ := hre
    obtain ⟨r', f', h1', h2', h3', h4', -, h6'⟩ := hre'
    have hf : f = f' := maps_eq' FA.2 FC.2 f f' h3 h4 h3' h4'
      (h2.trans ((h1.symm.trans h1').trans h2'.symm))
    subst hf
    refine same_pos gT' ⟨FA, fun x => i (e (.inl (.inl (f x)))), tA, tA', bA, ?_, ?_⟩ h0
    · congr 1; exact funext fun x => (h6 x).trans (eA _)
    · have : bA = bA' := by rw [cr1, cr1', cA, cA']
      rw [this]; congr 1; exact funext fun x => (h6' x).trans (eA' _)

theorem same_ring {q : ℕ} {side : Side} {runs : List ℕ} {a b : DiskCode} {T T' : EmbeddedDisk M}
    {U U' : EmbeddedDisk N}
    (gT : P506.DiskGeometry T) (gU : P506.DiskGeometry U) (gT' : P506.DiskGeometry T')
    (h : Same u v T U) (hT : retainedEmbedding (.ring q side runs a b) T = some T')
    (hU : retainedEmbedding (.ring q side runs a b) U = some U') : Same u v T' U' := by
  obtain ⟨⟨A, B⟩, hs⟩ : ∃ z, embeddedSplit (.ring q side runs a b) T = some z := by
    cases hs : embeddedSplit (.ring q side runs a b) T with
    | none => simp [retainedEmbedding, hs] at hT
    | some z => exact ⟨z, rfl⟩
  obtain ⟨⟨A', B'⟩, hs'⟩ : ∃ z, embeddedSplit (.ring q side runs a b) U = some z := by
    cases hs' : embeddedSplit (.ring q side runs a b) U with
    | none => simp [retainedEmbedding, hs'] at hU
    | some z => exact ⟨z, rfl⟩
  have hT' : B = T' := by simpa [retainedEmbedding, hs] using hT
  have hU' : B' = U' := by simpa [retainedEmbedding, hs'] using hU
  subst hT' hU'
  obtain ⟨-, -, -, -, hA, hB, E, hre, -, -, -, e, ⟨e1, e2, -, e3⟩, -, eE, -, cE, eP, -⟩ :=
    P506.embeddedSplit_certificate hs
  obtain ⟨-, -, -, -, hA', hB', E', hre', -, -, -, e', ⟨e1', e2', -, e3'⟩, -, eE', -, cE', eP', -⟩ :=
    P506.embeddedSplit_certificate hs'
  have r0 := root_at gT (e := e) e3
  have r0' := root_at gU (e := e') e3'
  obtain ⟨⟨F, i, s, t, d, rfl, rfl⟩, -⟩ := h
  have hAF : A.filling = A'.filling := P503.represents_unique a hA hA'
  have hBF : B.filling = B'.filling := P503.represents_unique b hB hB'
  obtain ⟨hp, -, cr1, hre⟩ := hre
  obtain ⟨hp', -, cr1', hre'⟩ := hre'
  obtain ⟨FA, dA, tA, bA⟩ := A
  obtain ⟨FA', dA', tA', bA'⟩ := A'
  obtain ⟨FB, dB, tB, bB⟩ := B
  obtain ⟨FB', dB', tB', bB'⟩ := B'
  obtain ⟨FC, dC, tC, bC⟩ := E
  obtain ⟨FC', dC', tC', bC'⟩ := E'
  dsimp only at *
  subst hAF hBF
  change bC = d at cE; change bC' = d at cE'
  have hC : FC = FC' := by
    obtain ⟨p, FB⟩ := FB
    obtain ⟨q, FC⟩ := FC
    obtain ⟨q', FC'⟩ := FC'
    dsimp only at hp hp'
    subst hp hp'
    by_cases h0 : p = 0
    · rw [ite_eq_left h0] at hre hre'
      cases hre; cases hre'; rfl
    · rw [ite_eq_right h0] at hre hre'
      obtain ⟨r, f, h1, h2, h3, h4, h5, -⟩ := hre
      obtain ⟨r', f', h1', h2', h3', h4', h5', -⟩ := hre'
      exact congrArg (Sigma.mk p) (P503.reroot_source_unique (reroot_code h0 h1 h2 h3 h4 h5)
        (reroot_code h0 h1' h2' h3' h4' h5'))
  subst hC
  have he : e = e' := maps_eq F.2 _ _ e e' e1 e2 e1' e2' r0
    (Option.some.inj (r0'.symm.trans r0))
  subst he
  by_cases h0 : FC.1 = 0
  · rw [ite_eq_left h0] at hre hre'
    cases hre; cases hre'
    refine ⟨⟨FB, fun x => i (e (.inl (.inl (.inr x)))), tB, tB', bB, ?_, ?_⟩,
      i (e (.inl (.inr false))), ?_, ?_, ?_⟩
    · congr 1; exact funext eE
    · rw [cE, ← cE']; congr 1; exact funext eE'
    · rw [P1285.tip_none _ h0]; exact eP h0
    · rw [P1285.tip_none _ h0]; exact eP' h0
    · change _ = bB
      rw [cE]; exact P1284.geometry_rim gT ⟨0, r0⟩
  · rw [ite_eq_right h0] at hre hre'
    obtain ⟨r, f, h1, h2, h3, h4, -, h6⟩ := hre
    obtain ⟨r', f', h1', h2', h3', h4', -, h6'⟩ := hre'
    have hf : f = f' := maps_eq' FB.2 FC.2 f f' h3 h4 h3' h4'
      (h2.trans ((h1.symm.trans h1').trans h2'.symm))
    subst hf
    refine same_pos gT' ⟨FB, fun x => i (e (.inl (.inl (.inr (f x))))), tB, tB', bB, ?_, ?_⟩
      (show 0 < FB.1 by omega)
    · congr 1; exact funext fun x => (h6 x).trans (eE _)
    · have : bB = bB' := by rw [cr1, cr1', cE, cE']
      rw [this]; congr 1; exact funext fun x => (h6' x).trans (eE' _)

/-- **The states of the two segments correspond.** -/
theorem segment_same (p fuel : ℕ) (c : DiskCode) (T : EmbeddedDisk M) (U : EmbeddedDisk N)
    (hT : P1253.Good (c, T)) (hU : P1253.Good (c, U)) (h : Same u v T U) :
    List.Forall₂ (Same u v) (embeddedSegment p fuel c T) (embeddedSegment p fuel c U) := by
  induction fuel generalizing c T U with
  | zero => exact .cons h .nil
  | succ fuel ih =>
    by_cases hb : InBand p c.perimeter ∧ c ≠ .point
    · obtain ⟨T', h1, h2, h3, -⟩ := P1288.step P1282.Gap2_of P1283.Gap3_of P1253.inheritance
        hT.wf hb.2 hT.rep hT.geo
      obtain ⟨U', k1, k2, k3, -⟩ := P1288.step P1282.Gap2_of P1283.Gap3_of P1253.inheritance
        hU.wf hb.2 hU.rep hU.geo
      have hw := retained_wf c hT.wf
      have hs : Same u v T' U' := by
        cases c with
        | point => exact (hb.2 rfl).elim
        | bridge a b => exact same_bridge hT.geo hU.geo h3 h h1 k1
        | ring q s r a b => exact same_ring hT.geo hU.geo h3 h h1 k1
      simp only [embeddedSegment, ite_eq_left hb, h1, k1]
      exact .cons h (ih c.retained T' U' ⟨hw, h2, h3⟩ ⟨hw, k2, k3⟩ hs)
    · simp only [embeddedSegment, ite_eq_right hb]
      exact .cons h .nil

end
end CriticalFK.P1742
#print axioms CriticalFK.P1742.segment_same
