import CriticalFK.P487Attach

/-! The survivor of one step of the peeling is determined by the disk and the step. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P487
open S03 Function I01 S08 S48 F14 P160

theorem bd_none {p : ℕ} (D : Disk p) (hp : p = 0) (k : ℕ) : boundaryDart D k = none := by
  cases D with
  | inl u => rfl
  | inr T => exact absurd T.2.property.1 (by omega)

theorem bd_small {p : ℕ} {D : Disk p} {k : ℕ} {a : DiskDart D} (h : boundaryDart D k = some a) :
    ∃ m < p, boundaryDart D m = some a :=
  ⟨k % p, Nat.mod_lt _ (pos_of_bd h), by rw [boundary_mod, h]⟩

/-- `E` sits inside of `T`: the maps agree away from the boundary of `E`. -/
structure Emb (E T : Filling) (u : DiskDart E.2 → DiskDart T.2) : Prop where
  inj : Injective u
  flip : ∀ a, diskFlip T.2 (u a) = u (diskFlip E.2 a)
  next : ∀ a, (∀ k, boundaryDart E.2 k ≠ some a) → diskNext T.2 (u a) = u (diskNext E.2 a)
  cross : ∀ a, diskCrossed T.2 (u a) ↔ diskCrossed E.2 a

variable {E E' T : Filling} {u : DiskDart E.2 → DiskDart T.2} {u' : DiskDart E'.2 → DiskDart T.2}

theorem emb_map (h : Emb E T u) (h' : Emb E' T u') (hq : E.1 = E'.1)
    (hb : ∀ k < E.1, (boundaryDart E.2 k).map u = (boundaryDart E'.2 k).map u') (a : DiskDart E.2) :
    ∃ a', u a = u' a' := by
  have hbd : ∀ k a, boundaryDart E.2 k = some a → ∃ a', u a = u' a' := by
    intro k a hk
    obtain ⟨m, hm, h1⟩ := bd_small hk
    have := hb m hm
    rw [h1] at this
    obtain ⟨a', -, h2⟩ := Option.map_eq_some_iff.1 this.symm
    exact ⟨a', h2.symm⟩
  refine connected E.2 (S := fun a => ∃ a', u a = u' a') (hbd 0) ?_ ?_ a
  · rintro a ⟨a', ha⟩
    by_cases h1 : ∃ k, boundaryDart E.2 k = some a
    · obtain ⟨k, hk⟩ := h1
      exact hbd (k + 1) _ (bd_next E.2 hk)
    · push Not at h1
      refine ⟨diskNext E'.2 a', ?_⟩
      rw [← h.next a h1, ha, h'.next a' fun k hk => ?_]
      obtain ⟨m, hm, h2⟩ := bd_small hk
      have := hb m (by omega)
      rw [h2] at this
      obtain ⟨x, hx, h3⟩ := Option.map_eq_some_iff.1 this
      exact h1 m (by rw [hx, h.inj (h3.trans ha.symm)])
  · rintro a ⟨a', ha⟩
    exact ⟨diskFlip E'.2 a', by rw [← h.flip, ha, h'.flip]⟩

theorem emb_unique (h : Emb E T u) (h' : Emb E' T u') (hq : E.1 = E'.1)
    (hb : ∀ k < E.1, (boundaryDart E.2 k).map u = (boundaryDart E'.2 k).map u') :
    ∃ ψ : DiskDart E.2 ≃ DiskDart E'.2, (∀ a, u a = u' (ψ a)) ∧
      (∀ a, ψ (diskFlip E.2 a) = diskFlip E'.2 (ψ a)) ∧
      (∀ a, ψ (diskNext E.2 a) = diskNext E'.2 (ψ a)) ∧
      (∀ a, diskCrossed E.2 a ↔ diskCrossed E'.2 (ψ a)) ∧
      ∀ k < E.1, (boundaryDart E.2 k).map ψ = boundaryDart E'.2 k := by
  choose m hm using emb_map h h' hq hb
  have mb : ∀ k < E.1, (boundaryDart E.2 k).map m = boundaryDart E'.2 k := by
    intro k hk
    obtain ⟨a, ha⟩ := bd_exists E.2 (by omega) k
    obtain ⟨a', ha'⟩ := bd_exists E'.2 (by omega) k
    have := hb k hk
    rw [ha, ha'] at this ⊢
    exact congrArg some (h'.inj ((hm a).symm.trans (Option.some.inj this)))
  have hbij : Bijective m := by
    refine ⟨fun a b hab => h.inj (by rw [hm, hm, hab]), fun a' => ?_⟩
    obtain ⟨a, ha⟩ := emb_map h' h hq.symm (fun k hk => (hb k (by omega)).symm) a'
    exact ⟨a, h'.inj (by rw [← hm, ha])⟩
  refine ⟨Equiv.ofBijective m hbij, hm, fun a => h'.inj ?_, fun a => ?_, fun a => ?_, mb⟩
  · change u' (m _) = u' (diskFlip _ (m a))
    rw [← hm, ← h'.flip, ← hm, h.flip]
  · change m _ = diskNext _ (m a)
    by_cases h1 : ∃ k, boundaryDart E.2 k = some a
    · obtain ⟨k, hk⟩ := h1
      obtain ⟨k, hkp, hk⟩ := bd_small hk
      have e1 := mb k hkp
      rw [hk] at e1
      have e2 := mb ((k + 1) % E.1) (Nat.mod_lt _ (by omega))
      have e3 : (k + 1) % E.1 = (k + 1) % E'.1 := by rw [← hq]
      rw [boundary_mod, bd_next E.2 hk, e3, boundary_mod, bd_next E'.2 e1.symm] at e2
      exact Option.some.inj e2
    · push Not at h1
      refine h'.inj ?_
      rw [← hm, ← h.next a h1, hm, h'.next _ fun k hk => ?_]
      obtain ⟨m', hm', h2⟩ := bd_small hk
      rw [← mb m' (by omega)] at h2
      obtain ⟨x, hx, h3⟩ := Option.map_eq_some_iff.1 h2
      exact h1 m' (by rw [hx, hbij.1 h3])
  · change _ ↔ diskCrossed _ (m a)
    rw [← h'.cross, ← hm, h.cross]

theorem auto_id {p : ℕ} (D : Disk p) (ψ : DiskDart D → DiskDart D)
    (hf : ∀ a, ψ (diskFlip D a) = diskFlip D (ψ a)) (hn : ∀ a, ψ (diskNext D a) = diskNext D (ψ a))
    (h0 : (boundaryDart D 0).map ψ = boundaryDart D 0) (a : DiskDart D) : ψ a = a := by
  refine connected D (S := fun a => ψ a = a) (fun a ha => ?_) (fun a h => ?_) (fun a h => ?_) a
  · rw [ha] at h0; exact Option.some.inj h0
  · rw [hn, h]
  · rw [hf, h]

theorem piece_eq {D : Filling} {E E' : Piece D} (hq : E.filling.1 = E'.filling.1)
    (ψ : DiskDart E.filling.2 ≃ DiskDart E'.filling.2) (hd : ∀ a, E.dart a = E'.dart (ψ a))
    (hf : ∀ a, ψ (diskFlip E.filling.2 a) = diskFlip E'.filling.2 (ψ a))
    (hn : ∀ a, ψ (diskNext E.filling.2 a) = diskNext E'.filling.2 (ψ a))
    (hc : ∀ a, diskCrossed E.filling.2 a ↔ diskCrossed E'.filling.2 (ψ a))
    (h0 : (boundaryDart E.filling.2 0).map ψ = boundaryDart E'.filling.2 0) : E = E' := by
  obtain ⟨⟨p, F⟩, d⟩ := E
  obtain ⟨⟨p', F'⟩, d'⟩ := E'
  obtain rfl : p = p' := hq
  obtain rfl : F = F' := rigid ψ hf hn hc h0
  have : d = d' := funext fun a => (hd a).trans (congrArg d' (auto_id F ψ hf hn h0 a))
  rw [this]

/-- Two survivors with the same new root and the same boundary darts are equal. -/
theorem survivor_eq {E E' : Piece T} {E₀ E₀' : Filling} {i : ℕ}
    {r : DiskDart E.filling.2 ≃ DiskDart E₀.2} {r' : DiskDart E'.filling.2 ≃ DiskDart E₀'.2}
    (hr : IsReroot E.filling E₀ i r) (hr' : IsReroot E'.filling E₀' i r')
    {u : DiskDart E₀.2 → DiskDart T.2} {u' : DiskDart E₀'.2 → DiskDart T.2}
    (h : Emb E₀ T u) (h' : Emb E₀' T u') (hq : E₀.1 = E₀'.1)
    (hb : ∀ k < E₀.1, (boundaryDart E₀.2 k).map u = (boundaryDart E₀'.2 k).map u')
    (hd : ∀ a, E.dart a = u (r a)) (hd' : ∀ a, E'.dart a = u' (r' a)) : E = E' := by
  obtain ⟨ψ, p1, p2, p3, p4, p5⟩ := emb_unique h h' hq hb
  have hq1 := hr.1
  have hq2 := hr'.1
  refine piece_eq (by omega) (r.trans (ψ.trans r'.symm)) ?_ ?_ ?_ ?_ ?_
  · intro a
    rw [hd, hd', p1]; simp
  · intro a
    simp only [Equiv.trans_apply, hr.2.1, p2]
    rw [Equiv.symm_apply_eq, hr'.2.1]; simp
  · intro a
    simp only [Equiv.trans_apply, hr.2.2.1, p3]
    rw [Equiv.symm_apply_eq, hr'.2.2.1]; simp
  · intro a
    simp only [Equiv.trans_apply]
    rw [hr.2.2.2.1, p4, hr'.2.2.2.1]; simp
  · rcases Nat.eq_zero_or_pos E₀.1 with h0 | h0
    · rw [bd_none E.filling.2 (by omega), bd_none E'.filling.2 (by omega)]; rfl
    · have e1 := hr.2.2.2.2 0 (by omega)
      have e2 := hr'.2.2.2.2 0 (by omega)
      have e3 := p5 ((0 + i) % E₀.1) (Nat.mod_lt _ h0)
      have e5 : (0 + i) % E₀.1 = (0 + i) % E₀'.1 := by rw [← hq]
      rw [← e1, e5, ← e2] at e3
      have e4 := congrArg (Option.map r'.symm) e3
      simp only [Option.map_map] at e4
      rw [show (r'.symm ∘ r' : _ → _) = id by funext x; simp, Option.map_id] at e4
      exact e4

/-! ### Bridges -/

section
variable {p q : ℕ} {A : Disk p} {B : Disk q}

theorem emb_left {e : BridgeDart A B ≃ DiskDart T.2}
    (h : IsJoin T (bridgeFlip A B) (bridgeNext A B) (bridgeCrossed A B) (.inr false) e) :
    Emb ⟨p, A⟩ T (fun a => e (.inl (.inl a))) where
  inj a b hab := Sum.inl.inj (Sum.inl.inj (e.injective hab))
  flip a := (h.1 _).symm
  next a ha := (h.2.1 _).symm.trans (congrArg e (ite_eq_right (ha _)))
  cross a := (h.2.2.1 (.inl (.inl a))).symm

theorem emb_right {e : BridgeDart A B ≃ DiskDart T.2}
    (h : IsJoin T (bridgeFlip A B) (bridgeNext A B) (bridgeCrossed A B) (.inr false) e) :
    Emb ⟨q, B⟩ T (fun a => e (.inl (.inr a))) where
  inj a b hab := Sum.inr.inj (Sum.inl.inj (e.injective hab))
  flip a := (h.1 _).symm
  next a ha := (h.2.1 _).symm.trans (congrArg e (ite_eq_right (ha _)))
  cross a := (h.2.2.1 (.inl (.inr a))).symm

theorem emb_left_bd {e : BridgeDart A B ≃ DiskDart T.2} (hT : p + q + 2 = T.1)
    (h : IsJoin T (bridgeFlip A B) (bridgeNext A B) (bridgeCrossed A B) (.inr false) e)
    {k : ℕ} (hk : k < p) :
    (boundaryDart A k).map (fun a => e (.inl (.inl a))) = boundaryDart T.2 (k + 1) := by
  obtain ⟨a, ha⟩ := bd_exists A (by omega) k
  rw [h.2.2.2 _ (by omega), iter_left hk ha, ha]; rfl

theorem emb_right_bd {e : BridgeDart A B ≃ DiskDart T.2} (hT : p + q + 2 = T.1)
    (h : IsJoin T (bridgeFlip A B) (bridgeNext A B) (bridgeCrossed A B) (.inr false) e)
    {k : ℕ} (hk : k < q) :
    (boundaryDart B k).map (fun a => e (.inl (.inr a))) = boundaryDart T.2 (p + 2 + k) := by
  obtain ⟨a, ha⟩ := bd_exists B (by omega) k
  rw [h.2.2.2 _ (by omega), iter_right hk ha, ha]; rfl
end

/-! ### Rings -/

section
variable {k q : ℕ} {D : Disk k} {F : Disk q} {w : List Bool}

theorem emb_ring (H : RW D F w) {e : FaceDart D F w.length ≃ DiskDart T.2}
    (h : IsJoin T (faceFlip D F) (faceNext D F w) (faceCrossed D F) (.inl (.inr false)) e) :
    Emb ⟨q, F⟩ T (fun a => e (.inl (.inl (.inr a)))) where
  inj a b hab := Sum.inr.inj (Sum.inl.inj (Sum.inl.inj (e.injective hab)))
  flip a := (h.1 _).symm
  next a ha := (h.2.1 _).symm.trans (congrArg e (by
    rcases H.next_outer a with ⟨i, _, _, h3, _⟩ | ⟨_, h4⟩
    · exact absurd h3 (ha _)
    · rw [h4, ite_eq_right (ha _)]))
  cross a := (h.2.2.1 (.inl (.inl (.inr a)))).symm

/-- All values of the count are attained at a base. -/
theorem exists_base {r : ℕ} (h : r < ct w w.length) :
    ∃ i : Fin w.length, w[i] = true ∧ ct w i.val = r := by
  have h1 : ∃ j, r < ct w j := ⟨_, h⟩
  let j := Nat.find h1
  have h2 : r < ct w j := Nat.find_spec h1
  have h3 : j ≤ w.length := Nat.find_min' h1 h
  have h4 : j ≠ 0 := fun h0 => by rw [h0] at h2; simp [ct] at h2
  have h5 : ¬ r < ct w (j - 1) := Nat.find_min h1 (by omega)
  have h6 := ct_succ (⟨j - 1, by omega⟩ : Fin w.length)
  simp only [show j - 1 + 1 = j by omega] at h6
  refine ⟨⟨j - 1, by omega⟩, ?_, ?_⟩
  · by_contra h7
    simp only [h7, Bool.false_eq_true, ite_false] at h6; omega
  · split_ifs at h6 <;> simp only at h6 ⊢ <;> omega
end

section
variable {k k' q q' : ℕ} {D : Disk k} {D' : Disk k'} {F : Disk q} {F' : Disk q'} {w : List Bool}

/-- The links of the ring are determined by the root. -/
theorem links_eq (H : RW D F w) (H' : RW D' F' w) {e : FaceDart D F w.length ≃ DiskDart T.2}
    {e' : FaceDart D' F' w.length ≃ DiskDart T.2} (hT : 0 < T.1)
    (h : IsJoin T (faceFlip D F) (faceNext D F w) (faceCrossed D F) (.inl (.inr false)) e)
    (h' : IsJoin T (faceFlip D' F') (faceNext D' F' w) (faceCrossed D' F') (.inl (.inr false)) e') :
    ∀ (m : ℕ) (hm : m < w.length) (b : Bool), e (.inr (⟨m, hm⟩, b)) = e' (.inr (⟨m, hm⟩, b)) := by
  have hroot : e (.inl (.inr false)) = e' (.inl (.inr false)) :=
    Option.some.inj ((h.2.2.2 0 hT).symm.trans (h'.2.2.2 0 hT))
  have hflip : e (.inl (.inr true)) = e' (.inl (.inr true)) :=
    (h.1 (.inl (.inr false))).trans ((congrArg _ hroot).trans (h'.1 (.inl (.inr false))).symm)
  have h0 : e (.inr (⟨0, H.pos⟩, true)) = e' (.inr (⟨0, H.pos⟩, true)) := by
    obtain ⟨i, -, i2, i3⟩ := H.next_flipRoot
    obtain ⟨i', -, j2, j3⟩ := H'.next_flipRoot
    have z : ∀ i : Fin w.length, ct w i.val = 0 → i = ⟨0, H.pos⟩ := by
      intro i hi
      by_contra hne
      have : 0 < i.val := Nat.pos_of_ne_zero fun h => hne (Fin.ext h)
      have := H.ct_pos this; omega
    rw [z i i2] at i3
    rw [z i' j2] at j3
    rw [← i3, ← j3, h.2.1, h'.2.1, hflip]
  have cross : ∀ i : Fin w.length, ∀ b, e (.inr (i, b)) = e' (.inr (i, b)) →
      e (.inr (i, !b)) = e' (.inr (i, !b)) := by
    intro i b hb
    have n1 : faceNext D F w (.inr (i, w[i])) = .inr (i, !w[i]) := ite_eq_left rfl
    have n2 : faceNext D' F' w (.inr (i, w[i])) = .inr (i, !w[i]) := ite_eq_left rfl
    by_cases hw : b = w[i]
    · subst hw
      rw [← n1, ← n2, h.2.1, h'.2.1, hb]
    · have hw' : b = !w[i] := by cases b <;> cases h9 : w[i] <;> simp_all
      subst hw'
      rw [Bool.not_not]
      apply next_inj T.2
      rw [← h.2.1, ← h'.2.1, n1, n2, hb]
  intro m
  induction m with
  | zero =>
    intro hm b
    cases b
    · exact cross _ true h0
    · exact h0
  | succ m ih =>
    intro hm b
    have e1 : cyclicNext (⟨m, by omega⟩ : Fin w.length) = ⟨m + 1, hm⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hm)
    have e2 : e (.inr (⟨m + 1, hm⟩, false)) = e' (.inr (⟨m + 1, hm⟩, false)) := by
      rw [← e1]
      exact (h.1 (.inr (⟨m, by omega⟩, true))).trans
        ((congrArg _ (ih (by omega) true)).trans (h'.1 (.inr (⟨m, by omega⟩, true))).symm)
    cases b
    · exact e2
    · exact cross _ false e2

theorem ring_bd_eq (H : RW D F w) (H' : RW D' F' w) (hq : q = q')
    {e : FaceDart D F w.length ≃ DiskDart T.2}
    {e' : FaceDart D' F' w.length ≃ DiskDart T.2} (hT : 0 < T.1) (hper : T.1 + ct w w.length = q + 2)
    (h : IsJoin T (faceFlip D F) (faceNext D F w) (faceCrossed D F) (.inl (.inr false)) e)
    (h' : IsJoin T (faceFlip D' F') (faceNext D' F' w) (faceCrossed D' F') (.inl (.inr false)) e')
    {r : ℕ} (hr : r < q) : (boundaryDart F r).map (fun a => e (.inl (.inl (.inr a)))) =
      (boundaryDart F' r).map (fun a => e' (.inl (.inl (.inr a)))) := by
  obtain ⟨a, ha⟩ := bd_exists F (by omega) r
  obtain ⟨a', ha'⟩ := bd_exists F' (by omega) r
  rw [ha, ha']
  refine congrArg some ?_
  beta_reduce
  have hn := H.ct_pos H.pos
  rcases Nat.lt_or_ge r (ct w w.length - 1) with h1 | h1
  · obtain ⟨i, i1, i2⟩ := exists_base (w := w) (r := r + 1) (by omega)
    have n1 : faceNext D F w (.inr (i, false)) = .inl (.inl (.inr a)) := by
      rw [next_ring, i1, ite_eq_right (by simp), ring_base_true i1, ite_eq_right (by omega), i2]
      simp [ha]
    have n2 : faceNext D' F' w (.inr (i, false)) = .inl (.inl (.inr a')) := by
      rw [next_ring, i1, ite_eq_right (by simp), ring_base_true i1, ite_eq_right (by omega), i2]
      simp [ha']
    rw [← n1, ← n2, h.2.1, h'.2.1, links_eq H H' hT h h' i.val i.isLt false]
  · obtain ⟨j, rfl⟩ : ∃ j, r = ct w w.length - 1 + j := ⟨r - (ct w w.length - 1), by omega⟩
    have n1 := H.iter hr ha
    have n2 := H'.iter (by omega) ha'
    have b1 := h.2.2.2 (j + 1) (by omega)
    have b2 := h'.2.2.2 (j + 1) (by omega)
    rw [n1] at b1
    rw [n2] at b2
    exact Option.some.inj (b1.symm.trans b2)
end

theorem survivor_unique {a : Step} {C E C' E' : Piece T} (hT : 0 < T.1) (hn : ∀ s runs,
    a = .face s runs → 2 ≤ T.1) (h : Attach T a C E) (h' : Attach T a C' E') : E = E' := by
  rcases a with ⟨_ | _, j⟩ | ⟨s, runs⟩
  · obtain ⟨hj, E₀, r, e, hr, hper, hjn, -, hE⟩ := h
    obtain ⟨hj', E₀', r', e', hr', hper', hjn', -, hE'⟩ := h'
    have hq : E₀.1 = E₀'.1 := by omega
    rw [← hq] at hr'
    refine survivor_eq hr hr' (emb_right hjn) (emb_right hjn') hq (fun k hk => ?_) hE hE'
    refine (emb_right_bd hper hjn hk).trans ?_
    rw [show C.filling.1 + 2 + k = C'.filling.1 + 2 + k by omega]
    exact (emb_right_bd hper' hjn' (by omega)).symm
  · obtain ⟨hj, E₀, r, e, hr, hper, hjn, -, hE⟩ := h
    obtain ⟨hj', E₀', r', e', hr', hper', hjn', -, hE'⟩ := h'
    have hq : E₀.1 = E₀'.1 := by omega
    rw [← hq] at hr'
    refine survivor_eq hr hr' (emb_left hjn) (emb_left hjn') hq (fun k hk => ?_) hE hE'
    exact (emb_left_bd hper hjn hk).trans (emb_left_bd hper' hjn' (by omega)).symm
  · have h2 := hn s runs rfl
    obtain ⟨h0, hC, E₀, r, e, hr, hper, hjn, -, hE⟩ := h
    obtain ⟨-, hC', E₀', r', e', hr', hper', hjn', -, hE'⟩ := h'
    have hq : E₀.1 = E₀'.1 := by omega
    rw [← hq] at hr'
    have H := run_RW C.filling.2 E₀.2 s (runs := runs) h0 hC (by omega)
    have H' := run_RW C'.filling.2 E₀'.2 s (runs := runs) h0 hC' (by omega)
    refine survivor_eq hr hr' (emb_ring H hjn) (emb_ring H' hjn') hq (fun k hk => ?_) hE hE'
    exact ring_bd_eq H H' hq hT (by rw [run_ct]; omega) hjn hjn' hk

#print axioms survivor_unique
end CriticalFK.P487
