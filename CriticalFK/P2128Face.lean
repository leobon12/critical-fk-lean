import CriticalFK.P2128Step

/-! P2128: one ring step in two scenes. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2128
open I01 S03 S08 P490 P656 P659 P2127 P872

section one
variable {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)} {e : PeelEvent (ST1.representative x.1.1)} {s : F14.Side} {runs : List ℕ}

/-- The ring of a step in one scene: its letters i with the bases q i. -/
structure Ringed (x : FiniteSample k) (z : PeelState (ST1.representative x.1.1)) (e : PeelEvent (ST1.representative x.1.1)) (s : F14.Side) (runs : List ℕ)
    (δ : Fin (runWord s runs).length → Bool → TutteSide (ST1.representative x.1.1)) (A : TutteSide (ST1.representative x.1.1)) : Prop where
  loop : Loop (ST1.representative x.1.1) (fun i : Fin (runWord s runs).length => (runWord s runs)[i]) δ z.disk.blue
  list : ringOf x z e = rl (fun i : Fin (runWord s runs).length => (runWord s runs)[i]) δ (List.finRange _)
  panel : facePanel x z e = panelOf (fun i : Fin (runWord s runs).length => (runWord s runs)[i]) δ runs.length fun i => P1351.baseAt s runs i
  mine : ∀ i b, δ i b ∈ range z.disk.dart ∧ δ i b ∉ range e.child.dart ∧ δ i b ∉ range e.after.disk.dart
  act : lb A = z.frame.active
  off : A ∉ range e.after.disk.dart ∧ tutteFlip _ A ∉ range e.after.disk.dart
  root : ∀ i, (runWord s runs)[i] = true → ct (runWord s runs) true i.val = 0 → tutteNext _ (δ i (!(runWord s runs)[i])) = tutteFlip _ A
  outer : ∀ i, (runWord s runs)[i] = true → ct (runWord s runs) true i.val ≠ 0 → e.after.disk.boundary[ct (runWord s runs) true i.val - 1]? = some (lb (tutteNext _ (δ i (!(runWord s runs)[i]))))
  inner : ∀ i, (runWord s runs)[i] = false → ∃ a, boundaryDart e.child.filling.2 ((e.child.filling.1 - ct (runWord s runs) false i.val) % e.child.filling.1) = some a ∧
    tutteNext _ (δ i (!(runWord s runs)[i])) = e.child.dart a

theorem ringed_of (H : Go x z e) (hs : e.step = .face s runs) : ∃ δ A, Ringed x z e s runs δ A := by
  obtain ⟨g, hg, hp, hl, hb⟩ := face_loop H.loc H.ev hs
  obtain ⟨⟨a1, a2, a3, a4⟩, a5, a6⟩ := hg
  have hF := P1172.event_face H.ev hs
  have a4 : lb (z.disk.dart (g (.inl (.inr false)))) = z.frame.active := a4
  have a7 : z.disk.dart (g (.inl (.inr true))) = tutteFlip _ (z.disk.dart (g (.inl (.inr false)))) := by rw [← H.loc.flip, ← a1]; rfl
  have ne {u v} (h : z.disk.dart (g u) = z.disk.dart (g v)) : u = v := g.injective (H.ev.1.1 h)
  have q1 : z.disk.dart (g (.inl (.inr false))) ∉ range e.after.disk.dart := by
    rintro ⟨a, ha⟩; rw [a6] at ha; cases ne ha
  have q2 : z.disk.dart (g (.inl (.inr true))) ∉ range e.after.disk.dart := by
    rintro ⟨a, ha⟩; rw [a6] at ha; cases ne ha
  refine ⟨_, z.disk.dart (g (.inl (.inr false))), hl, ?_, hp, fun i b => ⟨⟨_, rfl⟩, ?_, ?_⟩, a4, ⟨q1, a7 ▸ q2⟩, fun i h1 h2 => ?_, fun i h1 h2 => ?_, fun i h1 => ?_⟩
  · unfold ringOf
    rw [hs]
    dsimp only
    rw [hp, sides_panel hl]
    congr 1
    refine List.filter_eq_self.2 fun i _ => ?_
    have h3 : ((runWord s runs).take (i.val + 1)).count true - 1 < runs.length := by
      have := P1646.number_lt (runWord s runs) (i.val+1) (by rw [run_true]; exact hF.1)
      rwa [run_true] at this
    simp only [Nat.zero_le, true_and, decide_eq_true_eq]
    unfold P1351.baseAt
    change _ < runs.length
    have := hF.1
    split_ifs <;> omega
  · rintro ⟨a, ha⟩; rw [a5] at ha; cases ne ha
  · rintro ⟨a, ha⟩; rw [a6] at ha; cases ne ha
  · rw [hb i _ (by rw [ring_base_true h1, ite_eq_left h2]), a7]
  · have h3 := ct_lt h1
    rw [run_true] at h3
    have h4 := P874.valid_pos H.ev.1
    have h5 := hF.2.2.1
    obtain ⟨a, ha⟩ := bd_exists e.after.disk.filling.2 (by omega) (ct (runWord s runs) true i.val - 1)
    rw [hb i _ (by rw [ring_base_true h1, ite_eq_right h2, ha]; rfl), boundary_get_eq _ (by omega) ha]
    exact congrArg (fun d => some (lb d)) (a6 a)
  · have h3 := ct_lt h1
    rw [run_false] at h3
    have h5 := hF.2.1
    obtain ⟨a, ha⟩ := bd_exists e.child.filling.2 (by omega) ((e.child.filling.1 - ct (runWord s runs) false i.val) % e.child.filling.1)
    exact ⟨a, ha, by rw [hb i _ (by rw [ring_base_false h1, ha]; rfl)]; exact (a5 a).symm⟩
end one

section two
variable {k k' : ℕ} {x : FiniteSample k} {x' : FiniteSample k'} {z : PeelState (ST1.representative x.1.1)} {e : PeelEvent (ST1.representative x.1.1)}
  {z' : PeelState (ST1.representative x'.1.1)} {e' : PeelEvent (ST1.representative x'.1.1)} {s : F14.Side} {runs : List ℕ}

/-- The flags of two rings at one place have their bases at one letter. -/
theorem ring_bs {δ δ' A A'} (G : Ringed x z e s runs δ A) (G' : Ringed x' z' e' s runs δ' A') {d d'} :
    Bs (ringOf x z e) (ringOf x' z' e') d d' ↔ ∃ i, d = tutteNext _ (δ i (!(runWord s runs)[i])) ∧ d' = tutteNext _ (δ' i (!(runWord s runs)[i])) := by
  have base {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)} {e : PeelEvent (ST1.representative x.1.1)} {δ A} (G : Ringed x z e s runs δ A) {i b t}
      (h : δ i (b != (runWord s runs)[i]) = .inl t) : bs _ t = tutteNext _ (δ i (!(runWord s runs)[i])) := by
    obtain ⟨t₀, h1, h2, h3, -⟩ := G.loop.tri i
    rw [h3]
    cases b
    · rw [Bool.false_bne] at h
      rw [Sum.inl_injective (h.symm.trans h1)]
    · rw [Bool.true_bne] at h
      rw [Sum.inl_injective (h.symm.trans h2), bs_seam]
  constructor
  · rintro ⟨t, t', ⟨j, b, h1, h2⟩, rfl, rfl⟩
    rw [G.list] at h1
    rw [G'.list] at h2
    obtain ⟨i, h3, h4⟩ := (fl_ring G.loop).1 h1
    obtain ⟨i', h3', h4'⟩ := (fl_ring G'.loop).1 h2
    obtain rfl := Option.some.inj (h3.symm.trans h3')
    exact ⟨i, base G h4, base G' h4'⟩
  · rintro ⟨i, rfl, rfl⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (List.mem_finRange i)
    obtain ⟨t, ht⟩ := G.loop.cross i (false != (runWord s runs)[i])
    obtain ⟨t', ht'⟩ := G'.loop.cross i (false != (runWord s runs)[i])
    exact ⟨t, t', ⟨j, false, by rw [G.list]; exact (fl_ring G.loop).2 ⟨i, hj, ht⟩, by rw [G'.list]; exact (fl_ring G'.loop).2 ⟨i, hj, ht'⟩⟩, (base G ht).symm, (base G' ht').symm⟩

theorem ring_mate {δ δ' A A'} (G : Ringed x z e s runs δ A) (G' : Ringed x' z' e' s runs δ' A') {t t'} (h : Tw (ringOf x z e) (ringOf x' z' e') t t') :
    Tw (ringOf x z e) (ringOf x' z' e') (nb (ST1.representative x.1.1) t) (nb (ST1.representative x'.1.1) t') := by
  have key : ∀ i b t t', δ i b = .inl t → δ' i b = .inl t' → Tw (ringOf x z e) (ringOf x' z' e') t t' := by
    intro i b t t' h1 h2
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (List.mem_finRange i)
    exact ⟨j, b != (runWord s runs)[i], by rw [G.list]; exact (fl_ring G.loop).2 ⟨i, hj, by simpa using h1⟩, by rw [G'.list]; exact (fl_ring G'.loop).2 ⟨i, hj, by simpa using h2⟩⟩
  obtain ⟨j, b, h1, h2⟩ := h
  rw [G.list] at h1
  rw [G'.list] at h2
  obtain ⟨i, h3, h4⟩ := (fl_ring G.loop).1 h1
  obtain ⟨i', h3', h4'⟩ := (fl_ring G'.loop).1 h2
  obtain rfl := Option.some.inj (h3.symm.trans h3')
  cases hb : (b != (runWord s runs)[i]) with
  | true =>
    rw [hb] at h4 h4'
    exact key (cyclicNext i) false _ _ (by rw [← G.loop.flip, h4]; rfl) (by rw [← G'.loop.flip, h4']; rfl)
  | false =>
    rw [hb] at h4 h4'
    exact key (cyclicPrev i) true _ _ (by rw [← G.loop.flip', h4]; rfl) (by rw [← G'.loop.flip', h4']; rfl)

theorem face_adv (H : Go x z e) (H' : Go x' z' e') {φ} (C : Child e.child e'.child φ) (hb : z.disk.blue = z'.disk.blue) (hs : e.step = .face s runs) (hs' : e'.step = .face s runs) :
    Adv z e.after z' e'.after (P2046.stepSides (some z) e (facePanel x)) (P2046.stepSides (some z') e' (facePanel x')) := by
  obtain ⟨δ, A, G⟩ := ringed_of H hs
  obtain ⟨δ', A', G'⟩ := ringed_of H' hs'
  have hF := P1172.event_face H.ev hs
  have hcf : e'.child.filling.1 = e.child.filling.1 := by rw [C.fill]
  obtain ⟨R, r1, r2, r3⟩ := face_stk H.ev hs
  obtain ⟨R', r1', r2', r3'⟩ := face_stk H'.ev hs'
  have a0 : (stk z.frame s)[0]? = some (lb A) := by rw [G.act]; rfl
  have a0' : (stk z'.frame s)[0]? = some (lb A') := by rw [G'.act]; rfl
  have fg {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)} {e : PeelEvent (ST1.representative x.1.1)} {δ A} (G : Ringed x z e s runs δ A) :
      ∀ t ∈ Fg (ringOf x z e), .inl t ∈ range z.disk.dart ∧ .inl t ∉ range e.child.dart ∧ .inl t ∉ range e.after.disk.dart := by
    intro t ht
    rw [G.list] at ht
    obtain ⟨i, -, b, h⟩ := (Fg_ring G.loop).1 ht
    rw [← h]; exact G.mine i b
  -- the letter over a given outer base
  have letter (c : ℕ) (hc : c < runs.length) : ∃ i : Fin (runWord s runs).length, (runWord s runs)[i] = true ∧ ct (runWord s runs) true i.val = c := ct_surj (by rwa [run_true])
  refine adv_of H H' C ?_ (fun _ _ => ring_mate G G') (fg G) (fg G') s 1 R R' (by omega) r2 r2' one_pos (by simp [stk]) (by simp [stk]) r3 r3' (fun i hi => ?_) (fun i hi d d' h1 h2 => ?_) (fun i hi d d' h1 h2 => ?_)
    (fun i hi a ha => ?_) fun d d' h => ?_
  · rw [G.list, G'.list]
    exact pair_ring G.loop (hb ▸ G'.loop) rfl (List.nodup_finRange _) (List.nodup_finRange _) fun i j j' h1 h2 => by rw [Option.some.inj (h1.symm.trans h2)]
  · obtain rfl : i = 0 := by omega
    refine ⟨fun d hd => ?_, fun d hd => ?_⟩
    · rw [lb_inj (Option.some.inj (hd.symm.trans a0))]; exact G.off.1
    · rw [lb_inj (Option.some.inj (hd.symm.trans a0'))]; exact G'.off.1
  · have hi' : i + 1 < runs.length := by omega
    rw [face_new (exact_of H.loc) H.ev hs hi'] at h1
    rw [face_new (exact_of H'.loc) H'.ev hs' hi'] at h2
    obtain ⟨p, h3, h4⟩ := letter ((if s = .left then i else runs.length - 2 - i) + 1) (by split_ifs <;> omega)
    have g1 := G.outer p h3 (by omega)
    have g2 := G'.outer p h3 (by omega)
    rw [h4, Nat.add_sub_cancel] at g1 g2
    exact (ring_bs G G').2 ⟨p, lb_inj (Option.some.inj (h1.symm.trans g1)), lb_inj (Option.some.inj (h2.symm.trans g2))⟩
  · obtain rfl : i = 0 := by omega
    obtain rfl := lb_inj (Option.some.inj (h1.symm.trans a0))
    obtain rfl := lb_inj (Option.some.inj (h2.symm.trans a0'))
    obtain ⟨p, h3, h4⟩ := letter 0 hF.1
    exact .inr (.inl ((ring_bs G G').2 ⟨p, (G.root p h3 h4).symm, (G'.root p h3 h4).symm⟩))
  · have h5 := hF.2.1
    obtain ⟨p, h3, h4⟩ : ∃ p : Fin (runWord s runs).length, (runWord s runs)[p] = false ∧ ct (runWord s runs) false p.val = (e.child.filling.1 - i) % e.child.filling.1 :=
      ct_surj (by rw [run_false, h5]; exact Nat.mod_lt _ (by omega))
    obtain ⟨b, h6, h7⟩ := G.inner p h3
    obtain ⟨b', h6', h7'⟩ := G'.inner p h3
    have e1 : (e.child.filling.1 - ct (runWord s runs) false p.val) % e.child.filling.1 = i := by
      rw [h4]
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · simp
      · rw [Nat.mod_eq_of_lt (by omega : e.child.filling.1 - i < _), show e.child.filling.1 - (e.child.filling.1 - i) = i by omega, Nat.mod_eq_of_lt hi]
    rw [e1, ha] at h6
    have e2 : (e'.child.filling.1 - ct (runWord s runs) false p.val) % e'.child.filling.1 = i := by rw [hcf]; exact e1
    rw [e2, C.rim i a ha] at h6'
    obtain rfl := Option.some.inj h6
    obtain rfl := Option.some.inj h6'
    exact .inr ((ring_bs G G').2 ⟨p, h7.symm, h7'.symm⟩)
  · obtain ⟨p, rfl, rfl⟩ := (ring_bs G G').1 h
    cases hp : (runWord s runs)[p] with
    | false =>
      obtain ⟨b, h6, h7⟩ := G.inner p hp
      obtain ⟨b', h6', h7'⟩ := G'.inner p hp
      have e2 : (e'.child.filling.1 - ct (runWord s runs) false p.val) % e'.child.filling.1 = (e.child.filling.1 - ct (runWord s runs) false p.val) % e.child.filling.1 := by rw [hcf]
      rw [e2, C.rim _ b h6] at h6'
      obtain rfl := Option.some.inj h6'
      rw [hp] at h7 h7'
      exact .inr (.inr ⟨b, Slot.uncrossed ⟨_, h6⟩, h7, h7'⟩)
    | true =>
      by_cases h0 : ct (runWord s runs) true p.val = 0
      · have g1 := G.root p hp h0
        have g2 := G'.root p hp h0
        rw [hp] at g1 g2
        rw [g1, g2, P70.tutteFlip_involutive, P70.tutteFlip_involutive]
        exact .inr (.inl ⟨G.off.2, G'.off.2, s, 0, a0, a0'⟩)
      · have g1 := G.outer p hp h0
        have g2 := G'.outer p hp h0
        rw [hp] at g1 g2
        have hc := ct_lt hp
        rw [run_true] at hc
        set c := ct (runWord s runs) true p.val
        refine .inl ⟨s, if s = .left then c - 1 else runs.length - 2 - (c - 1), ?_, ?_⟩
        · rw [face_new (exact_of H.loc) H.ev hs (by split_ifs <;> omega), ← g1]
          congr 1; split_ifs <;> omega
        · rw [face_new (exact_of H'.loc) H'.ev hs' (by split_ifs <;> omega), ← g2]
          congr 1; split_ifs <;> omega
end two
end CriticalFK.P2128
#print axioms CriticalFK.P2128.face_adv
