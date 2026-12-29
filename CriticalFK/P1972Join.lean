import CriticalFK.P1972Cut
import CriticalFK.P1972Names

/-! P1972: the correspondence exists. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1972
open I01 S03 S08 S48 P656 P659
open P1596 (wordRuns blues)

/-- Seeds agree through a third map. -/
theorem seeds_via {k l n : ℕ} {x : FiniteSample k} {y : FiniteSample l} {z : FiniteSample n} {F : Filling}
    {f : DiskDart F.2 → TutteSide (ST1.representative x.1.1)} {g : DiskDart F.2 → TutteSide (ST1.representative y.1.1)}
    {h : DiskDart F.2 → TutteSide (ST1.representative z.1.1)} {S : Across x z} {T : Across y z} {tw : Bool}
    (hS : Marked S tw) (hT : Marked T tw) (hf : ∀ i, S.rel (f i) (h i)) (hg : ∀ i, T.rel (g i) (h i)) (v : ST1.Flag (ST4.size n))
    (D : EmbeddedDisk (ST1.representative x.1.1)) (E : EmbeddedDisk (ST1.representative y.1.1))
    (hr : DiskRel (fun a b => ∃ i, f i = a ∧ g i = b) D E) (hb : E.blue = D.blue) (hp : 0 < D.filling.1) :
    sourceSeed x.2 D.key = sourceSeed y.2 E.key ∧ ∀ j, targetSeed x.2 D.key j = targetSeed y.2 E.key j := by
  obtain ⟨G, d, t, b⟩ := D
  obtain ⟨G', e, u, b'⟩ := E
  obtain ⟨hG, hr⟩ := hr
  dsimp only at hG hb hp
  subst hG hb
  choose c hc hc' using hr
  let K : EmbeddedDisk (ST1.representative z.1.1) := ⟨G, fun a => h (c a), v, tw ^^ b'⟩
  obtain ⟨h1, h2⟩ := hS.seeds ⟨G, d, t, b'⟩ K ⟨rfl, fun a => by rw [← hc a]; exact hf _⟩ rfl hp
  obtain ⟨h3, h4⟩ := hT.seeds ⟨G, e, u, b'⟩ K ⟨rfl, fun a => by
    have : e a = g (c a) := (hc' a).symm
    change T.rel (e a) _; rw [this]; exact hg _⟩ rfl hp
  exact ⟨h1.trans h3.symm, fun j => (h2 j).trans (h4 j).symm⟩

theorem sig_val {p q : Σ n, Fin n → ℕ} (h : p = q) : ∀ i i', i.val = i'.val → p.2 i = q.2 i' := by
  subst h
  exact fun i i' h => by rw [Fin.ext h]

theorem sig_count {p q : Σ n, Fin n → ℕ} (h : p = q) (o : ℕ) :
    ((List.finRange p.1).filter fun i => p.2 i < o).length = ((List.finRange q.1).filter fun i => q.2 i < o).length := by
  subst h; rfl

theorem interface_eq {n n' : ℕ+} {M : ST1.Decorated n} {N : ST1.Decorated n'} {r : RingPanel M} {r' : RingPanel N} {φ : ℕ → ℕ}
    {lo hi : ℕ} {b : Bool} (h : (r'.interface lo hi b).map Prod.fst = ((r.interface lo hi b).map Prod.fst).map φ) :
    r'.interface lo hi b = rename φ (r.interface lo hi b) := by
  have key : ∀ {n : ℕ+} {M : ST1.Decorated n} (r : RingPanel M), r.interface lo hi b = ((r.interface lo hi b).map Prod.fst).zipIdx := by
    intro n M r; unfold RingPanel.interface; rw [List.zipIdx_map_fst]
  rw [key r', h]
  conv_rhs => rw [key r]
  rw [List.zipIdx_map]; rfl

theorem get_map {l : List ℕ} {i : ℕ} (hi : i < l.length) (φ : ℕ → ℕ) : (l.map φ)[i]?.getD 0 = φ (l[i]?.getD 0) := by
  simp [List.getElem?_eq_getElem hi]

/-- **The correspondence of two maps with the same disks, tapes and runs.** -/
theorem twin_exists {x y : PalmSample} {U : Bool → Seeds} (hbx : x.2.2.2 = false) (hby : y.2.2.2 = false)
    (hd : ∀ s, codeDisk (readCode y) s = codeDisk (readCode x) s)
    (hr : wordRuns (readCode y).2.1 = wordRuns (readCode x).2.1) (hp : ∀ s, 0 < (codeDisk (readCode x) s).1)
    (mx : P1920.SideMatch x (readCode x) U) (my : P1920.SideMatch y (readCode y) U) : Nonempty (Twin x y) := by
  obtain ⟨Dx, hDx, gx, cx⟩ := mx
  obtain ⟨Dy, hDy, gy, cy⟩ := my
  obtain ⟨a1, a2, a3, a4⟩ := cut_all hDx
  obtain ⟨b1, b2, b3, b4⟩ := cut_all hDy
  have sx : ∀ s, ∃ f t, Dx s = ⟨codeDisk (readCode x) s, f, t, !s⟩ := by
    intro s
    have h1 : (Dx s).blue = !s := by cases s; exacts [a2, a3]
    have h2 := (gx s).1
    generalize Dx s = D at h1 h2
    obtain ⟨F, f, t, b⟩ := D
    dsimp only at h1 h2
    subst h1 h2
    exact ⟨_, _, rfl⟩
  have sy : ∀ s, ∃ f t, Dy s = ⟨codeDisk (readCode x) s, f, t, !s⟩ := by
    intro s
    have h1 : (Dy s).blue = !s := by cases s; exacts [b2, b3]
    have h2 := (gy s).1.trans (hd s)
    generalize Dy s = D at h1 h2
    obtain ⟨F, f, t, b⟩ := D
    dsimp only at h1 h2
    subst h1 h2
    exact ⟨_, _, rfl⟩
  choose f t hf using sx
  choose g u hg using sy
  obtain rfl : Dx = fun s => ⟨codeDisk (readCode x) s, f s, t s, !s⟩ := funext hf
  obtain rfl : Dy = fun s => ⟨codeDisk (readCode x) s, g s, u s, !s⟩ := funext hg
  have third : ∀ s, (∀ a, sideCoin x.2.1 (f s a) = sideCoin y.2.1 (g s a)) ∧
      ∀ (D : Dk x) (E : Dk y), DiskRel (fun a b => ∃ i, f s i = a ∧ g s i = b) D E → E.blue = D.blue →
        0 < D.filling.1 → sourceSeed x.2.1.2 D.key = sourceSeed y.2.1.2 E.key ∧
          ∀ j, targetSeed x.2.1.2 D.key j = targetSeed y.2.1.2 E.key j := by
    intro s
    obtain ⟨J, hJ, S, tw, hM, ⟨h1, h2⟩, h3⟩ := cx s (hp s)
    have hy := cy s
    rw [hd s] at hy
    obtain ⟨J', hJ', S', tw', hM', ⟨h1', h2'⟩, h3'⟩ := hy (hp s)
    obtain rfl := Option.some.inj (hJ.symm.trans hJ')
    obtain rfl : tw = tw' := by
      have := h3.symm.trans h3'
      simpa using this
    refine ⟨fun a => (S.coin _ _ (h2 a)).trans (S'.coin _ _ (h2' a)).symm, fun D E hr hb hp => ?_⟩
    exact seeds_via (F := codeDisk (readCode x) s) (f := f s) (g := g s) (h := fun a => J.interior.dart (castDart h1 a))
      hM hM' h2 h2' J.interior.anchor D E hr hb hp
  let K : Pairs x y (codeDisk (readCode x)) :=
    { f := f, g := g, t := t, u := u, inj := fun s => (gx s).2.1, inj' := fun s => (gy s).2.1
      apart := fun a b h => Set.disjoint_left.1 a1 ⟨a, rfl⟩ ⟨b, h.symm⟩
      apart' := fun a b h => Set.disjoint_left.1 b1 ⟨a, rfl⟩ ⟨b, h.symm⟩
      loc := fun s => (gx s).2.2, loc' := fun s => (gy s).2.2
      coin := fun s => (third s).1, seeds := fun s => (third s).2 }
  have ex := (P1596.central_runs P505.ring_law x hbx).2
  have ey := (P1596.central_runs P505.ring_law y hby).2
  have e1 : (readCode y).1.1 = (readCode x).1.1 := congrArg Sigma.fst (hd false)
  have e2 : (readCode y).1.2 = (readCode x).1.2 := congrArg Sigma.fst (hd true)
  have eb : palmBlue y = palmBlue x := by rw [ex, ey] at e1; exact e1
  have er : palmRed y = palmRed x := by rw [ex, ey] at e2; exact e2
  have hbl : 0 < palmBlue x := by have := hp false; change 0 < (readCode x).1.1 at this; rwa [ex] at this
  have hrd : 0 < palmRed x := by have := hp true; change 0 < (readCode x).1.2 at this; rwa [ex] at this
  have hpan : (⟨(centralPanel y).length, (centralPanel y).baseIndex⟩ : Σ n, Fin n → ℕ) =
      ⟨(centralPanel x).length, (centralPanel x).baseIndex⟩ :=
    (panel_read hby).trans ((numbers_code (Prod.ext e1 e2) (by rw [e1]; exact hp false) hr).trans (panel_read hbx).symm)
  have Rx := P1646.central_ring hDx
  have Ry := P1646.central_ring hDy
  rw [eb, er] at Ry
  have hin : ∀ o ≤ palmBlue x, P965.innerBefore (centralPanel y) o = P965.innerBefore (centralPanel x) o := by
    intro o ho
    rw [before_count Rx ho, before_count Ry ho]
    exact congrArg (· - o) (sig_count hpan o)
  have hbd : ∀ s, (⟨codeDisk (readCode x) s, g s, u s, !s⟩ : Dk y).boundary =
      (⟨codeDisk (readCode x) s, f s, t s, !s⟩ : Dk x).boundary.map K.both.names := fun s =>
    DiskRel.boundary K.both.number (R := K.both.rel) ⟨rfl, fun a => ⟨s, a, rfl, rfl⟩⟩
  refine ⟨{ W := K.both, right := K.right, left := K.left, cross := K.cross, seam := K.seam, blue := eb
            code := K.callers eb hp hDx hDy, len := congrArg Sigma.fst hpan, base := fun i i' h => sig_val hpan i' i h
            inter := ?_, flag := ?_, flag' := ?_, all := ?_ }⟩
  · intro lo hi b h1 h2
    refine interface_eq ?_
    cases b with
    | true =>
      rw [Rx.outer h1 h2, Ry.outer h1 h2, List.map_map]
      refine List.map_congr_left fun r hr => ?_
      have hr : r < palmBlue x := by
        have := (List.mem_range'_1.1 hr).2; omega
      dsimp only [Function.comp]
      refine (congrArg (fun l : List ℕ => l[r]?.getD 0) (hbd false)).trans (get_map ?_ _)
      rw [boundary_length]
      change r < (readCode x).1.1
      rw [ex]; exact hr
    | false =>
      rw [Rx.inner lo hi, Ry.inner lo hi, hin lo (h1.trans h2), hin hi h2]
      simp only [Bool.false_eq_true, ite_false, List.map_map]
      refine List.map_congr_left fun r _ => ?_
      dsimp only [Function.comp]
      refine (congrArg (fun l : List ℕ => l[(palmRed x - r) % palmRed x]?.getD 0) (hbd true)).trans (get_map ?_ _)
      rw [boundary_length]
      change _ < (readCode x).1.2
      rw [ex]; exact Nat.mod_lt _ hrd
  · intro i
    obtain ⟨v, h1, h2⟩ := (P865.central_panel hDx).2.2.2 i
    refine ⟨v, h1, ?_⟩
    rintro b ⟨s, a, h3, -⟩
    exact h2 (by cases s; exacts [.inl ⟨a, h3⟩, .inr ⟨a, h3⟩])
  · intro i
    obtain ⟨v, h1, h2⟩ := (P865.central_panel hDy).2.2.2 i
    refine ⟨v, h1, ?_⟩
    rintro b ⟨s, a, -, h3⟩
    exact h2 (by cases s; exacts [.inl ⟨a, h3⟩, .inr ⟨a, h3⟩])
  · intro v
    rcases b4 v with (⟨a, ha⟩ | ⟨a, ha⟩) | h
    · exact .inl ⟨f false a, false, a, rfl, ha⟩
    · exact .inl ⟨f true a, true, a, rfl, ha⟩
    · exact .inr h

end CriticalFK.P1972
