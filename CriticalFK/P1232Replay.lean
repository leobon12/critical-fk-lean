import CriticalFK.P957
import CriticalFK.P843
import CriticalFK.P804
import CriticalFK.P799Assemble
import CriticalFK.P950
import CriticalFK.P951

/-! P1232: finite side. The callers below a detached disk and the callers of the explicit child of `P842`, with source numbers and lists. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1232
open I01 S03 S48 P656 P657 P659 P842 P843

variable {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l}

/-- A child is a birth, or it keeps the list of its parent. -/
theorem child_shape {c d : FanCaller (ST1.representative x.1.1)} (hd : d ∈ callerChildren x c) :
    (d.fresh = true ∧ (∃ ev ∈ callerTrace x c, d.disk = ev.child) ∧ d.poolKey = d.disk.key ∧
      d.originalRim = d.disk.boundary.rotate d.sourceIndex) ∨
    (d.fresh = false ∧ d.poolKey = c.poolKey ∧ d.originalRim = c.originalRim) := by
  simp only [callerChildren, List.mem_mergeSort, List.mem_append, List.mem_map, Option.mem_toList] at hd
  rcases hd with ⟨a, ha, rfl⟩ | hd
  · rcases P957.detached_shape x c a with ⟨pos, h⟩ | ⟨-, h⟩ <;> rw [h]
    · exact .inl ⟨rfl, ⟨a, ha, rfl⟩, rfl, rfl⟩
    · exact .inr ⟨rfl, rfl, rfl⟩
  · unfold terminalCaller at hd
    cases ht : c.target x with
    | none => simp [ht] at hd
    | some t =>
      simp only [ht, bind, Option.bind] at hd
      split_ifs at hd
      cases hd
      exact .inr ⟨rfl, rfl, rfl⟩

theorem descend_last {c e : FanCaller (ST1.representative x.1.1)} {b : List ℕ} {j : ℕ} (h : descendCaller x c (b ++ [j]) = some e) :
    ∃ e0, descendCaller x c b = some e0 ∧ e ∈ callerChildren x e0 := by
  rw [P843.descend_append, Option.bind_eq_some_iff] at h
  obtain ⟨e0, h0, h⟩ := h
  simp only [descendCaller, Option.bind_eq_some_iff] at h
  obtain ⟨d, hd, h⟩ := h
  cases h
  exact ⟨e0, h0, List.mem_of_getElem? hd⟩

/-- `e` below a detached disk and `f` in the child map are the same caller. -/
structure Mirror (x : FiniteSample k) (y : FiniteSample l) (φ : ℕ → ℕ) (b : List ℕ) (e : FanCaller (ST1.representative x.1.1))
    (f : FanCaller (ST1.representative y.1.1)) : Prop where
  run : SameRun x y e f φ
  rim : e.disk.boundary = f.disk.boundary.map φ
  sign : b ≠ [] → e.positive = f.positive ∧ callerDirection x e = callerDirection y f
  source : sourceSeed x.2 e.disk.key = sourceSeed y.2 f.disk.key
  birth : b ≠ [] → e.fresh = true → ∀ j, targetSeed x.2 e.disk.key j = targetSeed y.2 f.disk.key j

theorem mirror_of {c : FanCaller (ST1.representative x.1.1)} {d : FanCaller (ST1.representative y.1.1)} {φ : ℕ → ℕ}
    (hm : SeedMatch x y c d φ) (hs0 : sourceSeed x.2 c.disk.key = sourceSeed y.2 d.disk.key) :
    Function.Injective φ ∧ ∀ b f, descendCaller y d b = some f → 0 < f.disk.filling.1 →
      ∃ e, descendCaller x c b = some e ∧ Mirror x y φ b e f := by
  obtain ⟨hx, hy, hc, hd, hcl, hdl, hcn, hdn, hcs, hds, S, twist, hφ, hdis, hblue, hsource, hfresh, hel, hentry, hseed, hbirth⟩ := hm
  have hφ' : (S.names.symm : ℕ → ℕ) = φ := funext hφ
  refine ⟨hφ' ▸ S.names.symm.injective, ?_⟩
  have hr : Replay S twist c d :=
    ⟨hc, hd, hcl, hdl, hcs, hds, fun _ => hcn, fun _ => hdn, hdis, hblue, hsource, hfresh, by simpa only [hφ'] using hel,
      fun _ => by simpa only [hφ'] using hentry, fun _ => hseed⟩
  have run : ∀ a e f b, descendCaller x c b = some e → Replay S twist e f →
      ∀ f', descendCaller y f a = some f' → 0 < f'.disk.filling.1 →
      ∃ e', descendCaller x e a = some e' ∧ Replay S twist e' f' ∧ SameRun x y e' f' S.names.symm ∧
        (a ≠ [] → e'.positive = f'.positive ∧ callerDirection x e' = callerDirection y f') := by
    intro a
    induction a with
    | nil =>
      intro e f b hb hef f' hf' hp
      cases hf'
      have hs := (P843.Gap2_of P843.Gap1_of k l x y S twist e f hx hy hef (fun ev hev F hF hB hP =>
        hbirth ev.child F hF hB hP (P843.Gap3_of k x c hc hcl b e hb ev hev hP))).1
      exact ⟨e, rfl, hef, hs (by rwa [hef.per]), fun hn => (hn rfl).elim⟩
    | cons i a ih =>
      intro e f b hb hef f' hf' hp
      obtain ⟨_, hchildren⟩ := P843.Gap2_of P843.Gap1_of k l x y S twist e f hx hy hef
        (fun ev hev F hF hB hP => hbirth ev.child F hF hB hP (P843.Gap3_of k x c hc hcl b e hb ev hev hP))
      simp only [descendCaller, Option.bind_eq_some_iff] at hf'
      obtain ⟨g', hg', hf'⟩ := hf'
      obtain ⟨g, hg, hgg⟩ := option_rel_right (forall₂_get hchildren i) hg'
      have hbg : descendCaller x c (b ++ [i]) = some g := by
        rw [P843.descend_append, hb]
        simp [descendCaller, hg]
      obtain ⟨e', he', hrep, hs, hsign⟩ := ih g g' (b ++ [i]) hbg hgg.1 f' hf' hp
      refine ⟨e', ?_, hrep, hs, ?_⟩
      · simp only [descendCaller, hg, Option.bind]; exact he'
      · intro _
        cases a with
        | nil =>
          cases he'; cases hf'
          exact ⟨hgg.2.1, hgg.2.2 (by rwa [hgg.1.per])⟩
        | cons j a => exact hsign (by simp)
  intro b f hf hp
  obtain ⟨e, he, hrep, hs, hsign⟩ := run b c d [] rfl hr f hf hp
  have hpe : 0 < e.disk.filling.1 := by rwa [hrep.per]
  have hrim : e.disk.boundary = f.disk.boundary.map φ := by
    rw [hrep.disks.boundary S.number, List.map_map, ← hφ']; simp
  have hdrim : c.disk.boundary = d.disk.boundary.map φ := by
    rw [hdis.boundary S.number, List.map_map, ← hφ']; simp
  refine ⟨e, he, hφ' ▸ hs, hrim, hsign, ?_, fun hb hfr => ?_⟩
  · rcases P843.descend_lost c b he with h | h
    · have hinj : Function.Injective φ := hφ' ▸ S.names.symm.injective
      have h1 : f.disk.boundary = d.disk.boundary := List.map_injective_iff.2 hinj (by rw [← hrim, ← hdrim, h])
      have h2 : f.disk.blue = d.disk.blue := by rw [hrep.blue, hblue, h]
      have h3 : f.disk.key = d.disk.key := by
        have h4 : d.disk.filling.1 ≠ 0 := by rw [← hr.per, ← h]; omega
        unfold EmbeddedDisk.key
        rw [h1, h2, ite_eq_right (show f.disk.filling.1 ≠ 0 by omega), ite_eq_right h4]
      rw [h, h3]; exact hs0
    · exact (hbirth _ _ hrep.disks hrep.blue hpe h.key_ne).1
  · obtain ⟨b, j, rfl⟩ := (List.eq_nil_or_concat b).resolve_left hb
    rw [List.concat_eq_append] at he
    obtain ⟨e0, h0, h1⟩ := descend_last he
    rcases child_shape h1 with ⟨-, ⟨ev, hev, h2⟩, -⟩ | ⟨h2, -⟩
    · refine (hbirth _ _ hrep.disks hrep.blue hpe ?_).2
      rw [h2]
      exact P843.Gap3_of k x c hc hcl b e0 h0 ev hev (h2 ▸ hpe)
    · rw [h2] at hfr; exact absurd hfr (by simp)

/-- Which list is read at an address below the child, by the births of the limit rims. -/
theorem pools {c : FanCaller (ST1.representative x.1.1)} {d : FanCaller (ST1.representative y.1.1)} {φ : ℕ → ℕ}
    (hm : ∀ b f, descendCaller y d b = some f → 0 < f.disk.filling.1 → ∃ e, descendCaller x c b = some e ∧ Mirror x y φ b e f)
    {B : List ℕ → List ℕ} (hB : ∀ a j, B (a ++ [j]) = a ++ [j] ∨ B (a ++ [j]) = B a) (hB0 : B [] = []) {b : List ℕ}
    (hF : ∀ g, g <+: b → ∃ f, descendCaller y d g = some f ∧ 0 < f.disk.filling.1 ∧ (g ≠ [] → (f.fresh = true ↔ B g = g))) :
    ∀ g, g <+: b → ∀ e f, descendCaller x c g = some e → descendCaller y d g = some f →
      (B g = [] ∧ e.poolKey = c.poolKey ∧ e.originalRim = c.originalRim ∧ f.poolKey = d.poolKey ∧ f.originalRim = d.originalRim) ∨
      (B g ≠ [] ∧ (∀ j, targetSeed x.2 e.poolKey j = targetSeed y.2 f.poolKey j) ∧ e.originalRim = f.originalRim.map φ) := by
  intro g
  induction g using List.reverseRecOn with
  | nil =>
    intro _ e f he hf
    cases he; cases hf
    exact .inl ⟨hB0, rfl, rfl, rfl, rfl⟩
  | append_singleton g j ih =>
    intro hg e f he hf
    obtain ⟨f', hf', hp, hfr⟩ := hF _ hg
    obtain rfl := Option.some.inj (hf.symm.trans hf')
    obtain ⟨e', he', hM⟩ := hm _ f hf hp
    obtain rfl := Option.some.inj (he.symm.trans he')
    obtain ⟨e0, he0, h1⟩ := descend_last he
    obtain ⟨f0, hf0, h2⟩ := descend_last hf
    have hfe : e.fresh = f.fresh := hM.run.2.2.1
    have hfr' := hfr (by simp)
    rcases child_shape h1 with ⟨a1, -, a2, a3⟩ | ⟨a1, a2, a3⟩ <;> rcases child_shape h2 with ⟨b1, -, b2, b3⟩ | ⟨b1, b2, b3⟩
    · refine .inr ⟨by rw [hfr'.1 b1]; simp, ?_, ?_⟩
      · rw [a2, b2]; exact hM.birth (by simp) a1
      · rw [a3, b3, hM.rim, hM.run.2.1, List.map_rotate]
    · rw [a1, b1] at hfe; exact absurd hfe (by simp)
    · rw [a1, b1] at hfe; exact absurd hfe (by simp)
    · have h3 : B (g ++ [j]) = B g := (hB g j).resolve_left fun h => by
        rw [hfr'.2 h] at b1; exact absurd b1 (by simp)
      rw [h3, a2, a3, b2, b3]
      exact ih ((List.prefix_append g [j]).trans hg) e0 f0 he0 hf0

theorem geometry : WindowGeometry P799.windows :=
  P799.windowGeometry_of P950.Gap1_of P799.bridgeBoundaries_of P951.Gap2_of

/-- **The explicit child.** -/
theorem root_pair {w : P657.Window} {x : FanInput} {a : Tapes} (hk : 2 ≤ x.1.1) (hv : ValidWindow x.1.1 w)
    (hg : GoodSeeds x.2) (hraw : ∀ i, GoodSeeds (rawTapes w (x, a) i))
    (hdense : ∀ i, DenseSeeds (childTapes w x (rawTapes w (x, a)) i))
    {J : JoinedDisk x.1.1 x.1.2} (hJ : joinedDisk x.1.2 = some J) {i : ℕ} {ev}
    (hev : (callerTrace (seeded J x.2) (startCaller J x.2 w))[i]? = some ev) (hp : 0 < ev.child.filling.1) :
    ((output w (x, a)).2 i).1 = ev.child.filling ∧ ∃ J', joinedDisk ((output w (x, a)).2 i).1.2 = some J' ∧ ∃ φ : ℕ → ℕ,
      SeedMatch (seeded J x.2) (seeded J' ((output w (x, a)).2 i).2) (detachedCaller (seeded J x.2) (startCaller J x.2 w) ev)
        (startCaller J' ((output w (x, a)).2 i).2 (P799.windows w ((rootRecord w x).1, (rootRecord w x).2.1) i)) φ ∧
      sourceSeed x.2 ev.child.key = sourceSeed ((output w (x, a)).2 i).2 J'.interior.key ∧
      ((detachedCaller (seeded J x.2) (startCaller J x.2 w) ev).fresh = true →
        ∀ j, targetSeed x.2 ev.child.key j = targetSeed ((output w (x, a)).2 i).2 J'.interior.key j) ∧
      ∀ j, targetSeed ((output w (x, a)).2 i).2 J'.interior.key j ∈ Ico (0 : ℝ) 1 := by
  obtain ⟨J₁, hJ₁, hb⟩ := P957.Gap3_of P804.Gap7_of P799.windows geometry x w a hk hv hg hraw hdense
  obtain rfl := Option.some.inj (hJ.symm.trans hJ₁)
  have hb := hb i ev hev hp
  obtain ⟨A₀, hA₀, -, -⟩ := P804.Gap7_of x.1 hk x.2 w hv J hJ
  obtain ⟨A, hA⟩ := sideOption_exists (A₀ ⟨(i, ev), hev, hp⟩) (hA₀ ⟨(i, ev), hev, hp⟩)
  have hout : (output w (x, a)).2 i = (ev.child.filling, childTapes w x (rawTapes w (x, a)) i) :=
    Prod.ext (P957.fillings_eq hJ hev) rfl
  rw [hout] at hb ⊢
  refine ⟨rfl, ?_⟩
  obtain ⟨J', hJ', φ, hsm⟩ := hb
  refine ⟨J', hJ', φ, hsm, ?_⟩
  obtain rfl := Option.some.inj (hJ'.symm.trans (sideOption_spec hA))
  have hcop := P957.copies hJ hev hp hA a
  have hchild := P957.child_eq hJ hev hA (rawTapes w (x, a))
  have hroot := P957.root_key A hp
  refine ⟨(hcop.source _ _ hroot).symm, fun hf j => ?_, fun j => ?_⟩
  · unfold targetSeed
    dsimp only
    rw [hchild, ite_eq_right (by rw [hf]; simp)]
    exact (P957.raw_eq hJ hev hp hA a (by simp [localKeys, hroot])).symm
  · unfold targetSeed
    dsimp only
    rw [hchild]
    split_ifs with h
    · dsimp only
      unfold splice
      split_ifs with h1
      · have key : ∀ m, A.cap.interior.boundary.idxOf (A.names.symm ((entry (seeded J x.2)
            (detachedCaller (seeded J x.2) (startCaller J x.2 w) ev) m).getD 0)) < ev.child.filling.1 := by
          intro m
          have hval : CallerValid (detachedCaller (seeded J x.2) (startCaller J x.2 w) ev) := detached_valid (List.mem_of_getElem? hev)
          obtain ⟨t, h2, h3⟩ := P957.entry_some (x := seeded J x.2) hg.1 _ hsm.2.2.2.2.2.2.1 hsm.2.2.2.2.2.2.2.2.1 m
          have h4 : t ∈ ev.child.boundary := by
            have := hval.2.1 t h3
            rwa [P843.detached_disk] at this
          rw [P957.root_boundary A, List.mem_map] at h4
          obtain ⟨u, hu, rfl⟩ := h4
          have h6 := List.idxOf_lt_length_iff.2 hu
          rw [boundary_length] at h6
          have h7 : A.names.symm ((entry (seeded J x.2)
              (detachedCaller (seeded J x.2) (startCaller J x.2 w) ev) m).getD 0) = u := by
            rw [show entry (seeded J x.2) (detachedCaller (seeded J x.2) (startCaller J x.2 w) ev) m = _ from h2]
            simp
          rw [h7]; exact h6
        have hlt := key (visits ev.child.filling.1 (((detachedCaller (seeded J x.2) (startCaller J x.2 w) ev).eligible.map fun t =>
              A.cap.interior.boundary.idxOf (A.names.symm t)).toFinset) (targetSeed (rawTapes w (x, a) i) A.cap.interior.key) j)
        have hp' : (0 : ℝ) < ev.child.filling.1 := by exact_mod_cast hp
        constructor
        · exact div_nonneg (add_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _)) hp'.le
        · rw [div_lt_one hp']
          have h5 := Nat.cast_le (α := ℝ).2 (Nat.succ_le_of_lt hlt)
          push_cast at h5
          linarith [Int.fract_lt_one (targetSeed (rawTapes w (x, a) i) A.cap.interior.key j * ev.child.filling.1)]
      · exact (hraw i).2 _
    · exact (hraw i).2 _

end CriticalFK.P1232
#print axioms CriticalFK.P1232.root_pair
#print axioms CriticalFK.P1232.pools
