import CriticalFK.P1172Turn
import CriticalFK.P911

/-! P1172, gluing 2: the induction of `P911` with the estimates for the darts carried along. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical
namespace CriticalFK.P1172
open S48 I01 S03 P658 P911 P660

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {z : Z}

theorem glue_level' (hcap : S48.CapSphere) (hmap : S48.LevelMap) (hlifts : S48.LevelLifts) (hhome : S48.NearHomeomorphism)
    (hnear : S48.LevelNear) (hS : LevelSweeps) (hRi : LevelRings) (hD : CallerDarts) (hR : P658.Regular Φ z) (hM : ModGood Φ z)
    {a : List ℕ} {L : LevelData} {k : ℕ → ℕ} {x : ∀ n, FiniteSample (k n)} {c : ∀ n, FanCaller (ST1.representative (x n).1.1)}
    {r : ∀ n, DiskDart (L.x n).1.2 ≃ DiskDart (c n).disk.filling.2} (hv : ∀ n, P656.CallerValid (c n))
    (hr : ∀ n, IsReroot (L.x n).1 (c n).disk.filling (c n).sourceIndex (r n))
    (hsp : ∀ n, L.split n = callerSplit (x n) (c n)) (hw : ∀ n, L.word n = callerSteps (x n) (c n))
    (hL : Level T (Φ.node z a) L) (hcons : Consistent T (Φ.node z a) L) (e : ℕ)
    (hkid : ∀ i, ∀ ε > 0, ∀ᶠ n in atTop, ∃ c', descendCaller (x n) (c n) [i] = some c' ∧
      ∃ g, (L.pieces n)[L.step (bySize (Φ.path z a) i) n]? = some ⟨c'.disk.filling, g⟩ ∧ (∀ b, (c n).disk.dart (r n (g b)) = c'.disk.dart b) ∧
        ∃ F : Frame c'.disk.filling, FineH Φ z (a ++ [i]) e ε (x n) c' c'.disk.dart F
          (T.disk (T.shift (bySize (Φ.path z a) i) (Φ.node z a))))
    (J : ∀ n, JoinedDisk (L.x n).1.1 (L.x n).1.2) (hJ : ∀ n, (J n).Exact) :
    ∃ H : ∀ n, Frame (L.x n).1, (∀ n, (H n).cap = J n) ∧ ∀ ε > 0, ∀ᶠ n in atTop,
      SpatialNear ε (below Φ z a (e + 1)) (H n) (T.disk (Φ.node z a)) ∧
      (∀ (i : ℕ) (b : List ℕ), b.length ≤ e → (∀ j ∈ i :: b, (j:ℝ) < 1 / ε) →
        Under Φ z a ε (x n) (c n) (fun β => (c n).disk.dart (r n β)) (H n) (i :: b)) ∧
      ∀ b : List ℕ, b.length < e + 1 → (∀ j ∈ b, (j:ℝ) < 1 / ε) → ∀ m : ℕ, (m : ℝ) < 1 / ε →
        HeldAt Φ z a (x n) (c n) (fun β => (c n).disk.dart (r n β)) (H n) b m := by
  let f : ∀ n, DiskDart (L.x n).1.2 → TutteSide (ST1.representative (x n).1.1) := fun n β => (c n).disk.dart (r n β)
  have hf (n : ℕ) : Function.Injective (f n) := (hv n).1.comp (r n).injective
  obtain ⟨F, hF⟩ := choose_kids (s := bySize (Φ.path z a)) hcap hL (hR.2.2.2.2.2 a).1 (rank_piece hR a)
    (Q := fun ε i n P F => ∃ c', descendCaller (x n) (c n) [i] = some c' ∧
        FineH Φ z (a ++ [i]) e ε (x n) c' (f n ∘ P.dart) F (T.disk (T.shift (bySize (Φ.path z a) i) (Φ.node z a))))
    (fun h0 h ⟨c', h1, h2⟩ => ⟨c', h1, h2.mono h0 h⟩)
    (fun i ε hε => (hkid i ε hε).mono fun n ⟨c', h1, g, h2, h3, F, h4⟩ P hP _ => by
      obtain rfl := Option.some.inj (h2.symm.trans hP)
      refine ⟨F, c', h1, ?_⟩
      rw [show f n ∘ (⟨c'.disk.filling, g⟩ : Piece (L.x n).1).dart = c'.disk.dart from funext h3]
      exact h4)
  have hK : KidsNear T (Φ.node z a) L F (kidCells Φ z a e) := by
    refine ⟨?_, fun j hj ε hε => ?_⟩
    · rintro j K ⟨i, -, b, -, rfl⟩
      exact (view_good hR b (a ++ [i])).2.image_subset
    · obtain ⟨i, rfl⟩ := rank_of_piece hR hj
      filter_upwards [hF i ε hε] with n hn P hP hp
      obtain ⟨c', -, h⟩ := hn P hP hp
      exact spatialNear_sub (fun K hK => ⟨i, rfl, hK⟩) h.fine.space
  obtain ⟨G, hg⟩ := hmap Ω T _ L hL hcons F _ hK J hJ
  have hl := hlifts Ω T _ L hL F _ hK J hJ G hg
  obtain ⟨H, hH, hfollow⟩ := hhome (fun n => (L.x n).1) J (T.disk (Φ.node z a))
    hL.2.2.2.1.1 hL.1 (P491.size_pos hL) hJ G hg.1 hg.2.1 hl
  have hg' := P492.isLevelMap_transport hH hg
  obtain ⟨hs, ha⟩ := hnear Ω T _ L hL F _ hK H _ hg' hfollow
  refine ⟨H, hH, fun ε hε => ?_⟩
  have hpos (i : ℕ) : ∀ᶠ n in atTop, ∃ P, (L.pieces n)[L.step (bySize (Φ.path z a) i) n]? = some P ∧ 0 < P.filling.1 := by
    filter_upwards [hkid i 1 one_pos] with n ⟨c', _, g, h2, _, F, _⟩
    exact ⟨_, h2, P492.frame_perimeter_pos F⟩
  have hall : ∀ᶠ n in atTop, ∀ b' ∈ {b' : List ℕ | b'.length ≤ e + 1 ∧ ∀ j ∈ b', (j:ℝ) < 1 / ε}, b' ≠ [] →
      Under Φ z a ε (x n) (c n) (f n) (H n) b' := by
    refine (finite_addresses (e + 1) (1 / ε)).eventually_all.2 fun b' hb' => ?_
    cases b' with
    | nil => exact Eventually.of_forall fun _ h => (h rfl).elim
    | cons i b =>
      exact (address_near hcap hR hL hg' hfollow ha i e b (by simpa using hb'.1) (hpos i)
        (fun ε hε => (hF i ε hε).mono fun n hn P hP hp => (hn P hP hp).imp fun c' h => ⟨h.1, h.2.fine⟩) ε hε).mono fun _ h _ => h
  -- the estimates
  have hfin : {m : ℕ | (m : ℝ) < 1 / ε}.Finite := (finite_lt_nat ⌈1 / ε⌉₊).subset fun i hi => by
    exact_mod_cast (show (i:ℝ) < 1 / ε from hi).trans_le (Nat.le_ceil _)
  have hheld : ∀ᶠ n in atTop, ∀ b' ∈ {b' : List ℕ | b'.length ≤ e ∧ ∀ j ∈ b', (j:ℝ) < 1 / ε}, ∀ m ∈ {m : ℕ | (m : ℝ) < 1 / ε},
      HeldAt Φ z a (x n) (c n) (f n) (H n) b' m := by
    refine (finite_addresses e (1 / ε)).eventually_all.2 fun b' hb' => hfin.eventually_all.2 fun m _ => ?_
    cases b' with
    | nil =>
      have hN := hM.1 a hL.2.2.2.2.1 m
      filter_upwards [hS Ω T _ L hL F _ hK H _ hg' hfollow m _ (nodeS_pos ..) hN, hRi Ω T _ L hL F _ hK H _ hg' hfollow m _ (nodeS_pos ..) hN]
        with n h1 h2
      refine ⟨c n, rfl, fun B hB => ?_⟩
      rw [List.append_nil] at hB
      obtain ⟨h3, B', h4, h5⟩ := hD _ (x n) (c n) (hv n) (L.x n) (r n) (hr n) (L.pieces n) (by rw [← hsp n, ← hw n]; exact hL.2.1 n) _ _ B hB
      refine ⟨h3, ?_⟩
      rw [← hsp n, ← hw n] at h4
      have h6 : HeldIn (1 / (2 * ((m : ℝ) + 1))) (H n) id B' := h4.elim (h1 B') (h2 B')
      intro β β' hβ hβ' q hq q' hq'
      refine (h6 β β' (h5 β hβ) (h5 β' hβ') q hq q' hq').trans_le (one_div_le_one_div_of_le (by positivity) ?_)
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
      linarith
    | cons i b =>
      set m' := carry T (Φ.node z a) (bySize (Φ.path z a) i) m
      obtain ⟨M, hM0, hbM, hmM⟩ : ∃ M : ℝ, 0 < M ∧ (∀ i ∈ b, (i:ℝ) < M) ∧ (m' : ℝ) < M := by
        refine ⟨(b.sum : ℝ) + m' + 1, by positivity, fun i hi => ?_, ?_⟩
        · have : (i : ℝ) ≤ b.sum := by exact_mod_cast List.le_sum_of_mem hi
          have := Nat.cast_nonneg (α := ℝ) m'
          linarith
        · have := Nat.cast_nonneg (α := ℝ) b.sum
          linarith
      have hMM : 1 / (1 / M) = M := one_div_one_div M
      filter_upwards [hpos i, hF i (1 / M) (by positivity), P491.child_cells_agree hL F H ha (rank_piece hR a i)
        (show (0:ℝ) < 1 / (16 * ((m : ℝ) + 1)) by positivity)] with n ⟨P, hP, hp⟩ g1 g2
      obtain ⟨c₁, hc₁, h1⟩ := g1 P hP hp
      have hb : b.length < e := by simpa using hb'.1
      exact held_cons hcap (hf n) hc₁ (hM.2 a i m) (h1.fine.sits b hb.le fun i hi => (hbM i hi).trans_eq hMM.symm)
        (h1.held b hb (fun i hi => (hbM i hi).trans_eq hMM.symm) m' (hmM.trans_eq hMM.symm)) (g2 P hP hp)
  filter_upwards [hs ε hε, hall, hheld] with n h1 h2 h3
  exact ⟨spatialNear_sub (lift_kidCells a e) h1, fun i b hb hl => h2 (i :: b) ⟨by simpa using hb, hl⟩ (List.cons_ne_nil _ _),
    fun b hb hl m hm => h3 b ⟨Nat.lt_succ_iff.1 hb, hl⟩ m hm⟩

variable {X : ℕ → FanInput} {w : ℕ → Window} {a : List ℕ}

/-- For all large disks the caller at `a` has a frame which is fine to the depth `e`, with the estimates. -/
def GoodH (Φ : FanSpace T Z) (X : ℕ → FanInput) (w : ℕ → Window) (z : Z) (a : List ℕ) (e : ℕ) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∃ J, joinedDisk (X n).1.2 = some J ∧ ∃ c, fanFrom J (X n).2 (w n) a = some c ∧
    ∃ F : Frame c.disk.filling, FineH Φ z a e ε (seeded J (X n).2) c c.disk.dart F (Φ.rooted z a)

/-- **The step** (`P911.node_step`). -/
theorem node_step' (hcap : S48.CapSphere) (hmap : S48.LevelMap) (hlifts : S48.LevelLifts) (hhome : S48.NearHomeomorphism)
    (hnear : S48.LevelNear) (hS : LevelSweeps) (hRi : LevelRings) (hD : CallerDarts) (hR : Regular Φ z) (hM : ModGood Φ z) {d : ℕ}
    (hN : NumberConvergence Φ X w z d)
    (hA : ∀ a : List ℕ, a.length < d → ∃ A : NodeData X w a, Level T (Φ.node z a) A.level ∧ Ranked Φ z A)
    (ha : a.length < d) (A : NodeData X w a) (hL : Level T (Φ.node z a) A.level) (hK : Ranked Φ z A)
    (hcons : Consistent T (Φ.node z a) A.level) {e : ℕ} (hG : ∀ i, GoodH Φ X w z (a ++ [i]) e) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ J : JoinedDisk (A.caller n).disk.filling.1 (A.caller n).disk.filling.2, J.Exact →
      ∃ F : Frame (A.caller n).disk.filling, F.cap = J ∧
        FineH Φ z a (e + 1) ε (NodeData.sample A n) (A.caller n) (A.caller n).disk.dart F (Φ.rooted z a) := by
  intro ε hε
  have hk (n : ℕ) : 0 < (A.caller n).disk.filling.1 := (A.isReroot n).1 ▸ P491.size_pos hL n
  have hfit (n : ℕ) := fit_pieces (x := NodeData.sample A n) (P656.fan_valid _ _ _ _ _ (A.reads n)) (A.isReroot n)
    (l₀ := A.level.pieces n) (by rw [← A.split n, ← A.word n]; exact hL.2.1 n)
  choose l hl hfl using hfit
  let L : LevelData := { A.level with pieces := l }
  have hL' : Level T (Φ.node z a) L :=
    ⟨hL.1, fun n => by
      change Explores (A.level.x n) (A.level.split n) (A.level.word n) (l n)
      rw [A.split n, A.word n]; exact hl n, hL.2.2⟩
  have hcons' : Consistent T (Φ.node z a) L := hcons
  let Fits (n : ℕ) (J : JoinedDisk (A.caller n).disk.filling.1 (A.caller n).disk.filling.2) : Prop :=
    ∃ F : Frame (A.caller n).disk.filling, F.cap = J ∧
      FineH Φ z a (e + 1) ε (NodeData.sample A n) (A.caller n) (A.caller n).disk.dart F (Φ.rooted z a)
  have hbad (n : ℕ) : ∃ J : JoinedDisk (A.caller n).disk.filling.1 (A.caller n).disk.filling.2, J.Exact ∧
      (Fits n J → ∀ J', J'.Exact → Fits n J') := by
    by_cases h : ∃ J, J.Exact ∧ ¬ Fits n J
    · obtain ⟨J, h1, h2⟩ := h
      exact ⟨J, h1, fun h3 => (h2 h3).elim⟩
    · obtain ⟨J, hJ⟩ := (hcap (A.caller n).disk.filling (hk n)).1
      exact ⟨J, hJ, fun _ J' hJ' => by_contra fun h' => h ⟨J', hJ', h'⟩⟩
  choose J hJ hJbad using hbad
  suffices h : ∀ᶠ n in atTop, Fits n (J n) from h.mono fun n hn => hJbad n hn
  obtain ⟨H, hH, hnearH⟩ := glue_level' (x := NodeData.sample A) (c := A.caller) (L := L) (r := A.reroot)
    hcap hmap hlifts hhome hnear hS hRi hD hR hM (fun n => P656.fan_valid _ _ _ _ _ (A.reads n)) A.isReroot A.split A.word hL' hcons' e (by
      intro i ε hε
      filter_upwards [shift_event A.offset (hG i ε hε), rank_detached hR hN ha A hL hK i] with n ⟨J, hJ, c', hc', F, hF⟩ ⟨ev, h1, h2⟩
      obtain rfl := Option.some.inj ((A.chosen n).symm.trans hJ)
      have hcc := Option.some.inj (h2.symm.trans hc')
      have hdisk : c'.disk = ev.child := by rw [← hcc]; exact P910.detached_disk ..
      refine ⟨c', (child_descend _ _ i).trans ((node_child A n i).symm.trans hc'), ?_⟩
      obtain ⟨g, g1, g2⟩ : ∃ g, (l n)[A.level.step (bySize (Φ.path z a) i) n]? = some ⟨c'.disk.filling, g⟩ ∧
          ∀ b, (A.caller n).disk.dart (A.reroot n (g b)) = c'.disk.dart b := by
        rw [hdisk]; exact hfl n _ ev h1
      refine ⟨g, g1, g2, F, ?_⟩
      rw [← rooted_child hR (hL.2.2.2.2.1 _)]
      exact hF)
    (fun n => turnCap (A.isReroot n) (hk n) (J n)) (fun n => turnCap_exact _ _ _ (hJ n))
  have hy : RegularDisk (T.disk (Φ.node z a)) := hL.2.2.2.1.1
  obtain ⟨δ₁, hδ₁, h1⟩ := P491.uniform_some (half_pos hε)
  obtain ⟨δ, hδ, h2⟩ := P482.label_near hy hδ₁
  have hball (θ : ℝ) : (T.disk (Φ.node z a)).label θ ∈ closedBall (0:ℂ) 1 := by
    rw [mem_closedBall_zero_iff, P482.label_norm hy]
  filter_upwards [hnearH (ε / 2) (half_pos hε), source_near hR hN hA ha A hL hδ] with n ⟨h3, h4, h6⟩ h5
  have hle := one_div_le_one_div_of_le (half_pos hε) (half_le_self hε.le)
  obtain ⟨F, f1, f0, f2, f3⟩ := space_turn' (A.isReroot n) (hJ n) (hk n) (hH n) hε
    (fun u v huv => h1 _ (hball u) _ (hball v) (h2 u v huv)) h3 (rooted_same a).1 (rooted_same a).2 (rooted_label hy) h5
  refine ⟨F, f1, ⟨f2, fun b hb hlab => ?_⟩, fun b hb hlab m hm => ?_⟩
  · cases b with
    | nil => exact ⟨_, rfl, id, fun _ => rfl, sits_self hcap F hε⟩
    | cons i b =>
      obtain ⟨c', k1, g, k2, k3⟩ := h4 i b (by simpa using hb) fun j hj => (hlab j hj).trans_le hle
      exact ⟨c', k1, A.reroot n ∘ g, k2, (f3 _ _ g _ _ k3).mono (half_le_self hε.le)⟩
  · obtain ⟨c', k1, k2⟩ := h6 b hb (fun j hj => (hlab j hj).trans_le hle) m (hm.trans_le hle)
    exact ⟨c', k1, fun B hB => ⟨(k2 B hB).1, held_turn f0 (k2 B hB).2⟩⟩

#print axioms glue_level'
#print axioms node_step'
end CriticalFK.P1172
