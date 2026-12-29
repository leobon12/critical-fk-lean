import CriticalFK.P2010Glue
import CriticalFK.P1172Fan

/-! P2010, gluing: `P1172.node_step'` with the labels of the frontiers of the caller in the same frame. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical
namespace CriticalFK.P2010
open S48 I01 S03 P658 P911 P660 P1172

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {z : Z}

variable {X : ℕ → FanInput} {w : ℕ → Window} {a : List ℕ}

/-- **The step** (`P1172.node_step'`) with the labels. -/
theorem node_seen (hcap : S48.CapSphere) (hmap : S48.LevelMap) (hlifts : S48.LevelLifts) (hhome : S48.NearHomeomorphism)
    (hnear : S48.LevelNear) (hS : LevelSweeps) (hRi : LevelRings) (hD : CallerDarts) (hR : Regular Φ z) (hM : ModGood Φ z) {d : ℕ}
    (hN : NumberConvergence Φ X w z d)
    (hA : ∀ a : List ℕ, a.length < d → ∃ A : NodeData X w a, Level T (Φ.node z a) A.level ∧ Ranked Φ z A)
    (hI : S07.IntrinsicClock (T.path (Φ.node z a))) (ha : a.length < d) (A : NodeData X w a) (hL : Level T (Φ.node z a) A.level) (hK : Ranked Φ z A)
    (hcons : Consistent T (Φ.node z a) A.level) {e : ℕ} (hG : ∀ i, GoodH Φ X w z (a ++ [i]) e) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ J : JoinedDisk (A.caller n).disk.filling.1 (A.caller n).disk.filling.2, J.Exact →
      ∃ F : Frame (A.caller n).disk.filling, F.cap = J ∧
        FineH Φ z a (e + 1) ε (NodeData.sample A n) (A.caller n) (A.caller n).disk.dart F (Φ.rooted z a) ∧
        CallerSeen T (Φ.node z a) ε (NodeData.sample A n) (A.caller n) (A.caller n).disk.dart F := by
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
      FineH Φ z a (e + 1) ε (NodeData.sample A n) (A.caller n) (A.caller n).disk.dart F (Φ.rooted z a) ∧
        CallerSeen T (Φ.node z a) ε (NodeData.sample A n) (A.caller n) (A.caller n).disk.dart F
  have hbad (n : ℕ) : ∃ J : JoinedDisk (A.caller n).disk.filling.1 (A.caller n).disk.filling.2, J.Exact ∧
      (Fits n J → ∀ J', J'.Exact → Fits n J') := by
    by_cases h : ∃ J, J.Exact ∧ ¬ Fits n J
    · obtain ⟨J, h1, h2⟩ := h
      exact ⟨J, h1, fun h3 => (h2 h3).elim⟩
    · obtain ⟨J, hJ⟩ := (hcap (A.caller n).disk.filling (hk n)).1
      exact ⟨J, hJ, fun _ J' hJ' => by_contra fun h' => h ⟨J', hJ', h'⟩⟩
  choose J hJ hJbad using hbad
  suffices h : ∀ᶠ n in atTop, Fits n (J n) from h.mono fun n hn => hJbad n hn
  obtain ⟨H, hH, hnearH⟩ := glue_seen (x := NodeData.sample A) (c := A.caller) (L := L) (r := A.reroot)
    hcap hmap hlifts hhome hnear hS hRi hD hR hM hI (fun n => P656.fan_valid _ _ _ _ _ (A.reads n)) A.isReroot A.split A.word hL' hcons' e (by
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
  filter_upwards [hnearH (ε / 2) (half_pos hε), source_near hR hN hA ha A hL hδ, rank_detached hR hN ha A hL hK 0]
    with n ⟨h3, h4, h6, h7⟩ h5 ⟨ev, h8, _⟩
  have hle := one_div_le_one_div_of_le (half_pos hε) (half_le_self hε.le)
  obtain ⟨F, f1, f0, f2, f3⟩ := space_turn' (A.isReroot n) (hJ n) (hk n) (hH n) hε
    (fun u v huv => h1 _ (hball u) _ (hball v) (h2 u v huv)) h3 (rooted_same a).1 (rooted_same a).2 (rooted_label hy) h5
  refine ⟨F, f1, ⟨⟨f2, fun b hb hlab => ?_⟩, fun b hb hlab m hm => ?_⟩, callerSeen_of (P656.fan_valid _ _ _ _ _ (A.reads n)) (A.isReroot n) (fun h9 => ?_) f0 hε (by
    rw [← A.split n, ← A.word n]; exact h7)⟩
  · cases b with
    | nil => exact ⟨_, rfl, id, fun _ => rfl, sits_self hcap F hε⟩
    | cons i b =>
      obtain ⟨c', k1, g, k2, k3⟩ := h4 i b (by simpa using hb) fun j hj => (hlab j hj).trans_le hle
      exact ⟨c', k1, A.reroot n ∘ g, k2, (f3 _ _ g _ _ k3).mono (half_le_self hε.le)⟩
  · obtain ⟨c', k1, k2⟩ := h6 b hb (fun j hj => (hlab j hj).trans_le hle) m (hm.trans_le hle)
    exact ⟨c', k1, fun B hB => ⟨(k2 B hB).1, held_turn f0 (k2 B hB).2⟩⟩
  · rw [List.map_eq_nil_iff.1 h9] at h8
    simp at h8

end CriticalFK.P2010
