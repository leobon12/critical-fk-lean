import CriticalFK.P2064Join
import CriticalFK.P2064Mate
import CriticalFK.P2064Steps
import CriticalFK.P2009Sample

/-! P2064: what one drawn exploration shows beside its limit, without the caller and the frame (`Sight`): short parts without a large step, late parts, labels,
ring triangles, numbers of large steps. `sight_eventually`: it holds for the scene at all large scales. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2064
open S48 I01 P579 P1491 P2011 S03

variable {n : ℕ+} {M : ST1.Decorated n}

/-- What the step `i` takes off, with the active side. -/
def off (G : DrawnTrace M) (i : ℕ) : Set (ST1.FlagSphere M.1.val) := (G.child i).cell ∪ (G.state i).slotTrace 0

structure Sight (β : S07.Branch S05.D) (size : ℕ → ℝ) (e : ℂ → ST1.Sphere) (s η ε : ℝ) (G : DrawnTrace M) (x : ℕ) (h : ST1.FlagSphere M.1.val → ST1.Sphere) : Prop where
  off : ∀ i < G.trace.steps.length, 1 ≤ s * F05.peelingTime G.trace.perimeter →
    (∀ g, (wordOf G.trace)[i]? = some g → (stepSize g : ℝ) ≤ s * G.trace.perimeter) → I01.Small ε (h '' off G i)
  rest : ∀ l : ℕ, ((S07.branchPath β).1.toReal - s) * F05.peelingTime G.trace.perimeter ≤ l →
    I01.Small ε (h '' {p | (∃ i, l ≤ i ∧ i < G.trace.steps.length ∧ p ∈ P2064.off G i) ∨ ∃ i, l ≤ i ∧ i ≤ G.trace.steps.length ∧ p ∈ (G.state i).cell})
  ring : ∀ i < G.trace.steps.length, ∀ t ∈ (G.state i).flags \ ((G.child i).flags ∪ (G.state (i + 1)).flags), t ∈ (G.state 0).flags ∧
    ∃ q ∈ (G.child i).cell, q ∈ range (ST1.flagInclusion M.1.val t)
  label : ∀ i ≤ G.trace.steps.length, ∃ c, S08.beforeLengths (splitAt G.trace x) (asSequence (wordOf G.trace)) i = some c ∧
    (∀ m, (G.state i).slotTrace m ⊆ (G.state i).cell ∧ ((G.state i).slotTrace m).Nonempty) ∧
    ((i : ℝ) ≤ ((S07.branchPath β).1.toReal - η) * F05.peelingTime G.trace.perimeter → ∀ o : F14.Occurrence, o.Valid c.left c.right →
      ∃ (t : ℝ≥0) (post : Bool) (k : ℝ), (t : ℝ≥0∞) < (S07.branchPath β).1 ∧ (post = false → 0 < t) ∧ 0 ≤ k ∧
        k ≤ S09.stateHeight (S07.branchPath β) (S08.continuumSide o.side) t post ∧ |(i : ℝ) / F05.peelingTime G.trace.perimeter - t| < η ∧
        |(o.height : ℝ) / G.trace.perimeter - k| < η ∧
        |(c.get o.side : ℝ) / G.trace.perimeter - S09.stateHeight (S07.branchPath β) (S08.continuumSide o.side) t post| < η ∧
        ∀ p ∈ (G.state i).slotTrace (occSlot c o), dist (h p) (e (S09.Bstate β (S08.continuumSide o.side) t post k)) < ε)
  count : ∀ N : ℕ, (N : ℝ) < 1 / η → ∀ m : ℝ, size N + η < m →
    (wordOf G.trace).countP (fun a => decide (m * G.trace.perimeter ≤ (a.child : ℝ))) ≤ N
  path : PathNearLate η G.trace.perimeter (splitAt G.trace x) (wordOf G.trace) (S07.branchPath β)
  child : ∀ i g, (wordOf G.trace)[i]? = some g → (G.child i).filling.1 = g.child
  last : ((G.child G.trace.steps.length).filling.1 : ℝ) < η * G.trace.perimeter ∧
    G.child G.trace.steps.length = G.state G.trace.steps.length

section one
variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {z : Z}

/-- Near sides give near sets. -/
theorem held {e : ST3.Sphere → ST1.Sphere} {ε δ : ℝ} {D : S08.Filling} {u : DiskDart D.2 → TutteSide M} {h : ST1.FlagSphere M.1.val → ST1.Sphere} {k : ℕ}
    {x : FiniteSample k} {v : DiskDart D.2 → TutteSide (ST1.representative x.1.1)} {g : ST1.FlagSphere (ST1.representative x.1.1).1.val → ST3.Sphere}
    (he : ∀ p q, dist p q < δ → dist (e p) (e q) < ε / 4)
    (hn : ∀ a, ∀ p ∈ On M (u a), ∃ p' ∈ P1172.sideCell _ (v a), dist (h p) (e (g p')) < ε / 4)
    {B : Set (TutteSide (ST1.representative x.1.1))} (hB : I01.Small δ (g '' ⋃ d ∈ B, P1172.sideCell _ d))
    {X : Set (ST1.FlagSphere M.1.val)} (hX : ∀ p ∈ X, ∃ a, v a ∈ B ∧ p ∈ On M (u a)) : I01.Small ε (h '' X) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  obtain ⟨a, ha, hpa⟩ := hX p hp
  obtain ⟨b, hb, hqb⟩ := hX q hq
  obtain ⟨p', hp', h1⟩ := hn a p hpa
  obtain ⟨q', hq', h2⟩ := hn b q hqb
  have h3 := he _ _ (hB _ ⟨p', mem_iUnion₂.2 ⟨_, ha, hp'⟩, rfl⟩ _ ⟨q', mem_iUnion₂.2 ⟨_, hb, hq'⟩, rfl⟩)
  rw [dist_comm] at h2
  have := dist_triangle4 (h p) (e (g p')) (e (g q')) (h q)
  linarith [dist_nonneg (x := h p) (y := e (g p'))]

theorem trace_flag {t} {p} (hp : p ∈ tutteSideTrace M (.inl t)) : p ∈ range (ST1.flagInclusion M.1.val t) := by
  obtain ⟨q, -, h⟩ := hp; exact ⟨q, h⟩

/-- One sample. -/
theorem sight_one {e : ST3.Sphere → ST1.Sphere} {N : ℕ} {η ε δ : ℝ} (hε : 0 < ε)
    (he : ∀ p q, dist p q < δ → dist (e p) (e q) < ε / 4) (hN : 1 / ((N : ℝ) + 1) ≤ δ) (hηδ : η ≤ δ)
    {G : DrawnTrace M} (hG : P2009.Good G G.trace.steps) {D : S08.Filling} (hD : G.trace.perimeter = D.1) (hD0 : 0 < D.1)
    {u : DiskDart D.2 → TutteSide M} (h0 : P2009.Fit u (G.state 0) (wholePiece D)) {y : ℕ} {h : ST1.FlagSphere M.1.val → ST1.Sphere}
    (hmate : Mate Φ z e N η (ε / 8) D (splitAt G.trace y) (wordOf G.trace) u h) (hne : G.trace.steps ≠ [])
    (hm : (∀ t ∈ (G.state 0).flags, I01.Small (ε / 8) (h '' range (ST1.flagInclusion M.1.val t))) ∧
      ∀ a, I01.Small (ε / 8) (h '' tutteSideTrace M ((G.state 0).dart a))) :
    Sight (T.branch (Φ.node z [])) (Φ.size z ∘ fun i => [i]) (fun c => e (OnePoint.some c)) (P1172.modulus Φ z [] N) η ε G y h := by
  obtain ⟨k, x, c, r, g, hc, hr, hb, hw, hn, hF, hL, hC, hP⟩ := hmate
  rw [← hD] at hF hL hC hP
  have hw' : callerSteps x c = G.trace.steps.map Prod.fst := hw
  have hne' : callerSteps x c ≠ [] := by rw [hw']; simpa using hne
  obtain ⟨A, hA⟩ := exists_beside hG h0 hc hr hw' hne'
  rw [hb, hw] at hA
  obtain ⟨κ, hκ, -⟩ := fit_dart h0
  have hu : ∀ a, u a = (G.state 0).dart (κ.symm a) := fun a => ((hκ _).trans (congrArg (fun b => u ((wholePiece D).dart b)) (κ.apply_symm_apply a))).symm
  have hfl : ∀ a t, u a = .inl t → t ∈ (G.state 0).flags := fun a t h1 =>
    ((P1487.good (hG.geo 0 (Nat.zero_le _))).flags_iff t).2 ⟨_, (hu a).symm.trans h1⟩
  have hnear : ∀ a, ∀ p ∈ On M (u a), ∃ p' ∈ P1172.sideCell _ (c.disk.dart (r a)), dist (h p) (e (g p')) < ε / 4 := by
    intro a p hp
    obtain ⟨p₀, h1, p', h2, h3⟩ := hn a
    refine ⟨p', h2, ?_⟩
    have h4 : dist (h p) (h p₀) < ε / 8 := by
      rcases hp with hp | ⟨t, ht, hp⟩
      · rw [hu a] at hp h1
        exact hm.2 _ _ ⟨p, hp, rfl⟩ _ ⟨p₀, h1, rfl⟩
      · rw [ht] at h1
        exact hm.1 t (hfl a t ht) _ ⟨p, hp, rfl⟩ _ ⟨p₀, trace_flag h1, rfl⟩
    linarith [dist_triangle (h p) (h p₀) (e (g p'))]
  have hold : ∀ B, P1172.Family x c G.trace.perimeter (Φ.path z []).1.toReal (P1172.modulus Φ z [] N) B →
      ∀ X : Set (ST1.FlagSphere M.1.val), (∀ p ∈ X, ∃ a, c.disk.dart (r a) ∈ B ∧ p ∈ On M (u a)) → I01.Small ε (h '' X) := fun B hB X hX =>
    held (v := fun a => c.disk.dart (r a)) he hnear (fun p hp q hq => (hF B hB p hp q hq).trans_le hN) hX
  have hanti : ∀ l i, l ≤ i → i ≤ G.trace.steps.length → A i ⊆ A l := by
    intro l i hli
    induction i, hli using Nat.le_induction with
    | base => intro _; exact subset_rfl
    | succ i hli ih => intro h1; exact (hA.anti i h1).trans (ih (by omega))
  have hend : ∀ l i, l ≤ i → i ≤ G.trace.steps.length → ∀ a ∈ A i, c.disk.dart (r a) ∈ P1172.endSides x c l := fun l i hli hi a ha => by
    obtain ⟨w, h1, h2, -⟩ := hA.read l (hli.trans hi)
    exact ⟨w, h1, (h2 a).2 (hanti l i hli hi ha)⟩
  have hK : (0 : ℝ) < G.trace.perimeter := by rw [hD]; exact_mod_cast hD0
  refine ⟨fun i hi hs hg => ?_, fun l hl => ?_, fun i hi t ht => ?_, fun i hi => ?_, fun N' hN' m hm' => ?_, ?_, fun i g' hg => ?_, ?_⟩
  · refine hold _ (.off i (i + 1) (by push_cast; linarith) fun j e' h1 h2 h3 => ?_) _ fun p hp => ?_
    · obtain rfl : j = i := by omega
      refine hg _ ?_
      rw [← hw]; simp [callerSteps, h3]
    · obtain ⟨a, h1, h2, h3⟩ := hA.part i hi p hp
      obtain ⟨w, g1, g2, -⟩ := hA.read i hi.le
      obtain ⟨w', g3, g4, -⟩ := hA.read (i + 1) hi
      obtain ⟨e', g5, -⟩ := hA.size i hi
      refine ⟨a, ⟨i, w, e', le_rfl, by omega, g1, g5, (g2 a).2 h1, fun h4 => h2 ((g4 a).1 ?_)⟩, h3⟩
      have : w' = e'.after := by simpa [P660.stateOf, g5] using g3.symm
      rw [this]; exact h4
  · refine hold _ (.rest l hl) _ ?_
    rintro p (⟨i, h1, h2, hp⟩ | ⟨i, h1, h2, hp⟩)
    · obtain ⟨a, g1, -, g2⟩ := hA.part i h2 p hp
      exact ⟨a, hend l i h1 h2.le a g1, g2⟩
    · obtain ⟨a, g1, g2⟩ := hA.cell i h2 p hp
      exact ⟨a, hend l i h1 h2 a g1, g2⟩
  · obtain ⟨⟨a, h1⟩, h2⟩ := hA.ring i hi t ht
    exact ⟨hfl a t h1, h2⟩
  · obtain ⟨w, h1, h2, h3, h4, h5⟩ := hA.read i hi
    refine ⟨w.frame.lengths, h3, fun m => slot_cell (by rw [h4]; unfold S08.SideLengths.perimeter; omega) m, fun h6 o ho => ?_⟩
    obtain ⟨t, post, k', f1, f2, f3, f4, f5, f6, f7, f8⟩ := hL i w o h1 h6 ho
    · refine ⟨t, post, k', f1, f2, f3, f4, f5, f6, f7, fun p hp => ?_⟩
      obtain ⟨a, -, g1, g2⟩ := h5 o ho
      rw [g1] at hp
      obtain ⟨p', g3, g4⟩ := hnear a p (.inl hp)
      have g5 := he _ _ ((f8 _ g2 p' g3).trans_le hηδ)
      linarith [dist_triangle (h p) (e (g p')) (e (OnePoint.some (S09.Bstate (T.branch (Φ.node z [])) (S08.continuumSide o.side) t post k')))]
  · obtain ⟨d, h1, h2⟩ := hC N' hN'
    have h3 := sort_count (fun d : FanCaller (ST1.representative x.1.1) => d.disk.filling.1) _ h1 (M := m * G.trace.perimeter) (by
      have h4 := (abs_lt.1 h2).2
      have h5 : (d.disk.filling.1 : ℝ) / G.trace.perimeter < m := by change Φ.size z [N'] + η < m at hm'; linarith
      rwa [div_lt_iff₀ hK] at h5)
    refine le_trans ?_ h3
    rw [List.countP_append]
    refine le_trans (le_of_eq ?_) (Nat.le_add_right _ _)
    rw [← hw, callerSteps, List.countP_map, List.countP_map]
    refine List.countP_congr fun a ha => ?_
    obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
    have hi' : i < G.trace.steps.length := by
      have h4 : (callerTrace x c).length = G.trace.steps.length := by simpa [callerSteps] using congrArg List.length hw'
      exact h4 ▸ (List.getElem?_eq_some_iff.1 hi).1
    obtain ⟨e', g1, -, -, g2⟩ := hA.size i hi'
    obtain rfl := Option.some.inj (hi.symm.trans g1)
    simp only [Function.comp, P505.detachedCaller_disk, g2]
  · exact hP
  · have hi : i < G.trace.steps.length := by
      have := (List.getElem?_eq_some_iff.1 hg).1
      simpa [wordOf] using this
    obtain ⟨e', -, h1, h2, -⟩ := hA.size i hi
    rw [h2, Option.some.inj (h1.symm.trans hg)]
  · obtain ⟨w, -, -, h1, h2, -⟩ := hA.read _ le_rfl
    have h3 : G.child G.trace.steps.length = G.state G.trace.steps.length := (hG.late _ le_rfl).trans hG.last
    have h4 : 1 < (G.trace.perimeter : ℝ) := by
      obtain ⟨w, -, -, -, h2, -⟩ := hA.read 0 (Nat.zero_le _)
      have h5 := (fit_dart h0).choose_spec.2.1
      have : 1 < D.1 := by change _ = D.1 at h5; rw [← h5, h2]; unfold S08.SideLengths.perimeter; omega
      rw [hD]; exact_mod_cast this
    refine ⟨?_, h3⟩
    obtain ⟨⟨H, -, -, -, l, -, h6⟩, -⟩ := hP
    have h7 := h6 (max G.trace.steps.length ⌈(l H : ℝ) * F05.peelingTime G.trace.perimeter⌉₊) w.frame.lengths
      ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)) (by
        rw [P488.before_word _ _ (by simp [wordOf])] at h1
        rw [List.take_of_length_le (by simp [wordOf])] at h1 ⊢
        exact h1)
    rw [h3, h2]; exact h7

theorem sight_eventually {q : ℝ × (Bool → Z)} (S : Scene Φ q) {σ : ℕ → ℕ → ℕ} (hE : S.EarlyAt σ) (hτ : 0 < (stepOf Φ q S.red).path.1.toReal) {ε : ℝ} (hε : 0 < ε) :
    ∃ s > 0, ∃ η₀ > 0, ∀ η, 0 < η → η ≤ η₀ → ∀ᶠ j in atTop,
      Sight (stepOf Φ q S.red).branch (Φ.size (q.2 S.red) ∘ fun i => [i]) (viewOf S.E S.m S.red) s η ε (S.G j) (S.target j) (S.h j) := by
  obtain ⟨δ, hδ, he⟩ := P660.uniform (f := (S.E S.red).trans S.m) (show 0 < ε / 4 by positivity)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨P1172.modulus Φ (q.2 S.red) [] N, P1172.mod_pos .., δ, hδ, fun η hη hηδ => ?_⟩
  filter_upwards [mate_eventually S N hη (show 0 < ε / 8 by positivity), hE.mesh (ε / 8) (by positivity), hE.target,
    hE.steps.eventually (lt_mem_nhds hτ)] with j h1 h2 h3 h4
  have gI := P1742.geo (P1491.joinedAt_exact (S.joined j))
  obtain ⟨m1, m2, -⟩ := P2009.targeted_good (tr := (S.w j).2.trace) gI (F := (S.w j).2.main) rfl rfl
  change P2009.Good (S.G j) (S.G j).trace.steps at m1
  change (S.G j).state 0 = _ at m2
  refine sight_one hε he hN.le hηδ m1 (D := (S.w j).2.main) rfl ?_ ?_ h1 ?_ h2
  · have h3 : 1 ≤ S.target j ∧ S.target j < (S.w j).2.main.1 := h3
    omega
  · rw [m2]; rfl
  · intro h5
    rw [h5] at h4
    simp at h4
end one

end CriticalFK.P2064
