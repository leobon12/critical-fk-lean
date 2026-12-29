import CriticalFK.P1761Found
import CriticalFK.P1730Face
import CriticalFK.P1856Repair
import CriticalFK.P1888Links
import CriticalFK.P1779Count

/-! P2131: panels which run once along a loop. If far triangles of the panel are apart (`P1856.PanelApart`), then two flags of the loop
which are drawn near each other are joined by a short walk along the loop (`Reads.near`). The panel of a face step and the central panel are of this kind. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2131
open I01 S03 ST1

section one
variable {n : ℕ+} {M : Decorated n}

abbrev Gr (M : Decorated n) := interfaceGraph M.1.val M.2
abbrev lp (M : Decorated n) (t : ST1.Flag n) := (Gr M).connectedComponentMk t

/-- The two flags are joined by a walk along the loop with at most N steps. -/
def Joined (M : Decorated n) (t u : ST1.Flag n) (N : ℕ) : Prop := ∃ w : (Gr M).Walk t u, w.length ≤ N

theorem Joined.symm {t u : ST1.Flag n} {N : ℕ} (h : Joined M t u N) : Joined M u t N := by
  obtain ⟨w, hw⟩ := h; exact ⟨w.reverse, by rwa [SimpleGraph.Walk.length_reverse]⟩

theorem Joined.trans {t u v : ST1.Flag n} {N K : ℕ} (h : Joined M t u N) (h' : Joined M u v K) : Joined M t v (N + K) := by
  obtain ⟨w, hw⟩ := h; obtain ⟨w', hw'⟩ := h'
  exact ⟨w.append w', by rw [SimpleGraph.Walk.length_append]; omega⟩

theorem Joined.mono {t u : ST1.Flag n} {N K : ℕ} (h : Joined M t u N) (hN : N ≤ K) : Joined M t u K := h.imp fun _ h => h.trans hN

theorem Joined.refl (t : ST1.Flag n) (N : ℕ) : Joined M t t N := ⟨.nil, Nat.zero_le _⟩

theorem adj_seam (t : ST1.Flag n) : (Gr M).Adj t (seam M t) := ⟨(P70.seam_ne M t).symm, Or.inl (Or.inr rfl)⟩
theorem adj_link (t : ST1.Flag n) : (Gr M).Adj t (across M.1.val 1 t) := ⟨(P70.across_ne _ _ _).symm, Or.inl (Or.inl rfl)⟩

theorem joined_seam (t : ST1.Flag n) : Joined M t (seam M t) 1 := ⟨(adj_seam t).toWalk, by simp⟩
theorem joined_link (t : ST1.Flag n) : Joined M t (across M.1.val 1 t) 1 := ⟨(adj_link t).toWalk, by simp⟩

theorem joined_half {t u : ST1.Flag n} (h : t = u ∨ t = seam M u) : Joined M t u 1 := by
  rcases h with rfl | rfl
  · exact .refl _ _
  · exact (joined_seam u).symm

/-- The panel r runs once along the loop L. -/
structure Reads (r : RingPanel M) (L : Interface M.1.val M.2) (u : Fin r.length → ST1.Flag n) : Prop where
  flag : ∀ i, r.flag i = some (u i)
  all : ∀ t, lp M t = L → ∃ i, t = u i ∨ t = seam M (u i)
  step : ∀ i, Joined M (u i) (u (cyclicNext i)) 3

theorem Reads.iterate {r : RingPanel M} {L} {u} (h : Reads r L u) (i : Fin r.length) : ∀ k : ℕ, Joined M (u i) (u (cyclicNext^[k] i)) (3 * k)
  | 0 => .refl _ _
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact ((h.iterate i k).trans (h.step _)).mono (by omega)

theorem next_val {m : ℕ} (i : Fin m) (k : ℕ) : (cyclicNext^[k] i).val = (i.val + k) % m := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [cyclicNext, ih]
    rw [Nat.mod_add_mod, add_assoc]

/-- Along the ring from i to i'. -/
theorem Reads.gap {r : RingPanel M} {L} {u} (h : Reads r L u) {i i' : Fin r.length} (hi : i.val ≤ i'.val) :
    Joined M (u i) (u i') (3 * (i'.val - i.val)) ∧ Joined M (u i) (u i') (3 * (r.length - (i'.val - i.val))) := by
  constructor
  · have h1 := h.iterate i (i'.val - i.val)
    have e : cyclicNext^[i'.val - i.val] i = i' := by
      ext; rw [next_val, show i.val + (i'.val - i.val) = i'.val by omega, Nat.mod_eq_of_lt i'.isLt]
    rwa [e] at h1
  · have h1 := h.iterate i' (r.length - (i'.val - i.val))
    have e : cyclicNext^[r.length - (i'.val - i.val)] i' = i := by
      ext; rw [next_val, show i'.val + (r.length - (i'.val - i.val)) = i.val + r.length by have := i'.isLt; omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    rw [e] at h1
    exact h1.symm

/-- **Two flags of the loop which are drawn near each other are near along the loop.** -/
theorem Reads.near {x : PalmSample} {r : RingPanel (representative x.2.1.1.1)} {L} {u} (h : Reads r L u)
    {f : FlagSphere (representative x.2.1.1.1).1.val → ST1.Sphere} {l ρ : ℝ} (ha : P1856.PanelApart f r l ρ)
    {t v : ST1.Flag (ST4.size x.1)} (ht : lp _ t = L) (hv : lp _ v = L)
    (hc : ∀ t' v', (t = t' ∨ t = seam (representative x.2.1.1.1) t') → (v = v' ∨ v = seam (representative x.2.1.1.1) v') →
      ∃ p p', dist (f (flagInclusion (representative x.2.1.1.1).1.val t' p)) (f (flagInclusion (representative x.2.1.1.1).1.val v' p')) < ρ) :
    ∃ N : ℕ, (N : ℝ) ≤ 3 * l + 2 ∧ Joined (representative x.2.1.1.1) t v N := by
  obtain ⟨i, hi⟩ := h.all t ht
  obtain ⟨i', hi'⟩ := h.all v hv
  have key : ∃ N : ℕ, (N : ℝ) ≤ 3 * l ∧ Joined (representative x.2.1.1.1) (u i) (u i') N := by
    have main : ∀ i i' : Fin r.length, i.val ≤ i'.val → (∃ p p', dist (f (flagInclusion (representative x.2.1.1.1).1.val (u i) p))
        (f (flagInclusion (representative x.2.1.1.1).1.val (u i') p')) < ρ) → ∃ N : ℕ, (N : ℝ) ≤ 3 * l ∧ Joined (representative x.2.1.1.1) (u i) (u i') N := by
      rintro i i' hle ⟨p, p', hp⟩
      obtain ⟨h1, h2⟩ := h.gap hle
      by_cases c1 : l ≤ (i' : ℝ) - i
      · refine ⟨_, ?_, h2⟩
        by_contra c2
        refine absurd (ha i i' c1 ?_ _ _ (h.flag i) (h.flag i') p p') (not_le.2 hp)
        have := i'.isLt
        rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub hle] at c2
        push_cast at c2
        linarith
      · refine ⟨_, ?_, h1⟩
        rw [Nat.cast_mul, Nat.cast_sub hle]; push_cast; linarith
    rcases le_total i.val i'.val with hle | hle
    · exact main i i' hle (hc _ _ hi hi')
    · obtain ⟨p, p', hp⟩ := hc _ _ hi hi'
      obtain ⟨N, h1, h2⟩ := main i' i hle ⟨p', p, by rwa [dist_comm]⟩
      exact ⟨N, h1, h2.symm⟩
  obtain ⟨N, h1, h2⟩ := key
  refine ⟨1 + N + 1, by push_cast; linarith, ((joined_half hi).trans h2).trans (joined_half hi').symm⟩

/-- A strand, read at one flag of each of its triangles. -/
theorem reads_of_strand {r : RingPanel M} {w : Fin r.length → Bool} {φ : Fin r.length → ST1.Flag n} (hφ : P1311.Strand M r.length w φ)
    {u : Fin r.length → ST1.Flag n} (hu : ∀ i, r.flag i = some (u i)) (ht : ∀ i, u i = φ i ∨ u i = seam M (φ i)) (m : Fin r.length) :
    Reads r (lp M (φ m)) u := by
  have flip : ∀ {a b : ST1.Flag n}, a = b ∨ a = seam M b → b = a ∨ b = seam M a := by
    rintro a b (rfl | rfl)
    · exact .inl rfl
    · exact .inr (P70.seam_involutive M b).symm
  refine ⟨hu, fun t h => ?_, fun i => ?_⟩
  · obtain ⟨j, hj⟩ := P1779.strand_all hφ m h
    refine ⟨j, ?_⟩
    rcases hj with rfl | rfl <;> rcases ht j with h1 | h1 <;> rw [h1]
    · exact .inl rfl
    · exact .inr (P70.seam_involutive M _).symm
    · exact .inr rfl
    · exact .inl rfl
  · have h1 : Joined M (φ i) (φ (cyclicNext i)) 2 := by
      rw [hφ.step]; exact (joined_link _).trans (joined_seam _)
    by_cases h2 : u i = φ i
    · rw [h2]; exact h1.trans (joined_half (ht _)).symm
    · have h2 := (ht i).resolve_left h2
      by_cases h3 : u (cyclicNext i) = φ (cyclicNext i)
      · rw [h3]; exact ((joined_half (.inr h2)).trans h1).mono le_rfl
      · have h3 := (ht (cyclicNext i)).resolve_left h3
        -- both are the second flags: go back over the link
        have h4 : across M.1.val 1 (φ i) = seam M (φ (cyclicNext i)) := by
          rw [hφ.step, P1311.turn, P70.seam_involutive M]
        rw [h2, h3, ← h4]
        exact ((joined_seam _).symm.trans (joined_link _)).mono (by omega)

end one

theorem flag_iff {n : ℕ+} {M : Decorated n} (d : TutteSide M) (u : ST1.Flag n) : crossedFlag d = some u ↔ d = .inl u := by
  cases d <;> simp [crossedFlag]

/-- **The panel of a face step** runs once along the loop around the child of the step. -/
theorem face_reads {k : ℕ} {x : FiniteSample k} {z : PeelState (representative x.1.1)} {a : PeelEvent (representative x.1.1)} (hz : P872.Exact z.disk)
    (ha : IsPeelEvent x z a) {s : F14.Side} {runs : List ℕ} (hs : a.step = .face s runs) (hp : 0 < a.child.filling.1) :
    ∃ u, Reads (facePanel x z a) (lp (representative x.1.1) a.child.outerFlag) u := by
  obtain ⟨-, -, -, e, he, hD, -⟩ := P1172.event_face ha hs
  obtain ⟨hf, hn, hc, h4⟩ := id he
  obtain ⟨m, h1, hfb, -⟩ := P1480.slot_letter ha hs hp hp
  obtain ⟨φ, hφ, hφ'⟩ := P1311.strand_of (M := representative x.1.1) (w := fun i : Fin (runWord s runs).length => (runWord s runs)[i])
    (f := fun y => z.disk.dart (e (.inr y))) (fun a b h => Sum.inr_injective (e.injective (ha.1.1 h)))
    (fun i b => (hz.2.1 _).1 ((hc (.inr (i, b))).1 trivial))
    (fun i => by rw [← hz.1, ← hf]; rfl)
    (fun i => by
      rw [← hz.2.2 _ ((hc (.inr (i, (runWord s runs)[i]))).1 trivial), ← hn]
      have : faceNext a.child.filling.2 a.after.disk.filling.2 (runWord s runs) (.inr (i, (runWord s runs)[i])) = .inr (i, !(runWord s runs)[i]) := ite_eq_left rfl
      rw [this])
  have hx : ∃ e, FacePanelIdentification x z s runs a.child a.after.disk e := ⟨_, (P1351.panel_face hs ha).choose_spec.1⟩
  have hpanel : facePanel x z a = ⟨(runWord s runs).length, runs.length,
      (fun i => P1351.baseAt s runs i),
      (fun i => crossedFlag (z.disk.dart (hx.choose (.inr (i, (runWord s runs)[i]))))),
      (fun i => (faceBase a.child.filling.2 a.after.disk.filling.2 (runWord s runs) i).map
        (fun b => sideNumber (z.disk.dart (hx.choose b)))),
      (fun i => (runWord s runs)[i])⟩ := by
    unfold facePanel
    rw [hs]
    exact dite_eq_left hx
  have he' := hx.choose_spec
  have hpu : ∀ i, ∃ u, z.disk.dart (hx.choose (.inr (i, (runWord s runs)[i]))) = .inl u ∧ (u = φ i ∨ u = seam (representative x.1.1) (φ i)) := by
    intro i
    obtain ⟨T, r, hT⟩ := P656.valid_rooted ha.1
    have hring := P1351.ring_unique rfl rfl _ (hT.join ha.1.1 he'.1) (hT.join ha.1.1 he) (i, (runWord s runs)[i])
    simp only [Equiv.trans_apply] at hring
    have hee : hx.choose (.inr (i, (runWord s runs)[i])) = e (.inr (i, (runWord s runs)[i])) := r.symm.injective hring
    obtain ⟨u, hu⟩ := (hz.2.1 _).1 ((hc (.inr (i, (runWord s runs)[i]))).1 trivial)
    refine ⟨u, by rw [hee]; exact hu, ?_⟩
    cases hw : (runWord s runs)[i]
    · rw [hw] at hu
      have n2 := hz.2.2 _ ((hc (.inr (i, false))).1 trivial)
      have m2 : faceNext a.child.filling.2 a.after.disk.filling.2 (runWord s runs) (.inr (i, false)) = .inr (i, true) := by
        refine (ite_eq_left hw.symm).trans ?_; rfl
      rw [← hn, m2, hu, hφ' i] at n2
      rcases P84.next_cases (representative x.1.1) u with ⟨h5, -⟩ | ⟨h5, -⟩
      · rw [h5] at n2; rw [Sum.inl.inj n2]; exact .inr (P70.seam_involutive _ _).symm
      · rw [h5] at n2; cases n2
    · rw [hw] at hu
      exact .inl (Sum.inl.inj ((hφ' i).symm.trans hu)).symm
  have hcomp : lp (representative x.1.1) a.child.outerFlag = lp (representative x.1.1) (φ m) := by
    have hsl := P656.slotDart_spec a.child hp 0
    set d := P656.slotDart a.child hp 0
    have hub : ¬ diskCrossed z.disk.filling.2 (e (.inl (.inl (.inl d)))) := by
      rw [← hc]; exact P490.Slot.uncrossed ⟨_, hsl⟩
    obtain ⟨q, hq⟩ := P872.uncrossed hz hub
    have ho : a.child.outerFlag = triangleFlag _ q := by
      unfold EmbeddedDisk.outerFlag
      rw [hsl]; dsimp only; rw [hD, hq]
    have n2 := hz.2.2 _ ((hc (.inr (m, true))).1 trivial)
    have m2 : faceNext a.child.filling.2 a.after.disk.filling.2 (runWord s runs) (.inr (m, true)) = .inl (.inl (.inl d)) := by
      refine (ite_eq_right ?_).trans (by rw [hfb]; rfl)
      rw [h1]; simp
    rw [← hn, m2, hφ' m, hq] at n2
    have hvq : triangleOf (representative x.1.1) (φ m) = q := by
      simp only [tutteNext] at n2
      split_ifs at n2
      exact (Sum.inr.inj n2).symm
    rw [ho]
    rcases P872.triangle_pair (hvq.trans (P872.triangle_flag q).symm) with h | h
    · rw [h]
    · rw [h]; exact P70.seam_component _ _
  choose u hu1 hu2 using hpu
  rw [hcomp]
  generalize facePanel x z a = r at hpanel
  subst hpanel
  exact ⟨u, reads_of_strand (r := ⟨_, _, _, _, _, _⟩) hφ (fun i => (flag_iff _ _).2 (hu1 i)) hu2 m⟩

/-- **The central panel** runs once along the marked loop. -/
theorem central_reads {x : PalmSample} {pair} (h : embeddedCut (markedLoop x) = some pair) : ∃ u, Reads (centralPanel x) (markedLoop x).loop u := by
  unfold embeddedCut at h
  dsimp only at h
  cases hq : selectedCut (markedLoop x)
      (bluePerimeter (ST1.representative (markedLoop x).map) (markedLoop x).loop)
      (redPerimeter (ST1.representative (markedLoop x).map) (markedLoop x).loop) with
  | none => rw [hq] at h; simp only [bind, Option.bind] at h; contradiction
  | some q =>
    rw [hq] at h
    simp only [bind, Option.bind] at h
    split at h
    case isFalse => contradiction
    case isTrue hex =>
    have hp : centralPanel x = ⟨palmBlue x + palmRed x, palmBlue x,
        (fun i => ((List.ofFn q.1.val).take (i.val+1)).count true - 1),
        (fun i => crossedFlag (hex.choose.symm (.inr (i,q.1.val i)))),
        (fun i => (ringBase q.1 q.2.1 q.2.2 i).map (fun a => sideNumber (hex.choose.symm a))), q.1.val⟩ := by
      unfold centralPanel palmBlue palmRed
      dsimp only
      rw [hq]
      exact dite_eq_left hex
    have H := hex.choose_spec
    set e := hex.choose
    obtain ⟨φ, hφ, hφ'⟩ := P1311.strand_of (M := representative x.2.1.1.1) (w := q.1.val) (f := fun y => e.symm (.inr y))
      (fun a b h => Sum.inr_injective (e.symm.injective h))
      (fun i b => (H.2.2.1 _).2 (by rw [e.apply_symm_apply]; trivial))
      (fun i => by
        refine (e.symm_apply_eq).2 ?_
        refine Eq.trans ?_ (H.1 _).symm
        rw [e.apply_symm_apply]; rfl)
      (fun i => by
        refine (e.eq_symm_apply).2 ((H.2.1 _).trans ?_)
        rw [e.apply_symm_apply]; exact ite_eq_left rfl)
    have hpu : ∀ i, ∃ u, e.symm (.inr (i, q.1.val i)) = .inl u ∧ (u = φ i ∨ u = seam (representative x.2.1.1.1) (φ i)) := by
      intro i
      obtain ⟨u, h1, h2⟩ := P872.ring_triangle H (i := i) (b := true) (t := φ i) ((e.symm_apply_eq).1 (hφ' i)).symm
      exact ⟨u, h1, P872.triangle_pair h2⟩
    choose u hu1 hu2 using hpu
    obtain ⟨i₀, -, h0⟩ := H.2.2.2
    have h3 : (markedLoop x).start = φ i₀ := Sum.inl.inj (((e.symm_apply_eq).2 h0.symm).symm.trans (hφ' i₀))
    have h4 : (markedLoop x).loop = lp (representative x.2.1.1.1) (φ i₀) := by rw [← h3]; rfl
    rw [h4]
    generalize centralPanel x = r at hp ⊢
    subst hp
    exact ⟨u, reads_of_strand (r := ⟨_, _, _, _, _, _⟩) hφ (fun i => (flag_iff _ _).2 (hu1 i)) hu2 i₀⟩

end CriticalFK.P2131
