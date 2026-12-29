import CriticalFK.P1986Main
import CriticalFK.P1986Geo

/-! P1986. **Every marked reading is a combination.** -/
noncomputable section
open Set Filter Topology
open scoped Classical NNReal BigOperators
namespace CriticalFK.P1986
open I01 P1402 P1893 P1957
open P1302 (callers childStep readsTarget)
open P1751 (requests)
open P1752 (isCut Follows ringId)
open P965 (IsCut BornAt jumpAt innerBefore rimLen sourceAt low)
open P865 (isRing centrals)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {a n : S12.Address}

/-- The slice of a ring in terms of the exposed face. -/
theorem slice_see (h : Draft c P m x) {i n ε t u} (hi : (requests c)[i]? = some (.chunk n ε t u)) {z e σ runs} (he : jumpAt x P c.key.requests m n i z e)
    (hs : e.step = .face σ runs) : (pcs c P m x i (.chunk n ε t u)).outerStart = ⌊(runs.length : ℝ) * mosaicTime m t⌋₊ ∧
      (pcs c P m x i (.chunk n ε t u)).outerStop = ⌊(runs.length : ℝ) * mosaicTime m u⌋₊ ∧
      (pcs c P m x i (.chunk n ε t u)).outerStop ≤ runs.length ∧ ∀ o, ibAt (pcs c P m x i (.chunk n ε t u)) o = (runs.take o).sum := by
  obtain ⟨z', e', h1, h2, -⟩ := jump_see h hi rfl
  obtain rfl := Option.some.inj (h1.2.symm.trans he.2)
  obtain ⟨k, e2, σ', runs', h3, h4, -, -, h6, h7, h8⟩ := P1752.chunk_jump (real' h) hi
  have h9 : (pcs c P m x i (.chunk n ε t u)).events = [e2] := by
    simp [readMosaicPiece, MosaicRequest.address, h3]
  obtain rfl := List.singleton_injective (h2.symm.trans h9)
  rw [hs] at h4
  cases h4
  refine ⟨h6, h7, h8, fun o => ?_⟩
  have h10 : (pcs c P m x i (.chunk n ε t u)).request = .chunk n ε t u := P562.readMosaicPiece_request _ _ _ _ _ _
  simp only [ibAt, h10, h2, List.head?_cons, Option.map_some, hs]

/-- The slices before a slice of a ring are in the same ring. -/
theorem chain_ring (h : Draft c P m x) {i n ε t u} (hi : (requests c)[i]? = some (.chunk n ε t u)) {i'} (hf : Relation.ReflTransGen (Follows (requests c)) i i') :
    ∃ r, (requests c)[i']? = some r ∧ isRing r = true ∧ r.address = n ∧ i' ∈ ringSet c P m x n i := by
  obtain ⟨b, h1, h2, h3⟩ := P1752.follows_ring (real' h) hf hi rfl
  cases b with
  | chunk n' ε' t' u' =>
    simp only [ringId, Prod.mk.injEq, true_and] at h3
    obtain ⟨rfl, h3⟩ := h3
    refine ⟨_, h1, rfl, rfl, Finset.mem_filter.2 ⟨P865.mem_rings.2 ⟨_, h1, rfl, rfl⟩, ?_⟩⟩
    have h1' : (requests c)[i']? = some (.chunk n ε' t' u') := h1
    rw [P865.firstAt_eq h1', P865.firstAt_eq hi]; exact h3.symm
  | central t' u' => simp [ringId] at h3
  | _ => simp [isCut] at h2

theorem chain_central (h : Draft c P m x) {i t u} (hi : (requests c)[i]? = some (.central t u)) {i'} (hf : Relation.ReflTransGen (Follows (requests c)) i i') :
    i' ∈ centrals (requests c) := by
  obtain ⟨b, h1, h2, h3⟩ := P1752.follows_ring (real' h) hf hi rfl
  cases b with
  | chunk n' ε' t' u' => simp [ringId] at h3
  | central t' u' => exact P865.mem_centrals.2 ⟨_, _, h1⟩
  | _ => simp [isCut] at h2

variable {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {s : ChartScales}

/-- One disk has one caller. -/
theorem same_caller (H : Run c Q M X s) (hn : n ∈ callers c) (ha : a ∈ callers c) (h : ∀ᶠ j in atTop, mosaicCaller (X j) n = mosaicCaller (X j) a) : n = a := by
  obtain ⟨j, hj⟩ := h.exists
  obtain ⟨g, hg⟩ := caller_darts (H.draft j) hn
  obtain ⟨d, hd⟩ : ∃ d, mosaicCaller (X j) n = some d := by
    by_contra hd
    have : mosaicCaller (X j) n = none := by
      cases h0 : mosaicCaller (X j) n with
      | none => rfl
      | some d => exact absurd ⟨d, h0⟩ hd
    simp [P873.nameDarts, this] at hg
  exact P1598.caller_unique (real' (H.draft j)) hn ha hd (hj ▸ hd) rfl

/-- **The marked readings.** -/
theorem seen_cb (H : Run c Q M X s) {n : S12.Address} {y : ℕ → ℤ} (hy : Seen c Q M X n y) : ∀ a ∈ callers c,
    (∀ᶠ j in atTop, mosaicCaller (X j) n = mosaicCaller (X j) a) → Cb c Q M X (I0 c Q M X a) ∅ y := by
  have hroot : ([] : S12.Address) ∈ callers c := P1920.blue_used (c := codeAt c (Q 0) (M 0) (X 0)) (whole' (H.draft 0))
  induction hy with
  | const n k => exact fun a _ _ => Comb.const _ _ k
  | rim n => exact fun a ha he => Comb.congr (rim_cb H ha).1 (he.mono fun j hj => rim_congr hj)
  | @low n t u σ hr ht hu =>
    intro a ha he
    obtain rfl := same_caller H (reads_mem hr) ha he
    obtain ⟨k1, k2⟩ := (known_all H _ n rfl hr).sides H hr (E := ∅) (by simp)
    have hmk := mark_cb (A := I0 c Q M X n) (E := ∅) H hr (notMem_empty _)
    have h0 : Cb c Q M X (I0 c Q M X n) ∅ fun j => (P965.sideLen (X j) n 0 σ : ℤ) := by
      cases σ with
      | left => exact (k1.add hmk).congr (.of_forall fun j => by ring)
      | right => exact (k2.sub hmk).congr (.of_forall fun j => by ring)
    rcases le_total (stp c (Q 0) (M 0) (X 0) n t) (stp c (Q 0) (M 0) (X 0) n u) with h1 | h1
    · exact ((low_cb H ha (outside_ins (P := Q 0) (m := M 0) (X 0) n) σ ht _ u hu h1 rfl).add h0).congr (.of_forall fun j => by ring)
    · rcases h1.eq_or_lt with h2 | h2
      · exact ((low_cb H ha (outside_ins (P := Q 0) (m := M 0) (X 0) n) σ ht _ u hu h2.ge rfl).add h0).congr (.of_forall fun j => by ring)
      · refine (Comb.const _ _ 0).congr (.of_forall fun j => ?_)
        have h3 := (H.lt_iff ha hu ht 0 j).1 h2
        have h4 : {k | ∃ i, stp c (Q j) (M j) (X j) n t ≤ i ∧ i ≤ stp c (Q j) (M j) (X j) n u ∧ k = P965.sideLen (X j) n i σ} = ∅ := by
          ext k; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; rintro ⟨i, h5, h6, -⟩; omega
        unfold low; rw [h4, Nat.sInf_empty]; rfl
  | @source n hr =>
    intro a ha he
    obtain rfl := same_caller H (reads_mem hr) ha he
    exact (known_all H _ n rfl hr ∅ (by simp)).1
  | sub _ _ ih ih' => exact fun a ha he => (ih a ha he).sub (ih' a ha he)
  | congr _ h ih => exact fun a ha he => (ih a ha he).congr (h.mono fun j hj => hj.symm)
  | @up n n' i y _ hB ih =>
    intro a ha he
    have hev : ∀ᶠ j in atTop, _ ∧ ∃ z e σ k, jumpAt (X j) (Q j) c.key.requests (M j) n i z e ∧ e.step = F14.Step.bridge σ k :=
      (hB.and he).mono fun j ⟨⟨z, e, σ, k, h1, h2⟩, h3⟩ => And.intro (born_same (H.draft j) h1 ha h3) ⟨z, e, σ, k, h1.1, h2⟩
    obtain ⟨j, ⟨n1, n2, h4, h5⟩, z, e, σ, k, h6, h7⟩ := hev.exists
    obtain ⟨i', r, B⟩ := by_ex (H.draft j) ha n1 n2
    have hpc := reads_mem B.reads
    have hins : I0 c Q M X a = I0 c Q M X a.dropLast := by
      obtain ⟨z', e', ⟨g1, -⟩, -, g3⟩ := by_born (H.draft j) ha n1 n2 B
      have h8 : stp c (Q j) (M j) (X j) a.dropLast (.beforeJump i') = stp c (Q j) (M j) (X j) n (.beforeJump i) := by
        have h9 := B.step.symm.trans h5
        simp only [stp, requestStep, h9]; rfl
      have h9 : e' = e := Option.some.inj (g1.2.symm.trans ((congrArg (fun l => (mosaicTrace (X j) a.dropLast)[l]?) h8).trans ((congrArg (fun T => T[stp c (Q j) (M j) (X j) n (.beforeJump i)]?) (trace_congr h4).symm).trans h6.2)))
      have hbr : P1923.isUp r = false := by
        by_contra hup
        rw [ite_eq_left (by simpa using hup), h9, h7] at g3
        obtain ⟨_, _, g3⟩ := g3; cases g3
      obtain ⟨n0, ε, rfl⟩ := not_up B.jump hbr
      exact ins_bridge n1 n2 (H.by_all ha n1 n2 B 0)
    have := ih a.dropLast hpc (hev.mono fun j h => h.1.2.2.1)
    rwa [← hins] at this
  | @slice n i ε t u t' N hi ht hN =>
    intro a ha he
    have hnc : n ∈ callers c := H.jump_mem hi rfl
    obtain rfl := same_caller H hnc ha he
    have h1 := (cut_cb (E := ∅) (A := I0 c Q M X n) H _ i _ hi rfl rfl).1 fun i' hf => by
      obtain ⟨r, g1, g2, g3, -⟩ := chain_ring (H.draft 0) hi hf
      exact ins_own g1 g2 g3
    rcases ht with rfl | rfl
    · refine h1.1.congr (hN.mono fun j ⟨z, e, σ, runs, g1, g2, g3⟩ => ?_)
      rw [(slice_see (H.draft j) hi g1 g2).1, g3]
    · refine h1.2.congr (hN.mono fun j ⟨z, e, σ, runs, g1, g2, g3⟩ => ?_)
      rw [(slice_see (H.draft j) hi g1 g2).2.1, g3]
  | @blue t u t' hi ht =>
    intro a ha he
    obtain rfl := same_caller H hroot ha he
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hi
    have h1 := (cut_cb (E := ∅) (A := I0 c Q M X []) H _ i _ hi rfl rfl).1 fun i' hf => by
      rw [show I0 c Q M X [] = ∅ from ins_nil]; exact notMem_empty _
    rcases ht with rfl | rfl
    · exact h1.1.congr (.of_forall fun j => rfl)
    · exact h1.2.congr (.of_forall fun j => rfl)
  | @red t u t' hi ht =>
    intro a ha he
    have hred : [0] ∈ callers c := (whole' (H.draft 0)).2.2.2.2
    obtain rfl := same_caller H hred ha he
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hi
    have h1 := (cut_cb (E := ∅) (A := I0 c Q M X [0]) H _ i _ hi rfl rfl).2 fun i' hf => by
      rw [show I0 c Q M X [0] = _ from ins_red]; exact ⟨i', chain_central (H.draft 0) hi hf, rfl⟩
    have h2 : ∀ j o, ibAt (pcs c (Q j) (M j) (X j) i (.central t u)) o = innerBefore (centralPanel (X j)) o := fun j o => by
      have h10 : (pcs c (Q j) (M j) (X j) i (.central t u)).request = .central t u := P562.readMosaicPiece_request _ _ _ _ _ _
      simp only [ibAt, h10]
    rcases ht with rfl | rfl
    · exact h1.1.congr (.of_forall fun j => by rw [h2]; rfl)
    · exact h1.2.congr (.of_forall fun j => by rw [h2]; rfl)
  | @inner n n' i ε t u t' y hi ht hB =>
    intro a ha he
    have hnc : n ∈ callers c := H.jump_mem hi rfl
    have hev := (hB.and he).mono fun j ⟨⟨z, e, σ, runs, h1, h2, h2'⟩, h3⟩ => born_same (H.draft j) h1 ha h3
    obtain ⟨j0, n1, n2, h4, h5⟩ := hev.exists
    obtain ⟨i', r, B'⟩ := by_ex (H.draft j0) ha n1 n2
    obtain rfl := same_caller H hnc (reads_mem B'.reads) (hev.mono fun j h => h.2.2.1)
    have B : By c (Q j0) (M j0) (X j0) a i (.chunk a.dropLast ε t u) := by
      refine ⟨hi, rfl, rfl, ?_⟩
      have g1 : designatedStep (X j0) (Q j0) (requests c) (M j0) a.dropLast i = some _ := P1921.piece_desig (st' (H.draft j0)) hi rfl
      rw [h5, g1]
      simp only [stp, requestStep, g1]; rfl
    have B0 := H.by_all ha n1 n2 B 0
    have h1 := (cut_cb (E := ∅) (A := I0 c Q M X a) H _ i _ hi rfl rfl).2 fun i' hf => by
      obtain ⟨-, -, -, -, g4⟩ := chain_ring (H.draft 0) hi hf
      exact ringSet_ins (H.draft 0) ha n1 n2 B0 rfl g4
    have face : ∀ j z e σ runs o, jumpAt (X j) (Q j) c.key.requests (M j) a.dropLast i z e → e.step = .face σ runs → o ≤ runs.length →
        innerBefore (facePanel (X j).2.1 z e) o = (runs.take o).sum := fun j z e σ runs o g1 g2 ho => by
      obtain ⟨g3, f, g4⟩ := ((P1645.step_lengths g1.1 g1.2).2 σ _ g2).2
      exact P1681.inner_face g2 ⟨f, g4⟩ ho
    rcases ht with rfl | rfl
    · refine h1.1.congr (hB.mono fun j ⟨z, e, σ, runs, g1, g2, g3⟩ => ?_)
      obtain ⟨k1, k2, k3, k4⟩ := slice_see (H.draft j) hi g1.1 g2
      have k5 : (pcs c (Q j) (M j) (X j) i _).outerStart < (pcs c (Q j) (M j) (X j) i _).outerStop := (P1752.slice_facts (real' (H.draft j)) hi rfl).1
      rw [g3, k4, ← k1, face j z e σ runs _ g1.1 g2 (by omega)]
    · refine h1.2.congr (hB.mono fun j ⟨z, e, σ, runs, g1, g2, g3⟩ => ?_)
      obtain ⟨k1, k2, k3, k4⟩ := slice_see (H.draft j) hi g1.1 g2
      rw [g3, k4, ← k2, face j z e σ runs _ g1.1 g2 k3]

theorem tame_all (H : Run c Q M X s) {n : S12.Address} (hn : n ∈ callers c) {y : ℕ → ℤ} (hy : Seen c Q M X n y) : P1645.Tame Q y :=
  Comb.tame (H.free _) (seen_cb H hy n hn (.of_forall fun _ => rfl))

end CriticalFK.P1986
