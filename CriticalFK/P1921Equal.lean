import CriticalFK.P1921Share

/-! P1921: `keyPart` and `npMass` are functions of the key and the hidden data. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1921
open I01 P1302 P1598 S03 P873 P872 P865

variable {c : FiniteChartCode} {x y : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem fresh_of_self (G : St c P m x) {a : S12.Address} (ha : a ∈ callers c) {d} (hd : mosaicCaller x a = some d)
    (h : poolBirth x a = a) : ∃ D b, d = freshCaller x.2.1 D b := by
  rcases kind G ha hd with h1 | ⟨s, l, v, e, sd, j, -, h1, -, h3, h4, -, -, -, -, h9, -⟩
  · exact h1
  · exfalso
    rw [birth_parent G ha h3 hd h4 (by rw [h9])] at h
    have h7 := birth_short (x := x) a.dropLast
    rw [h, List.length_dropLast] at h7
    have := List.length_pos_of_ne_nil h1
    omega

theorem fresh_iff (G : St c P m x) {a : S12.Address} (ha : a ∈ callers c) {d} (hd : mosaicCaller x a = some d) :
    d.fresh = true ↔ poolBirth x a = a := by
  constructor
  · intro h
    rcases kind G ha hd with ⟨D, b, rfl⟩ | ⟨s, l, v, e, sd, j, -, h1, -, h3, h4, -, -, -, -, h9, -⟩
    · exact birth_self G ha hd
    · rw [h9] at h; cases h
  · intro h
    obtain ⟨D, b, rfl⟩ := fresh_of_self G ha hd h
    rfl

theorem perim_zero {a : S12.Address} {d} (hd : mosaicCaller x a = some d) : perim x a 0 = d.disk.filling.1 := by
  simp [perim, mosaicState, hd]

namespace Near
variable (N : Near c P m x y)
include N

theorem size {a : S12.Address} (ha : a ∈ callers c) : perim x a 0 = perim y a 0 := by
  obtain ⟨d, hd⟩ := N.left.caller ha
  obtain ⟨d', hd'⟩ := N.right.caller ha
  have T := N.twin
  rw [perim_zero hd, perim_zero hd']
  by_cases h : poolBirth x a = a
  · obtain ⟨D, b, rfl⟩ := fresh_of_self N.left ha hd h
    obtain ⟨D', b', rfl⟩ := fresh_of_self N.right ha hd' (T.self ha h)
    have h1 := (T.len ha h).1
    simp only [P1751.rimLen, hd, hd', Option.map_some, Option.getD_some, rim_length] at h1
    exact h1
  · have h' : poolBirth y a ≠ a := fun h' => h (T.symm.self ha h')
    rcases kind N.left ha hd with ⟨D, b, rfl⟩ | ⟨s, l, v, e, sd, j, -, h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩
    · exact absurd (birth_self N.left ha hd) h
    rcases kind N.right ha hd' with ⟨D, b, rfl⟩ | ⟨s', l', v', e', sd', j', -, -, -, -, h4', h5', h6', h7', h8', h9', -⟩
    · exact absurd (birth_self N.right ha hd') h'
    have hll := T.born a ha (.inl ⟨h1, h2, l, e, sd, j, h5, h6, h7⟩)
    rw [h5, h5', Option.some.injEq] at hll
    subst hll
    have hj := N.jump ((N.left.entered_iff h3).1 (P1596.mem_entered.2 ⟨a, ha, ⟨h1, h2, rfl⟩, h5⟩)) h6 h6'
    rw [h9, h9']
    exact (trace_step h6 ⟨0, S03.pointDisk⟩).2.2.symm.trans (hj.child.trans (trace_step h6' ⟨0, S03.pointDisk⟩).2.2)

theorem perims {a : S12.Address} (ha : a ∈ callers c) : ∀ t ≤ stopStep c x P m a, perim x a t = perim y a t := by
  intro t
  induction t with
  | zero => intro _; exact N.size ha
  | succ t ih =>
    intro ht
    obtain ⟨e, e', h1, h2, h3⟩ := N.get ha (Nat.lt_of_succ_le ht)
    obtain ⟨z₁, hz₁⟩ := event_at h1
    obtain ⟨z₂, hz₂⟩ := event_at h2
    rw [(trace_step h1 ⟨0, S03.pointDisk⟩).2.1, (trace_step h2 ⟨0, S03.pointDisk⟩).2.1, ih (by omega)]
    rcases forget_cases (fun _ _ => runs_pos hz₁) (fun _ _ => runs_pos hz₂) h3 with ⟨s, j, q1, q2⟩ | ⟨s, r, r', q1, q2, q3⟩
    · rw [q1, q2]
    · rw [q1, q2]; simp only [nx, q3]

theorem frame {a : S12.Address} (ha : a ∈ callers c) {d d'} (hd : mosaicCaller x a = some d) (hd' : mosaicCaller y a = some d') :
    P1751.frameMass (codeOf x.2.1 d (stopStep c x P m a) (entered c x a) (decide ((a,0) ∈ c.key.marks)) (decide (readsTarget c a))) =
    P1751.frameMass (codeOf y.2.1 d' (stopStep c y P m a) (entered c y a) (decide ((a,0) ∈ c.key.marks)) (decide (readsTarget c a))) := by
  have T := N.twin
  unfold P1751.frameMass
  have hf : d.fresh = d'.fresh := by
    rw [Bool.eq_iff_iff, fresh_iff N.left ha hd, fresh_iff N.right ha hd']
    exact ⟨T.self ha, T.symm.self ha⟩
  congr 1
  · congr 1
    · congr 1
      · rw [code_size hd, code_size hd', N.size ha]
        simp only [codeOf, hf]
        split_ifs <;> simp_all
      · by_cases hr : readsTarget c a
        · have := T.target ha hr hd hd'
          simp only [codeOf, hr, decide_true, ite_true]
          rw [this]
        · simp [codeOf, hr]
    · rw [code_size hd, code_size hd', N.size ha, rest_size hd, rest_size hd', min_eq_left (N.left.stop_le ha),
        min_eq_left (N.right.stop_le ha), N.perims ha _ le_rfl, N.stop ha]
  · congr 1
    refine List.ext_getElem? fun t => ?_
    simp only [List.getElem?_map, List.getElem?_zipIdx, code_steps hd, code_steps hd']
    rw [← N.stop ha]
    split_ifs with ht
    · obtain ⟨e, e', h1, h2, -⟩ := N.get ha ht
      rw [h1, h2]
      simp only [Option.map_some, Option.some.injEq, Nat.zero_add]
      change (if t ∈ entered c x a then ENNReal.ofReal (S03.cStar⁻¹ ^ 2 * S03.f e.step.child) else 1) =
        if t ∈ entered c y a then ENNReal.ofReal (S03.cStar⁻¹ ^ 2 * S03.f e'.step.child) else 1
      by_cases h : t ∈ entered c x a
      · rw [ite_eq_left h, ite_eq_left ((N.entered_same ha).1 h), (N.jump ((N.left.entered_iff ha).1 h) h1 h2).child]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h ((N.entered_same ha).2 h'))]
    · rfl

theorem keyPart_eq : P1751.keyPart c P m x = P1751.keyPart c P m y := by
  unfold P1751.keyPart
  rw [N.blue, N.key]
  congr 1
  congr 1
  · congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs
    · rfl
    · rw [(N.runs j).1, (N.runs j).2]
  · unfold chartCode
    dsimp only
    rw [List.map_map, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun a ha => ?_)
    obtain ⟨d, hd⟩ := N.left.caller ha
    obtain ⟨d', hd'⟩ := N.right.caller ha
    simp only [Function.comp_apply, hd, hd', Option.map_some, Option.getD_some]
    exact N.frame ha hd hd'

theorem free_term {i : ℕ} (h : P1751.FreeTerminal c i) : ∃ a t, (rq c)[i]? = some (.terminal a t) := by
  have h1 := h.1
  unfold retainedTerminal at h1
  split at h1
  · rename_i a t h2; exact ⟨a, t, h2⟩
  · cases h1

theorem npMass_eq (n : P1751.NPart c) : P1751.npMass c P m x n = P1751.npMass c P m y n := by
  unfold P1751.npMass
  congr 1
  · congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      have h := (share_sweep N.key i).2
      rw [actual_items, actual_items, List.map_map, List.map_map]
      simp only [Function.comp_def]
      rw [h]
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [(N.runs j).1, (N.runs j).2]
  · refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h : P1751.FreeTerminal c i.val
    · obtain ⟨a, t, hi⟩ := N.free_term h
      obtain ⟨ha, h1, h2⟩ := N.left.rest_terminal hi
      obtain ⟨-, h1', h2'⟩ := N.right.rest_terminal hi
      have h3 := N.left.rest_perim ha
      have h3' := N.right.rest_perim ha
      rw [N.perims ha _ le_rfl, N.stop ha, ← h3', h1, h1'] at h3
      rw [h2, h2', Option.map_some, Option.map_some, h3]
    · rw [ite_eq_right h, ite_eq_right h]

/-- The slices have equal places. -/
theorem outer (j : Fin c.key.schema.chunks) : (sl c x P m j).outerStart = (sl c y P m j).outerStart ∧
    (sl c x P m j).outerStop = (sl c y P m j).outerStop := by
  have hc := (share_discrepancy N.key N.left.real N.right.real j).2.1
  have h1 := (slice_runs N.left.real.1 j).2.1
  have h2 := (slice_runs N.right.real.1 j).2.1
  unfold MosaicPiece.outerCount at hc
  suffices h : (sl c x P m j).outerStart = (sl c y P m j).outerStart from ⟨h, by omega⟩
  have hi := (c_spec j).1
  have hch := (c_spec j).2.1
  rcases chunk_cases hch with ⟨t, u, hr⟩ | hj
  · unfold sl
    rw [hr]
    simp only [pc, readMosaicPiece, N.blue]
  · obtain ⟨e, s, runs, g1, g2, g3, -, g5⟩ := chunk_face N.left.real.1 hi hch hj
    obtain ⟨e', s', runs', g1', g2', g3', -, g5'⟩ := chunk_face N.right.real.1 hi hch hj
    have hl : runs.length = runs'.length := by
      rw [← (N.lay hi).1] at g3'
      rcases N.jump ⟨_, _, hi, hj, rfl, rfl⟩ g3 g3' with ⟨s1, j1, q1, -⟩ | ⟨s1, r1, r2, q1, q2, q3, -⟩
      · rw [g2] at q1; cases q1
      · rw [g2] at q1; rw [g2'] at q2; cases q1; cases q2; exact q3
    unfold sl
    generalize cR c j = r at *
    cases r with
    | fresh | sweep | central | terminal | bridge => simp [MosaicRequest.isJump, MosaicRequest.isChunk] at hj hch
    | face a ε => rw [(g5 ⟨a, ε, rfl⟩).1, (g5' ⟨a, ε, rfl⟩).1]
    | chunk a ε t u =>
      have val : ∀ {z : PalmSample} {e : PeelEvent (ST1.representative z.2.1.1.1)} {s runs}, (pc c z P m (cI c j) (.chunk a ε t u)).events = [e] →
          e.step = .face s runs → (pc c z P m (cI c j) (.chunk a ε t u)).outerStart = ⌊(runs.length:ℝ)*mosaicTime m t⌋₊ := by
        intro z e s runs h1 h2
        simp only [pc, readMosaicPiece] at h1 ⊢
        split at h1
        · simp at h1
        · rename_i j' e' h3
          simp only [List.cons.injEq, and_true] at h1
          subst h1
          simp only [h3, h2]
      rw [val g1 g2, val g1' g2', hl]

end Near
end CriticalFK.P1921
