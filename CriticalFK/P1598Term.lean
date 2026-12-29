import CriticalFK.P1598Sizes

/-! P1598: the last disk of a caller which carries a terminal is that terminal. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1598
open I01 P1302

variable {c : FiniteChartCode} {x y : PalmSample} {K P : ℝ} {m : MosaicMarks} {k : RawChartKey c} {s : List (ℕ × ℕ)} {κ : Skeleton}

theorem kept_terminal (hx : c.Realized x P m) {q : ℕ} (h : termKept c q) : ∃ a t, (rq c)[q]? = some (.terminal a t) := by
  obtain ⟨b, hb⟩ := h
  have h1 := (P1118.terminal_group hx (P1118.layout_terminal hb)).2
  unfold retainedTerminal at h1
  split at h1
  · rename_i a t h2; exact ⟨a, t, h2⟩
  · cases h1

/-- The survivor of the code is the disk of the terminal. -/
theorem rest_terminal (G : Good c K P m x) {q : ℕ} {a t} (hq : (rq c)[q]? = some (.terminal a t)) :
    a ∈ callers c ∧ restOf c x P m a = termDisk c x P m q := by
  have hmem := pc_mem (x := x) (P := P) (m := m) hq
  have ha : a ∈ callers c := by
    have := address_caller hmem
    rwa [pc_request] at this
  refine ⟨ha, ?_⟩
  obtain ⟨d, hd⟩ := G.caller ha
  have hstop : stopStep c x P m a = (pc c x P m q (.terminal a t)).first :=
    G.filled.2.2.2.1 _ hmem a t (pc_request _ _)
  set L := stopStep c x P m a with hL
  have hLe : L ≤ (mosaicTrace x a).length := G.stop_le a
  obtain ⟨z, hz⟩ := state_exists hd hLe
  have h1 : (pc c x P m q (.terminal a t)).after = some z := by
    rw [← hz, hstop]; rfl
  have h2 : (pc c x P m q (.terminal a t)).last = L := by rw [hstop]; rfl
  obtain ⟨z', hz', hpos⟩ := G.adm.alive q a t hq
  have : z' = z := Option.some.inj (hz'.symm.trans h1)
  subst this
  have h3 : termDisk c x P m q = (if L = 0 ∧ d.fresh = true then z'.disk else z'.pointedDisk).filling := by
    unfold termDisk
    rw [pc_get hq]
    simp only [Option.bind_some, MosaicPiece.terminalDisk, MosaicPiece.terminalCell, h1, h2, pc_request, MosaicRequest.address, hd,
      Option.map_some, Option.getD_some]
  have h4 : restOf c x P m a = if L = 0 then d.disk.filling else z'.pointedDisk.filling := by
    unfold restOf
    rw [hd, Option.map_some, Option.getD_some, code_rest hd, min_eq_left hLe, hz]
    rfl
  rw [h3, h4]
  by_cases h0 : L = 0
  · rw [h0] at hz
    have hdz : z'.disk = d.disk := by
      have : mosaicState x a 0 = some ⟨d.disk, frameAt d.disk.boundary d.sourceIndex
        (d.disk.boundary.idxOf ((d.target x.2.1).getD d.active))⟩ := by simp [mosaicState, hd]
      rw [hz] at this
      rw [Option.some.inj this]
    rw [ite_eq_left h0]
    by_cases hf : d.fresh = true
    · rw [ite_eq_left ⟨h0, hf⟩, hdz]
    · rw [ite_eq_right (fun h => hf h.2)]
      exact (start_pointed hd (by simpa using hf) (hdz ▸ hpos) hz).symm
  · rw [ite_eq_right h0, ite_eq_right (fun h => h0 h.1)]

/-- The rest has the perimeter at the end of the chain. -/
theorem rest_perim (G : Good c K P m x) {a : S12.Address} (ha : a ∈ callers c) :
    (restOf c x P m a).1 = perim x a (stopStep c x P m a) := by
  obtain ⟨d, hd⟩ := G.caller ha
  unfold restOf
  rw [hd, Option.map_some, Option.getD_some, rest_size hd, min_eq_left (G.stop_le a)]

/-- Weight of the last disk of a. -/
def lastW (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (a : S12.Address) (D : S08.Filling) : ℝ≥0∞ :=
  if ∀ q t, (rq c)[q]? = some (.terminal a t) → termKept c q → D = termDisk c x P m q then diskMass D else 0

theorem last_value (hx : x ∈ Cls c K P m k s κ) (hy : y ∈ Cls c K P m k s κ) (a : S12.Address) :
    lastW c x P m a (restOf c y P m a) = diskMass (restOf c y P m a) := by
  unfold lastW
  rw [ite_eq_left]
  intro q t hq hk
  rw [(rest_terminal hy.1 hq).2, share_term (cls_key hx hy) hk]

/-- Requests at a. -/
def atA (c : FiniteChartCode) (a : S12.Address) : Finset ℕ :=
  (Finset.range (rq c).length).filter fun q => ((rq c)[q]?).map (·.address) = some a

theorem last_sum (G : Good c K P m x) (a : S12.Address) (n : ℕ) :
    ∑' D : S08.Filling, (if D.1 = n then lastW c x P m a D else 0) ≤ ∏ q ∈ atA c a, termVal c x P m q := by
  by_cases h : ∃ q t, (rq c)[q]? = some (.terminal a t) ∧ termKept c q
  · obtain ⟨q, t, hq, hk⟩ := h
    have hmem : q ∈ atA c a := Finset.mem_filter.2 ⟨Finset.mem_range.2 (List.getElem?_eq_some_iff.1 hq).1, by rw [hq]; rfl⟩
    rw [Finset.prod_eq_single_of_mem q hmem]
    · have h1 : ∀ D : S08.Filling, (if D.1 = n then lastW c x P m a D else 0) ≤
          if D = termDisk c x P m q then diskMass (termDisk c x P m q) else 0 := by
        intro D
        unfold lastW
        split_ifs with h1 h2 h3 h3
        · rw [h3]
        · exact absurd (h2 q t hq hk) h3
        all_goals exact zero_le
      refine (ENNReal.tsum_le_tsum h1).trans ?_
      rw [tsum_ite_eq, termVal, ite_eq_left hk]
    · intro j hj hne
      unfold termVal
      rw [ite_eq_right]
      intro hkj
      obtain ⟨a', t', hj'⟩ := kept_terminal G.real hkj
      have ha' := (Finset.mem_filter.1 hj).2
      rw [hj', Option.map_some, Option.some.injEq] at ha'
      have ha' : a' = a := ha'
      subst ha'
      have := G.adm.separate _ _ _ _ hj' hq hne
      unfold MosaicPiece.Separate at this
      rw [P562.readMosaicPiece_request, P562.readMosaicPiece_request] at this
      exact this rfl
  · rw [Finset.prod_eq_one]
    · refine le_trans (ENNReal.tsum_le_tsum fun D => ?_) (P529.terminal_mass_sum n).le
      split_ifs with h1
      · unfold lastW
        split_ifs
        · rw [diskMass, h1]
        · exact zero_le
      · exact zero_le
    · intro j hj
      unfold termVal
      rw [ite_eq_right]
      intro hkj
      obtain ⟨a', t', hj'⟩ := kept_terminal G.real hkj
      have ha' := (Finset.mem_filter.1 hj).2
      rw [hj', Option.map_some, Option.some.injEq] at ha'
      have ha' : a' = a := ha'
      subst ha'
      exact h ⟨j, t', hj', hkj⟩

theorem prod_requests (f : ℕ → ℝ≥0∞) : ∏ i : Fin (cn c), ∏ q ∈ atA c (ad c i), f q = ∏ q ∈ Finset.range (rq c).length, f q := by
  have hn : (callers c).Nodup := List.nodup_dedup _
  rw [← Finset.prod_biUnion]
  · refine Finset.prod_congr (Finset.ext fun q => ?_) fun _ _ => rfl
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, atA, Finset.mem_filter]
    constructor
    · rintro ⟨i, h, -⟩; exact h
    · intro h
      have hq := List.getElem?_eq_getElem (Finset.mem_range.1 h)
      have ha : ((rq c)[q]'(Finset.mem_range.1 h)).address ∈ callers c :=
        List.mem_dedup.2 (List.mem_flatMap.2 ⟨_, List.getElem_mem _, self_ancestor _⟩)
      obtain ⟨i, hi, he⟩ := List.getElem_of_mem ha
      refine ⟨⟨i, hi⟩, h, ?_⟩
      rw [hq, Option.map_some, ← he]; rfl
  · intro i _ j _ hij
    refine Finset.disjoint_left.2 fun q h1 h2 => hij ?_
    have h3 := (Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2
    exact Fin.ext (hn.getElem_inj_iff.1 (Option.some.inj h3))

end CriticalFK.P1598
