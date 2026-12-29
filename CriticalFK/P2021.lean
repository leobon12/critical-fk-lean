import CriticalFK.P2021Defs
import CriticalFK.P2021Entry

/-! P2021. **Targets are syntax** (`P2021.TargetsKnown`, the repaired text of `P1925.Gap8`), and the clauses which hold without the new hypothesis. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2021
open I01 P1925
open P1893 (Draft Loose ListsOk codeAt keyOf codeFrom ifaceWith wholeInputs)
open P1302 (callers readsTarget)
open P1751 (rimLen requests recorded)
open P1921 (ent)
open H22 (pool poolLen TakenBy Shows)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {a b : S12.Address}

section one
variable (D : Draft c P m x) (hc : codeAt c P m x = c)
include D hc

/-- The entries of the marks are the entries which readers take. -/
theorem count (hb : b ∈ callers c) {f : S12.Address → ℕ} (hf : ∀ d, readsTarget c d → targetPoolIndex x d = some (f d)) :
    recorded c b = {i | ∃ d, readsTarget c d ∧ poolBirth x d = b ∧ f d = i}.ncard := by
  have R := (st D hc).real
  have hn : c.key.marks.Nodup := by rw [P1598.marks_eq R]; exact List.nodup_dedup _
  have h1 : recorded c b = (c.key.marks.filter fun q => q.1 = b ∧ 0 < q.2).toFinset.card :=
    (List.toFinset_card_of_nodup (hn.filter _)).symm
  have h2 : ((c.key.marks.filter fun q => q.1 = b ∧ 0 < q.2).toFinset : Set BirthMark) =
      (fun i : ℕ => ((b, i + 1) : BirthMark)) '' {i | ∃ d, readsTarget c d ∧ poolBirth x d = b ∧ f d = i} := by
    ext ⟨b', n⟩
    simp only [List.coe_toFinset, mem_ofPred_eq, List.mem_filter, decide_eq_true_eq, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨h, rfl, hn⟩
      obtain ⟨d, -, hr, h3, h4⟩ := P1598.mark_source R h
      dsimp only at h3 h4
      rcases h4 with rfl | ⟨j, h4, rfl⟩
      · exact absurd hn (lt_irrefl _)
      · exact ⟨j, ⟨d, hr, h3.symm, Option.some.inj ((hf d hr).symm.trans h4)⟩, rfl, rfl⟩
    · rintro ⟨i, ⟨d, hr, h3, rfl⟩, rfl, rfl⟩
      exact ⟨h3 ▸ P1598.read_mark R hr (hf d hr), rfl, Nat.succ_pos _⟩
  rw [h1, ← ncard_coe_finset, h2, ncard_image_of_injective _ fun i j h => by simpa using h]

theorem pool_get {q : ℕ × List ℕ} (ha : a ∈ callers c) (hq : pool c x (poolBirth x a) = some q) :
    q = (rimLen x (poolBirth x a), (List.range (poolLen c x (poolBirth x a))).map (ent x (poolBirth x a))) := by
  obtain ⟨d, hd⟩ := (st D hc).caller ha
  obtain ⟨h1, E, u, h2, -⟩ := P1598.birth_data (st D hc).real ha hd
  rw [P1921.pool_some (P1921.birth_self (st D hc) h1 h2)] at hq
  exact (Option.some.inj hq).symm

theorem read_get {q : ℕ × List ℕ} (hr : readsTarget c a) (hq : pool c x (poolBirth x a) = some q) {i : ℕ} (hi : targetPoolIndex x a = some i) :
    q.2[i]? = some (ent x (poolBirth x a) i) := by
  rw [pool_get D hc (P1923.reads_mem hr) hq]
  dsimp only
  rw [List.getElem?_map, List.getElem?_range (index_lt (P1923.reads_mem hr) (.inl hr) hi)]; rfl

/-- The clauses `index`, `count`, `apart`, `same` need no slot for the loose callers. -/
theorem apart {d : S12.Address} (hr : readsTarget c d) (ha : Loose c x a) (hda : poolBirth x d = poolBirth x a) {q : ℕ × List ℕ}
    (hq : pool c x (poolBirth x a) = some q) {i v : ℕ} (hi : targetPoolIndex x d = some i) (hv : q.2[i]? = some v) : ¬ May x (poolBirth x a) a v := by
  rw [← hda] at hq
  rw [read_get D hc hr hq hi, hda] at hv
  cases hv
  exact not_may D hc hr ha hda hi

theorem same {m' : MosaicMarks} {y : PalmSample} (D' : Draft c P m' y) (hc' : codeAt c P m' y = c) (hk : keyOf c P m' y = keyOf c P m x)
    (hr : readsTarget c a) {q q' : ℕ × List ℕ} (hq : pool c x (poolBirth x a) = some q) (hq' : pool c y (poolBirth y a) = some q')
    {i : ℕ} (hi : targetPoolIndex x a = some i) : q'.2[i]? = q.2[i]? := by
  have hb := P1923.birth_same (st D hc).real (st D' hc').real hr
  rw [read_get D hc hr hq hi, read_get D' hc' hr hq' ((index_same D hc D' hc' hr).symm.trans hi), Option.some.injEq]
  have h := mark_same hk (P1598.read_mark (st D hc).real hr hi)
  rw [← ent_mark D hc hr] at h
  nth_rw 1 [hb] at h
  rw [← ent_mark D' hc' hr] at h
  exact_mod_cast h

variable (hF : ∃ τ, Fits c x τ)
include hF

theorem shown_index (ha : a ∈ callers c) (hs : Shows c a (poolBirth x a)) : ∃ i, targetPoolIndex x a = some i := by
  by_cases hr : readsTarget c a
  · exact P1923.index_some (st D hc).real hr
  · obtain ⟨τ, hτ⟩ := hF
    exact index_ex D ha (hτ a ⟨ha, fun h => (hs.resolve_left hr) h.symm, hr⟩)

/-- **The own lists are admissible.** -/
theorem own : ListsOk c x (pool c x) := by
  intro b hb
  refine ⟨fun h => by unfold H22.pool; exact ite_eq_right h, fun h => ?_⟩
  refine ⟨_, P1921.pool_some h, fun v hv => ?_, ?_, fun hl => ?_⟩
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hv
    exact ent_lt D hc hb h j
  · rintro a ha rfl hs
    obtain ⟨i, hi⟩ := shown_index D hc hF ha hs
    refine ⟨i, taken D hc ha hi (index_lt ha hs hi), fun _ => ⟨hi, fun q hq => ?_⟩⟩
    rw [pool_get D hc ha hq]
  · have hpos : 0 < poolLen c x b := by
      by_contra h0
      exact hl (by rw [Nat.eq_zero_of_not_pos h0]; rfl)
    obtain ⟨a, ha, he⟩ := List.mem_filterMap.1 (P1596.foldr_mem _ hpos)
    split_ifs at he with hs
    obtain ⟨rfl, hs⟩ := hs
    obtain ⟨i, hi, h1⟩ := Option.map_eq_some_iff.1 he
    refine ⟨a, ha, rfl, hs, ?_⟩
    have h2 : ((List.range (poolLen c x (poolBirth x a))).map (ent x (poolBirth x a))).length - 1 = i := by
      rw [List.length_map, List.length_range]
      change i + 1 = poolLen c x (poolBirth x a) at h1
      omega
    rw [h2]
    exact taken D hc ha hi (index_lt ha hs hi)

omit hF in
/-- The slot of its own target, for each loose caller. -/
theorem own_slot (ha : Loose c x a) {i : ℕ} (hi : targetPoolIndex x a = some i) {d} (hd : mosaicCaller x a = some d) :
    d.target x.2.1 = some (slotAt x (poolBirth x a) (ent x (poolBirth x a) i)) := by
  obtain ⟨B, t, h1, -, h3, h4⟩ := entry D hc ha.1 hd i
  obtain ⟨t', k1, k2⟩ := P1595.target_eq _ ((P1598.index_eq hd).trans hi)
  cases h3.symm.trans k1
  rw [k2]
  unfold slotAt
  rw [h1]
  simp [h4]

omit hc hF in
/-- **With its own targets the interfaces of a chart are its interfaces.** -/
theorem iface_own {T : S12.Address → ℕ} (hT : ∀ a, Loose c x a → ∀ d, mosaicCaller x a = some d → d.target x.2.1 = some (T a)) (q : BoundaryPort) :
    ifaceWith c P m x T q = chartInterface x P c.key.requests m q := by
  unfold ifaceWith
  split
  swap; · rfl
  rename_i a hr
  split_ifs with h
  swap; · rfl
  obtain ⟨h2, h3⟩ := h
  obtain ⟨d, hd⟩ := P1988.caller_ex D h3.1
  have hz := P874.requestState_zero hd
  have hs : P874.start x d = ⟨d.disk, frameAt d.disk.boundary d.sourceIndex (d.disk.boundary.idxOf (T a))⟩ := by
    unfold P874.start
    rw [hT a h3 d hd]; rfl
  have hf : ((mosaicCaller x a).map (·.fresh)).getD false = false :=
    Bool.eq_false_iff.2 fun h => h3.2.1 ((P1988.fresh_birth D h3.1).1 h)
  have hr' : (mosaicRequests c.key.requests)[q.1]? = some (.terminal a .start) := hr
  unfold chartInterface
  rw [P1302.piece_at hr', h2]
  have e2 : (readMosaicPiece x P (mosaicRequests c.key.requests) m q.1 (.terminal a .start)) =
      ⟨.terminal a .start, 0, 0, some (P874.start x d), some (P874.start x d), [], 0, 0⟩ := by
    rw [← hz]; rfl
  have e3 : MosaicPiece.inputs (x := x) ⟨.terminal a .start, 0, 0,
      some ⟨d.disk, frameAt d.disk.boundary d.sourceIndex (d.disk.boundary.idxOf (T a))⟩,
      some ⟨d.disk, frameAt d.disk.boundary d.sourceIndex (d.disk.boundary.idxOf (T a))⟩, [], 0, 0⟩ = wholeInputs x a (T a) := by
    unfold wholeInputs
    rw [hd]
    unfold MosaicPiece.inputs
    exact ite_eq_right fun h => absurd (hf.symm.trans h.2) (by decide)
  rw [e2, hs]
  dsimp only
  rw [e3]; rfl

theorem code : ∃ τ, Fits c x τ ∧ codeWith c P m x τ = c ∧ ∀ a, Loose c x a → ∀ q, pool c x (poolBirth x a) = some q →
    ∃ i, TakenBy x (poolBirth x a) a q.2 i ∧ q.2[i]? = some (τ a) := by
  have hi : ∀ a, Loose c x a → targetPoolIndex x a = some ((targetPoolIndex x a).getD 0) := fun a ha => by
    obtain ⟨i, h⟩ := shown_index D hc hF ha.1 (.inr (Ne.symm ha.2.1)); rw [h]; rfl
  refine ⟨fun a => ent x (poolBirth x a) ((targetPoolIndex x a).getD 0), fun a ha => ((index_iff D hc ha.1).1 (hi a ha)).1, ?_, fun a ha q hq => ?_⟩
  · have hk : chartKey x c.key.requests = c.key := by
      have := D.2.1; unfold SlotChartKey.Valid at this
      rw [chartKey, ← this]
    have h1 : codeAt c P m x = codeFrom c.key c.groups (chartInterface x P c.key.requests m) := by
      unfold codeAt; rw [P1893.codeFrom_chart, hk]
    refine Eq.trans ?_ hc
    rw [h1]
    exact congrArg (codeFrom c.key c.groups) (funext fun q => iface_own D (fun a ha d hd => own_slot D hc ha (hi a ha) hd) q)
  · have hlt := index_lt ha.1 (.inr (Ne.symm ha.2.1)) (hi a ha)
    refine ⟨(targetPoolIndex x a).getD 0, ?_, ?_⟩
    · rw [pool_get D hc ha.1 hq]
      exact taken D hc ha.1 (hi a ha) hlt
    · rw [pool_get D hc ha.1 hq]
      dsimp only
      rw [List.getElem?_map, List.getElem?_range hlt]; rfl
end one

/-- **TARGETS ARE SYNTAX** (`P1925.Gap8` with the repaired text). -/
theorem targetsKnown_of : TargetsKnown := by
  intro c _
  by_cases h : ∃ P m x, Draft c P m x ∧ codeAt c P m x = c
  · obtain ⟨P₀, m₀, x₀, D₀, hc₀⟩ := h
    refine ⟨fun d => (targetPoolIndex x₀ d).getD 0, fun P _ m x D hc hF => ?_⟩
    have hf : ∀ d, readsTarget c d → targetPoolIndex x d = some ((targetPoolIndex x₀ d).getD 0) := fun d hr => by
      rw [index_same D₀ hc₀ D hc hr]
      obtain ⟨i, hi⟩ := P1923.index_some (st D hc).real hr
      rw [hi]; rfl
    exact ⟨hf, fun b hb => count D hc hb hf, own D hc hF, code D hc hF, fun d a hr ha hda q hq v hv => apart D hc hr ha hda hq (hf d hr) hv,
      fun m' y D' hc' hk d hr q q' hq hq' => same D hc D' hc' hk hr hq hq' (hf d hr)⟩
  · exact ⟨fun _ => 0, fun P _ m x D hc => (h ⟨P, m, x, D, hc⟩).elim⟩

end CriticalFK.P2021
#print axioms CriticalFK.P2021.targetsKnown_of
