import CriticalFK.P487Traj

/-! The readout of S09 of an exploration of S48. The frontiers are mirror images, because the
offsets of S09 are counted from the target through the left side. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P487
open S03 Function S08 S48 F14 P160

/-- The vertex of the whole disk at an occurrence of a survivor. -/
def Node.at {D : Filling} (N : Node D) (o : Occurrence) : FillingVertex D :=
  N.κ (boundaryVertex N.E.filling.2 (occSlot N.c o))

theorem alive_le {b : SideLengths} {w : List Step} : ∀ {i : ℕ} {c : SideLengths},
    beforeLengths b (asSequence w) i = some c → i ≤ w.length := by
  intro i
  induction i with
  | zero => exact fun _ => Nat.zero_le _
  | succ i ih =>
    intro c h
    rw [P165.before_succ] at h
    obtain ⟨d, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨a, h3, -⟩ := Option.bind_eq_some_iff.1 h2
    exact (List.getElem?_eq_some_iff.1 h3).1

/-- The mirror image of a survivor. -/
theorem exists_frontier (F : Filling) (c : SideLengths) (h : F.1 = c.perimeter) :
    ∃ F' : Disk F.1, (∀ o q : Occurrence, o.Valid c.left c.right → q.Valid c.left c.right →
      (S09.boundaryEqual F' (S09.occurrenceOffset c o) (S09.occurrenceOffset c q) ↔
        boundaryVertex F.2 (occSlot c o) = boundaryVertex F.2 (occSlot c q))) ∧
      ∀ ε : ℝ, F' ∈ S09.pinchEvent F.1 ε → F.2 ∈ S09.pinchEvent F.1 ε := by
  obtain ⟨F', h1, h2⟩ := exists_reflect F.2 (c.left + 1)
  refine ⟨F', fun o q ho hq => ?_, h2⟩
  have hp : F.1 = c.left + c.right + 2 := h
  have key : ∀ o : Occurrence, o.Valid c.left c.right → S09.occurrenceOffset c o < F.1 ∧
      boundaryVertex F.2 ((c.left + 1 + F.1 - S09.occurrenceOffset c o) % F.1) =
        boundaryVertex F.2 (occSlot c o) := by
    rintro ⟨s, m⟩ ho
    rw [bv_slot h]
    cases s <;> simp only [Occurrence.Valid, S09.occurrenceOffset, tslot, SideLengths.perimeter]
      at ho ⊢ <;> refine ⟨by omega, ?_⟩ <;>
      rw [bv_mod F.2 (Nat.mod_mod _ _)] <;> exact bv_eq _ (by omega)
  rw [h1 _ (key o ho).1 _ (key q hq).1, bd_equal, (key o ho).2, (key q hq).2]

theorem exists_code (D : Filling) : ∃ f : FillingVertex D → ℕ, Injective f := by
  have : Countable (FillingVertex D) := by
    obtain ⟨p, D⟩ := D
    cases D with
    | inl u => exact inferInstanceAs (Countable Unit)
    | inr T => exact inferInstanceAs (Countable (Quot _))
  exact exists_injective_nat _

theorem range_mono {D : Filling} {b : SideLengths} {w : List Step} {N : ℕ → Node D}
    (h : Path D b w N) {i : ℕ} : ∀ {j : ℕ}, i ≤ j → j ≤ w.length →
      Set.range (N j).κ ⊆ Set.range (N i).κ := by
  intro j hij
  induction j, hij using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ j hj ih =>
    intro hl
    obtain ⟨C, F, ι, g1, g2, g3, g4⟩ := h.step j _ (List.getElem?_eq_getElem (by omega))
    refine le_trans ?_ (ih (by omega))
    rw [g4]
    rintro _ ⟨v, rfl⟩
    exact ⟨ι v, rfl⟩

/-- The detached disk, seen from the side of the frontier. -/
def DetSpec {D : Filling} (N : Node D) (s : Side) (j : ℕ) (C' : Disk j) : Prop :=
  (∀ h k, N.c.get s - j ≤ h → h ≤ N.c.get s → N.c.get s - j ≤ k → k ≤ N.c.get s →
    (N.at ⟨s, h⟩ = N.at ⟨s, k⟩ ↔
      S09.boundaryEqual C' ((N.c.get s - h) % j) ((N.c.get s - k) % j))) ∧
  ∃ C E : Piece N.E.filling, Attach N.E.filling (.bridge s j) C E ∧
    ∀ ε : ℝ, C' ∈ S09.pinchEvent j ε → C.filling.2 ∈ S09.pinchEvent C.filling.1 ε

theorem det_exists {D : Filling} {N N' : Node D} (hN : N.Ok) {s : Side} {j : ℕ}
    (h : NStep (.bridge s j) N N') : ∃ C', DetSpec N s j C' := by
  obtain ⟨C, F, ι, h1, h2, h3, h4⟩ := h
  obtain ⟨C', a1, a2⟩ := h3.detach s j rfl
  refine ⟨C', fun h k b1 b2 b3 b4 => ?_, C, F, h2, a1⟩
  rw [← a2 h k b1 b2 b3 b4]
  exact hN.inj.eq_iff

theorem exists_readout {x : FDisk} {b : SideLengths} {w : List Step} {l : List (Piece x.1)}
    (hrun : Run x.1 (wholePiece x.1) b w l) : ∃ r : S09.OccurrenceReadout,
      r.word = asSequence w ∧ S09.IncidenceReadout b r ∧
      (∃ code : FillingVertex x.1 → ℕ, Injective code ∧ ∀ i o a, OccAt x b w i o a →
        S09.ValidOccurrence b r i o ∧ r.vertex i o = code (dartVertex x.1 a)) ∧
      (∀ i c, beforeLengths b (asSequence w) i = some c → i ≤ w.length ∧
        ∃ F, Reach x.1 (w.take i) F ∧ (r.frontier i).1 = F.1 ∧
          ∀ ε : ℝ, (r.frontier i).2 ∈ S09.pinchEvent (r.frontier i).1 ε →
            F.2 ∈ S09.pinchEvent F.1 ε) ∧
      ∀ i s j, w[i]? = some (.bridge s j) → ∃ C' : Disk j,
        (r.finiteRecord (i + 1)).payload i = some ⟨j, C'⟩ ∧ ∃ F, Reach x.1 (w.take i) F ∧
          ∃ C E : Piece F, Attach F (.bridge s j) C E ∧
            ∀ ε : ℝ, C' ∈ S09.pinchEvent j ε → C.filling.2 ∈ S09.pinchEvent C.filling.1 ε := by
  obtain ⟨N, hN, -⟩ := run_path hrun (run_start hrun)
  obtain ⟨code, hcode⟩ := exists_code x.1
  have hfr : ∀ i, ∃ G : Disk (N i).E.filling.1, i ≤ w.length →
      (∀ o q : Occurrence, o.Valid (N i).c.left (N i).c.right → q.Valid (N i).c.left (N i).c.right →
        (S09.boundaryEqual G (S09.occurrenceOffset (N i).c o) (S09.occurrenceOffset (N i).c q) ↔
          boundaryVertex (N i).E.filling.2 (occSlot (N i).c o) =
            boundaryVertex (N i).E.filling.2 (occSlot (N i).c q))) ∧
      ∀ ε : ℝ, G ∈ S09.pinchEvent _ ε → (N i).E.filling.2 ∈ S09.pinchEvent _ ε := by
    intro i
    by_cases hi : i ≤ w.length
    · obtain ⟨G, hG⟩ := exists_frontier (N i).E.filling (N i).c (hN.ok i hi).per
      exact ⟨G, fun _ => hG⟩
    · exact ⟨(N i).E.filling.2, fun h => absurd h hi⟩
  choose G hG using hfr
  have hdet : ∀ i, ∃ C : Filling, ∀ s j, w[i]? = some (.bridge s j) →
      ∃ C' : Disk j, C = ⟨j, C'⟩ ∧ DetSpec (N i) s j C' := by
    intro i
    by_cases h : ∃ s j, w[i]? = some (.bridge s j)
    · obtain ⟨s, j, h⟩ := h
      have hi := (List.getElem?_eq_some_iff.1 h).1
      obtain ⟨C', hC⟩ := det_exists (hN.ok i hi.le) (hN.step i _ h)
      refine ⟨⟨j, C'⟩, fun s' j' h' => ?_⟩
      rw [h] at h'
      cases h'
      exact ⟨C', rfl, hC⟩
    · exact ⟨⟨0, pointDisk⟩, fun s j h' => absurd ⟨s, j, h'⟩ h⟩
  choose C hC using hdet
  have hpay : ∀ i, (if i = i + 1 then some (⟨_, G (i + 1)⟩ : Filling) else
      if i < i + 1 then some (C i) else none) = some (C i) := fun i => by
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  have hc : ∀ {i c}, beforeLengths b (asSequence w) i = some c → i ≤ w.length ∧ (N i).c = c :=
    fun h => ⟨alive_le h, Option.some.inj ((hN.lengths _ (alive_le h)).symm.trans h)⟩
  let r : S09.OccurrenceReadout :=
    ⟨asSequence w, fun i => ⟨b, List.ofFn fun j : Fin i => (asSequence w j).getD (.face .left []),
      fun m => if m = i then some ⟨_, G i⟩ else if m < i then some (C m) else none⟩,
      fun i => ⟨_, G i⟩, fun i o => code ((N i).at o)⟩
  refine ⟨r, rfl, ⟨?_, ?_, ?_, ?_⟩, ⟨code, hcode, ?_⟩, ?_, ?_⟩
  · intro i c h
    obtain ⟨hi, rfl⟩ := hc h
    refine ⟨(hN.ok i hi).per, fun o q ho hq => ?_⟩
    refine hcode.eq_iff.trans ((hN.ok i hi).inj.eq_iff.trans ?_)
    exact ((hG i hi).1 o q ho hq).symm
  · intro i c a o h ha ho
    obtain ⟨hi, rfl⟩ := hc h
    have ha' : w[i]? = some a := ha
    have hi' := (List.getElem?_eq_some_iff.1 ha').1
    obtain ⟨C', F, ι, g1, g2, g3, g4⟩ := hN.step i a ha'
    refine ⟨fun q hq => ?_, fun hn j hij q hq => ?_⟩
    · change code ((N (i + 1)).at q) = code ((N i).at o)
      rw [g4]
      exact congrArg (fun v => code ((N i).κ v)) (g3.stay o q ho hq)
    · obtain ⟨c', h1, -⟩ := hq
      have hj := alive_le h1
      intro h2
      have h3 : (N i).at o ∈ Set.range (N (i + 1)).κ := by
        rw [← hcode h2]; exact range_mono hN (show i + 1 ≤ j from hij) hj ⟨_, rfl⟩
      rw [g4] at h3
      obtain ⟨v, hv⟩ := h3
      exact g3.gone o ho hn v ((hN.ok i hi).inj hv)
  · intro i
    exact ⟨rfl, rfl, ite_eq_left rfl⟩
  · intro i c s j D h ha hD h' k b1 b2 b3 b4
    obtain ⟨hi, rfl⟩ := hc h
    obtain ⟨C', e1, e2, -⟩ := hC i s j ha
    obtain rfl : C i = D := Option.some.inj ((hpay i).symm.trans hD)
    refine hcode.eq_iff.trans ((e2 h' k b1 b2 b3 b4).trans ?_)
    rw [e1]
  · intro i o a ho
    obtain ⟨h1, h2, h3⟩ := occAt_vertex hN ho
    exact ⟨⟨_, hN.lengths i h1, h2⟩, congrArg code h3.symm⟩
  · intro i c h
    obtain ⟨hi, rfl⟩ := hc h
    exact ⟨hi, _, path_reach hN i hi, rfl, (hG i hi).2⟩
  · intro i s j h
    have hi := (List.getElem?_eq_some_iff.1 h).1
    obtain ⟨C', e1, -, e2⟩ := hC i s j h
    exact ⟨C', (hpay i).trans (congrArg some e1), _, path_reach hN i hi.le, e2⟩

#print axioms exists_readout
end CriticalFK.P487
