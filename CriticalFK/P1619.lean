import CriticalFK.P1619Block
import CriticalFK.K20Tapes

/-! P1619: `P1158.Gap8`. What the blocks read does not change when the disk D is replaced. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1619
open I01 P594 S03 P656 P1158 P1616

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop}

theorem joined_same {F F' : S08.Filling} (e : F' = F) : (joinedDisk F.2 = none ∧ joinedDisk F'.2 = none) ∨
    ∃ J J', joinedDisk F.2 = some J ∧ joinedDisk F'.2 = some J' ∧ HEq J' J := by
  subst e
  cases h : joinedDisk F'.2 with
  | none => exact .inl ⟨rfl, rfl⟩
  | some J => exact .inr ⟨J, J, rfl, rfl, HEq.rfl⟩

section scene
variable {c : FiniteChartCode} {P : ℝ} {l : S12.Address} {m : MosaicMarks} (S : Scene c P l m x x' D D' ρ)
include S

theorem Same.filling {E : ED x} {E' : ED x'} (h : Same D D' ρ E E') : E'.filling = E.filling :=
  (P1615.lift_apart S.out h.lift h.apart).choose.symm

theorem Scene.word {b : Fin c.blocks} {s : ℕ} (hs : s ∈ (compiledLayout c b).sweeps) :
    actualSweep x' P c.key.requests m s = actualSweep x P c.key.requests m s := by
  obtain ⟨φ, hφ⟩ := S.out.names
  unfold actualSweep
  rcases rel_cases (sweep_lift (S.pieces hφ) s) with ⟨h1, h2⟩ | ⟨p, p', h1, h2, h⟩ <;> rw [h1, h2]
  · rfl
  · refine (P659.forall₂_map_eq (P659.forall₂_members h.1.events) _ _ ?_).symm
    rintro e e' ⟨he, -, hl⟩
    have hf := (P1615.lift_apart S.out hl.child (S.sweep_apart hs h1 he)).choose
    unfold eventDecoration
    rw [hl.step, hf]

theorem Scene.runs (j : ℕ) : actualChunkRuns x' P c.key.requests m j = actualChunkRuns x P c.key.requests m j := by
  obtain ⟨φ, hφ⟩ := S.out.names
  unfold actualChunkRuns
  rcases rel_cases (chunk_lift (S.pieces hφ) j) with ⟨h1, h2⟩ | ⟨p, p', h1, h2, h⟩ <;> rw [h1, h2]
  exact runs_eq h.1 h.2

theorem Scene.raw (b : Fin c.blocks) : actualReferenceRaw c b x' P m = actualReferenceRaw c b x P m := by
  obtain ⟨φ, hφ⟩ := S.out.names
  let F : (Fin (compiledLayout c b).sweeps.length → List (S08.RawMove × StepDecoration)) →
      (Fin (compiledLayout c b).chunks.length → ℕ) → (Fin (compiledLayout c b).chunks.length → List ℕ) →
      ReferenceRaw (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length :=
    fun W n r => (⟨fun i => (W i).length,fun i k => (W i)[k]⟩,⟨n,r⟩)
  have h1 : (fun i : Fin (compiledLayout c b).sweeps.length => actualSweep x' P c.key.requests m (compiledLayout c b).sweeps[i]) =
      fun i => actualSweep x P c.key.requests m (compiledLayout c b).sweeps[i] :=
    funext fun i => S.word (List.getElem_mem _)
  have h2 : (fun i : Fin (compiledLayout c b).chunks.length => ((pieceWithChunk (finiteMosaicPieces x' P c.key.requests m)
        (compiledLayout c b).chunks[i].val).map (·.outerCount)).getD 0) =
      fun i => ((pieceWithChunk (finiteMosaicPieces x P c.key.requests m)
        (compiledLayout c b).chunks[i].val).map (·.outerCount)).getD 0 :=
    funext fun i => by
      rw [rel_map_eq (chunk_lift (S.pieces hφ) _) (·.outerCount) (·.outerCount) fun _ _ h => outer_eq h.1]
  have h3 : (fun i : Fin (compiledLayout c b).chunks.length => actualChunkRuns x' P c.key.requests m (compiledLayout c b).chunks[i].val) =
      fun i => actualChunkRuns x P c.key.requests m (compiledLayout c b).chunks[i].val := funext fun i => S.runs _
  change F _ _ _ = F _ _ _
  rw [h1, h2, h3]

theorem Scene.atom (b : Fin c.blocks) : actualBlockAtom c b x' P m = actualBlockAtom c b x P m := by
  refine Prod.ext (Prod.ext (S.raw b) ?_) (funext fun i => ?_)
  · change (compiledProgram c).eval _ _ b = (compiledProgram c).eval _ _ b
    rw [S.coordinates]
  · have h := (S.terminal (b := b) (List.getElem_mem (l := (compiledLayout c b).terminals) i.isLt)).1
    have key : ∀ {y : PalmSample} (o : Option (MosaicPiece y)),
        o.bind (·.terminalDisk) = (o.bind (·.terminalCell)).map (·.filling) := by
      intro y o; cases o <;> rfl
    change ((_ : Option (MosaicPiece x')).bind (·.terminalDisk)).getD _ = ((_ : Option (MosaicPiece x)).bind (·.terminalDisk)).getD _
    rw [key, key]
    exact congrArg (fun o : Option S08.Filling => o.getD ⟨0,pointDisk⟩) (rel_map_eq h _ _ fun _ _ h => Same.filling S h)

/-- The disks of a block correspond. -/
theorem Scene.block_disk (b : Fin c.blocks) (i : ℕ) :
    Option.Rel (Same D D' ρ) (actualBlockDisk c b x P m i) (actualBlockDisk c b x' P m i) := by
  unfold actualBlockDisk
  rw [S.atom b]
  split_ifs
  · exact .none
  dsimp only [bind]
  generalize blockDiskAt (actualBlockAtom c b x P m) i = d
  split_ifs
  · cases h : (compiledLayout c b).sweeps[d.2.2.1]? with
    | none => exact .none
    | some s => exact (S.sweep_entry (List.mem_of_getElem? h) d.2.2.2).1
  · cases h : (compiledLayout c b).terminals[d.2.2.1]? with
    | none => exact .none
    | some t => exact (S.terminal (List.mem_of_getElem? h)).1

theorem Scene.plain_seeds (b : Fin c.blocks) : P2243.plainSeeds c b x' P m = P2243.plainSeeds c b x P m := by
  funext i
  have aug : (fun k : SeedKey => augmentationSeed x'.2.1.2
      [Encodable.encode c,b.val,i,k.1.val,Encodable.encode k.2.1] k.2.2) = fun k => augmentationSeed x.2.1.2
      [Encodable.encode c,b.val,i,k.1.val,Encodable.encode k.2.1] k.2.2 :=
    funext fun k => (S.tape.fixed _ (by simp) _).symm
  unfold P2243.plainSeeds
  rcases rel_cases (S.block_disk b i) with ⟨h1, h2⟩ | ⟨E, E', h1, h2, h⟩ <;> rw [h1, h2]
  · exact aug
  · dsimp only
    rcases joined_same (Same.filling S h) with ⟨h3, h4⟩ | ⟨J, J', h3, h4, h5⟩ <;> rw [h3, h4]
    · exact aug
    · exact seeds_lift S.out S.tape h.lift h.apart h.loc h.loc' h.inj h.inj' J J' h5 h3

/-- The tapes agree: atoms and the head of the central ring do. -/
theorem Scene.block_seeds (b : Fin c.blocks) : actualBlockSeeds c b x' P m = actualBlockSeeds c b x P m :=
  K20.seeds_congr (S.atom b) S.ring_head.2 (S.plain_seeds b)

/-- The entries of a block and their signs correspond. -/
theorem Scene.block_entry (b : Fin c.blocks) (i : ℕ) :
    Option.Rel (Entry D D' ρ) (blockEntry c b x P m i) (blockEntry c b x' P m i) := by
  unfold blockEntry
  rw [S.atom b]
  split_ifs
  · exact .none
  dsimp only [bind]
  generalize blockDiskAt (actualBlockAtom c b x P m) i = d
  split_ifs
  · cases h : (compiledLayout c b).sweeps[d.2.2.1]? with
    | none => exact .none
    | some s => exact (S.sweep_entry (List.mem_of_getElem? h) d.2.2.2).2
  · cases h : (compiledLayout c b).terminals[d.2.2.1]? with
    | none => exact .none
    | some t => exact (S.terminal (List.mem_of_getElem? h)).2.1

theorem Scene.block_sign (b : Fin c.blocks) (i : ℕ) : cutSign c x' P m (some b) i = cutSign c x P m (some b) i := by
  unfold cutSign
  dsimp only
  rw [S.atom b]
  split_ifs
  · rfl
  · rfl
  · dsimp only [bind]
    cases h : (compiledLayout c b).terminals[(blockDiskAt (actualBlockAtom c b x P m) i).2.2.1]? with
    | none => rfl
    | some t => exact (S.terminal (List.mem_of_getElem? h)).2.2

theorem Scene.local (r : ∀ b, LocalReading c b) : rawLocal c P r (x',m) = rawLocal c P r (x,m) := by
  refine Prod.ext (Prod.ext S.scales (Prod.ext ?_ ?_)) ?_
  · funext b i
    change signedMode (cutSign c x' P m (some b) i) (((blockEntry c b x' P m i).map (callerMode x'.2.1)).getD freshMode) =
      signedMode (cutSign c x P m (some b) i) (((blockEntry c b x P m i).map (callerMode x.2.1)).getD freshMode)
    rw [S.block_sign, rel_map_eq (S.block_entry b i) _ _ fun _ _ h => mode_eq S.out S.tape h.1 h.2]
  · funext b i
    change ((blockEntry c b x' P m i).map (fun d => callerTree x'.2.1 d P (pairAreaUnit P))).getD S12.emptyPrimary =
      ((blockEntry c b x P m i).map (fun d => callerTree x.2.1 d P (pairAreaUnit P))).getD S12.emptyPrimary
    rw [rel_map_eq (S.block_entry b i) _ _ fun _ _ h => tree_eq S.out S.tape h.1 h.2 P (pairAreaUnit P)]
  · funext b
    change blockPayload (actualBlockAtom c b x' P m) (actualBlockSeeds c b x' P m) P (r b) =
      blockPayload (actualBlockAtom c b x P m) (actualBlockSeeds c b x P m) P (r b)
    rw [S.atom, S.block_seeds]

end scene

theorem Gap8_of : CriticalFK.P1158.Gap8 :=
  fun _ _ _ _ r _ _ _ _ _ _ _ h ht hd hf hm hm' => Scene.local ⟨h, ht, hd, hf, hm.1.2, hm'.1.2, hm.2, hm'.2⟩ r

end CriticalFK.P1619

#print axioms CriticalFK.P1619.Gap8_of
