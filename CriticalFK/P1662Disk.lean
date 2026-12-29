import CriticalFK.P1662Kid
import CriticalFK.P958Main

/-! P1662: the bound on one fixed disk: word times the chance of a hit in the piece. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1662
open I01 S03 S08 S48 P490 P656 P657 P659 F14 P842 P957 P959 P480

theorem dense_ae : ∀ᵐ u ∂seedsLaw, DenseSeeds u := P958.Gap4_of.mono fun _ h => h.1

/-- A piece of a chain has a fresh tape. -/
theorem piece_bound {k : ℕ} {y : ST1.Sample (ST4.size k)} {l : List (PeelEvent (ST1.representative y.1))}
    {z z' : PeelState (ST1.representative y.1)} (hz : Located z.disk) (hv : z.Valid) {u₀ : Seeds} (h₀ : Chain y u₀ z l z')
    (hn : nextPeel (y,u₀) z' = none) {E : EmbeddedDisk (ST1.representative y.1)} (hE : Piece l z' E) (B : SideData E)
    {S V : Set Seeds} (hS : ∀ u ∈ S, Chain y u z l z')
    (hV : ∀ u ∈ S, DenseSeeds u → ∀ τ : Tapes, tapeOf B (u,τ) ∈ V) :
    seedsLaw S ≤ 2 * seedsLaw {u | Chain y u z l z' ∧ nextPeel (y,u) z' = none} * seedsLaw V := by
  have h1 : seedsLaw S = (seedsLaw.prod tapesLaw) (S ×ˢ univ) := by rw [Measure.prod_prod,measure_univ,mul_one]
  have hd : ∀ᵐ p ∂seedsLaw.prod tapesLaw, DenseSeeds p.1 := Measure.quasiMeasurePreserving_fst.ae dense_ae
  rw [h1,← measure_toMeasurable V]
  refine le_trans (measure_mono_ae ?_) (chain_fresh hz hv h₀ hn hE B (measurableSet_toMeasurable _ _))
  filter_upwards [hd] with p hp hq
  exact ⟨hS p.1 hq.1,subset_toMeasurable _ _ (hV p.1 hq.1 hp p.2)⟩

variable {D : Filling}

/-- The perimeters of the children, from split and word; `τ` tells whether the survivor is a caller. -/
def persOf (b : SideLengths) (w : List Step) (τ : Bool) : List ℕ :=
  (childPerimeters b w).dropLast ++ if τ then [((runLengths b w).getD ⟨0,0⟩).perimeter] else []

/-- The event of one word and one child. -/
def Ev (J : JoinedDisk D.1 D.2) (M : ℕ) (A : Set (SideLengths × List Step)) (a : List ℕ) (ρ s : ℕ) (Z : Set ℕ) (r : ℕ → ℝ)
    (w : List Step) (i : ℕ) : Set Seeds :=
  {u | callerSteps (seeded J (put J.interior.key r u)) (start J ρ s Z) = w ∧
    ∃ d, (kids (seeded J (put J.interior.key r u)) (start J ρ s Z))[i]? = some d ∧
      (i = w.length → d.disk.filling.1 ≤ M) ∧ Hit M A (seeded J (put J.interior.key r u)) d a}

/-- Chance of a hit in the piece number `i`, as a function of its filling. -/
def chance (M : ℕ) (A : Set (SideLengths × List Step)) (a : List ℕ) (k ρ s g : ℕ) (Z : Set ℕ) (r : ℕ → ℝ)
    (w : List Step) (i : ℕ) (F : Filling) : ℝ≥0∞ :=
  if i < w.length then
    seedsLaw (VF M A a F) + seedsLaw (VS M A a 0 0 (zone (symChild (frame0 k s g) w i) Z)
      (listOf k ρ Z r (symChild (frame0 k s g) w i)) F)
  else if i = w.length ∧ ((runLengths (P800.canonicalSplit k s g) w).getD ⟨0,0⟩).perimeter ≤ M then
    ∑ c ∈ Finset.range ((runLengths (P800.canonicalSplit k s g) w).getD ⟨0,0⟩).perimeter,
      seedsLaw (VS M A a 0 c (zone (lastLabels k s g w c) (Z \ {g})) (listOf k ρ (Z \ {g}) r (lastLabels k s g w c))
        (unroot c F))
  else 0

theorem terminal_disk {J : JoinedDisk D.1 D.2} {ρ s g : ℕ} {Z : Set ℕ} {r : ℕ → ℝ} {u : Seeds} {l z} (R : Run J ρ s g Z r u l z)
    {e} (h : terminalCaller (seeded J (put J.interior.key r u)) (start J ρ s Z) = some e) : e.disk = z.disk := by
  have e1 : (((callerTrace (seeded J (put J.interior.key r u)) (start J ρ s Z)).getLast?).map (·.after.disk)).getD
      (start J ρ s Z).disk = z.disk := (last_disk R).1
  unfold terminalCaller at h
  cases ht : (start J ρ s Z).target (seeded J (put J.interior.key r u)) with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h
    simp only [bind,Option.bind,e1] at h
    split_ifs at h
    exact (congrArg FanCaller.disk (Option.some.inj h)).symm

theorem hit_word {J : JoinedDisk D.1 D.2} {M : ℕ} {A : Set (SideLengths × List Step)} {a : List ℕ} {ρ s g : ℕ} {Z : Set ℕ}
    {r : ℕ → ℝ} (hJ : Located J.interior) (hs : s < D.1) (hg : aim D.1 ρ s Z r = some g) {i : ℕ} {u : Seeds}
    (h : Hit M A (seeded J (put J.interior.key r u)) (start J ρ s Z) (i :: a)) :
    ∃ w τ, u ∈ Ev J M A a ρ s Z r w (P910.sel (persOf (P800.canonicalSplit D.1 s g) w τ) i) := by
  obtain ⟨t,l,z,-,-,ht,R⟩ := start_run (J := J) hs hg u
  obtain ⟨d,hd,hM,hh⟩ := h
  obtain ⟨q,hq⟩ := P910.caller_perimeters (x := seeded J (put J.interior.key r u)) (start J ρ s Z) (by rw [ht]; rfl)
  rw [R.split] at hq
  have hper : ∃ τ, pers (kids (seeded J (put J.interior.key r u)) (start J ρ s Z)) =
      persOf (P800.canonicalSplit D.1 s g) (callerSteps (seeded J (put J.interior.key r u)) (start J ρ s Z)) τ := by
    have h1 : pers ((callerTrace (seeded J (put J.interior.key r u)) (start J ρ s Z)).map
        (detachedCaller (seeded J (put J.interior.key r u)) (start J ρ s Z))) =
          (childPerimeters (P800.canonicalSplit D.1 s g)
            (callerSteps (seeded J (put J.interior.key r u)) (start J ρ s Z))).dropLast := by
      rw [hq,List.dropLast_concat,pers,List.map_map]
      refine List.map_congr_left fun e _ => ?_
      simp only [Function.comp_apply,P843.detached_disk]
    unfold persOf kids
    rw [pers,List.map_append,← pers,h1]
    cases hterm : terminalCaller (seeded J (put J.interior.key r u)) (start J ρ s Z) with
    | none => exact ⟨false,rfl⟩
    | some e =>
      refine ⟨true,?_⟩
      have h2 := chain_lengths R.chain
      have h3 : (state0 J s g).frame.lengths = P800.canonicalSplit D.1 s g := by
        rw [state0,frame_lengths,bd_length]
      have h4 : callerSteps (seeded J (put J.interior.key r u)) (start J ρ s Z) = l.map (·.step) := by
        rw [callerSteps,R.trace]
      have hD : 0 < D.1 := by omega
      have h5 := (chain_located R.chain hJ (state0_valid J hs (aim_spec hg hD).2.2
        (aim_spec hg hD).2.1.symm)).2.1
      change _ ++ [e.disk.filling.1] = _ ++ [_]
      rw [terminal_disk R hterm,valid_perimeter h5,h4,← h3,h2]
      rfl
  obtain ⟨τ,hτ⟩ := hper
  refine ⟨_,τ,rfl,d,hτ ▸ hd,fun h => hM ?_,hh⟩
  rw [hτ,h]; simp [callerSteps]

theorem seqOf_append (l : List Filling) (F : Filling) (i : ℕ) (h : i ≤ l.length) :
    seqOf (l ++ [F]) i = (l[i]?).getD F := by
  unfold seqOf
  rcases Nat.lt_or_eq_of_le h with h | rfl
  · rw [List.getElem?_append_left h,List.getElem?_eq_getElem h]; rfl
  · simp

/-- **One disk, one word, one child.** -/
theorem disk_bound {J : JoinedDisk D.1 D.2} (hJD : joinedDisk D.2 = some J) (hJ : Located J.interior) (M : ℕ)
    (A : Set (SideLengths × List Step)) (a : List ℕ) {ρ s g : ℕ} {Z : Set ℕ} {r : ℕ → ℝ} (hr : DenseList r)
    (hs : s < D.1) (hg : aim D.1 ρ s Z r = some g) (w : List Step) (i : ℕ) :
    seedsLaw (Ev J M A a ρ s Z r w i) ≤ 2 * (seedsLaw {u | (P800.routeReadout D s g u).1 = w} *
      chance M A a D.1 ρ s g Z r w i (pieceOf (P800.rerootF D s) (P800.canonicalSplit D.1 s g) w i)) := by
  have hD : 0 < D.1 := by omega
  obtain ⟨-,hgs,hgk⟩ := aim_spec hg hD
  have hv0 : (state0 J s g).Valid := state0_valid J hs hgk hgs.symm
  by_cases hS : ∃ u₀, u₀ ∈ Ev J M A a ρ s Z r w i
  swap
  · have : Ev J M A a ρ s Z r w i = ∅ := eq_empty_of_forall_notMem (not_exists.1 hS)
    rw [this,measure_empty]; exact zero_le
  obtain ⟨u₀,hw₀,d₀,hd₀,hM₀,hh₀⟩ := hS
  obtain ⟨t,l,z,ht,-,htar₀,R₀⟩ := start_run (J := J) hs hg u₀
  have hlw : l.map (·.step) = w := by rw [← hw₀,callerSteps,R₀.trace]
  have hlen : l.length = w.length := by rw [← hlw,List.length_map]
  have hrun : ∀ u ∈ Ev J M A a ρ s Z r w i, Run J ρ s g Z r u l z := by
    rintro u ⟨hw,-⟩
    obtain ⟨-,l',z',-,-,-,R⟩ := start_run (J := J) hs hg u
    obtain ⟨rfl,rfl⟩ := chain_unique R₀.chain R.chain hJ hv0 (by rw [hlw,← hw,callerSteps,R.trace])
    exact R
  have hevent : seedsLaw {u | Chain J.sample u (state0 J s g) l z ∧ nextPeel (J.sample,u) z = none} ≤
      seedsLaw {u | (P800.routeReadout D s g u).1 = w} := by
    refine measure_mono fun u hu => ?_
    have h := trace_of_chain hu.1 hu.2 (6 * (J.index + 1) + 1) (P952.start_fuel J)
    simp only [mem_ofPred_eq,P800.routeReadout,hJD]
    rw [← hlw]
    exact congrArg (List.map (·.step)) h
  obtain ⟨-,hzv,hloc⟩ := chain_located R₀.chain hJ hv0
  have hzl := (chain_located R₀.chain hJ hv0).1
  obtain ⟨rr,hrr⟩ := P651.reroot_spec D.2 s
  have hroot : Rooted (state0 J s g) (P800.rerootF D s) rr := by
    refine ⟨⟨s,hrr⟩,?_⟩
    have hs' : s < J.interior.boundary.length := by rwa [bd_length]
    change (atRoot J.interior (P800.rerootF D s) rr).boundary[0]? = some (frameAt J.interior.boundary s g).active
    rw [atRoot_boundary (E := P800.rerootF D s) (r := rr) J.interior hrr,List.getElem?_rotate (by omega),Nat.zero_add,
      Nat.mod_eq_of_lt hs',frameAt_active _ hs',List.getElem?_eq_getElem hs']
    rfl
  obtain ⟨F,r',hF,hfr⟩ := chain_frun R₀.chain hJ hv0 hroot
  have hb : (state0 J s g).frame.lengths = P800.canonicalSplit D.1 s g := by rw [state0,frame_lengths,bd_length]
  have hrl := chain_lengths R₀.chain
  rw [hb,hlw] at hfr hrl
  have hki : i ≤ l.length := by
    have h1 := (List.getElem?_eq_some_iff.1 hd₀).1
    unfold kids at h1
    rw [R₀.trace,List.length_append,List.length_map] at h1
    have h2 : ((terminalCaller (seeded J (put J.interior.key r u₀)) (start J ρ s Z)).toList).length ≤ 1 := by
      cases terminalCaller (seeded J (put J.interior.key r u₀)) (start J ρ s Z) <;> simp
    omega
  rw [pieceOf_eq hfr,seqOf_append _ _ _ (by simpa),← mul_assoc]
  rcases Nat.lt_or_eq_of_le hki with hi | rfl
  · -- a detached disk
    have hi' : l[i]? = some l[i] := List.getElem?_eq_getElem hi
    have hev : l[i] ∈ callerTrace (seeded J (put J.interior.key r u₀)) (start J ρ s Z) := by
      rw [R₀.trace]; exact List.getElem_mem hi
    have hp : 0 < l[i].child.filling.1 := by
      have hk := hd₀
      unfold kids at hk
      rw [R₀.trace,List.getElem?_append_left (by simpa),List.getElem?_map,hi'] at hk
      obtain rfl := Option.some.inj hk
      have h := hit_perimeter (detached_valid hev) hh₀
      rwa [P843.detached_disk] at h
    obtain ⟨B,hB⟩ := P804.located_cap (hloc _ (List.getElem_mem hi)) (trace_child_injective _ hev) hp
    refine (piece_bound hJ hv0 R₀.chain R₀.stop (.inl ⟨_,List.getElem_mem hi,rfl⟩) B (V := VF M A a l[i].child.filling ∪
      VS M A a 0 0 (zone (symChild (frame0 D.1 s g) w i) Z) (listOf D.1 ρ Z r (symChild (frame0 D.1 s g) w i))
        l[i].child.filling) (fun u hu => (hrun u hu).chain) ?_).trans ?_
    · rintro u hu hdu τ
      obtain ⟨-,d,hd,-,hh⟩ := id hu
      have h := cover_detached (hrun u hu) hs hr hdu hi' hd hh B hB τ
      rwa [hlw] at h
    · rw [List.getElem?_map,hi']
      gcongr
      rw [chance,ite_eq_left (by omega)]
      exact measure_union_le _ _
  · -- the survivor
    have hp : 0 < z.disk.filling.1 := by rw [valid_perimeter hzv]; simp [SideLengths.perimeter]
    obtain ⟨B,hB⟩ := P804.located_cap hzl hzv.1 hp
    obtain ⟨hc,-⟩ := rim_back hzv
    set c := z.disk.boundary.idxOf z.frame.active with hcdef
    have hper : ((runLengths (P800.canonicalSplit D.1 s g) w).getD ⟨0,0⟩).perimeter = z.disk.filling.1 := by
      rw [hrl,valid_perimeter hzv]; rfl
    have hun : unroot c F = z.disk.filling := by
      obtain ⟨⟨j,hj⟩,h0⟩ := hF
      rw [atRoot_boundary _ hj,List.getElem?_rotate (by rw [boundary_length]; exact hp),Nat.zero_add] at h0
      obtain ⟨h2,h3⟩ := List.getElem?_eq_some_iff.1 h0
      have h4 : c = j % z.disk.filling.1 := by
        rw [hcdef,← h3,(boundary_nodup _ hzv.1).idxOf_getElem,boundary_length]
      refine unroot_eq ⟨r',hj.1,hj.2.1,hj.2.2.1,hj.2.2.2.1,fun m hm => ?_⟩
      rw [hj.2.2.2.2 m hm,h4,Nat.add_mod_mod]
    have hM : z.disk.filling.1 ≤ M := by
      have h := hM₀ hlen
      have hk := hd₀
      unfold kids at hk
      rw [R₀.trace,List.getElem?_append_right (by simp),List.length_map,Nat.sub_self] at hk
      cases h1 : terminalCaller (seeded J (put J.interior.key r u₀)) (start J ρ s Z) with
      | none => rw [h1] at hk; simp at hk
      | some e =>
        rw [h1] at hk
        obtain rfl : e = d₀ := by simpa using hk
        rwa [terminal_disk R₀ h1] at h
    refine (piece_bound hJ hv0 R₀.chain R₀.stop (.inr rfl) B (V := VS M A a 0 c
      (zone (lastLabels D.1 s g w c) (Z \ {g})) (listOf D.1 ρ (Z \ {g}) r (lastLabels D.1 s g w c)) z.disk.filling)
      (fun u hu => (hrun u hu).chain) ?_).trans ?_
    · rintro u hu hdu τ
      obtain ⟨-,d,hd,-,hh⟩ := id hu
      obtain ⟨t',l',z',ht',-,htar,-⟩ := start_run (J := J) hs hg u
      have h := cover_last (hrun u hu) hs hgk hr hdu ht' htar hd hh B hB hzv τ
      rwa [hlw] at h
    · gcongr
      rw [chance,ite_eq_right (by omega),hper,ite_eq_left ⟨hlen,hM⟩,List.getElem?_eq_none (by simp),Option.getD_none]
      refine le_trans (by rw [hun]) (Finset.single_le_sum (f := fun c => seedsLaw (VS M A a 0 c
        (zone (lastLabels D.1 s g w c) (Z \ {g})) (listOf D.1 ρ (Z \ {g}) r (lastLabels D.1 s g w c)) (unroot c F)))
        (fun _ _ => zero_le) (Finset.mem_range.2 hc))

end CriticalFK.P1662
