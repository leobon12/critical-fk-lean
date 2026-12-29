import CriticalFK.P1641Plan
import CriticalFK.P1653Read

/-! P1670: the primitive observations of the rebuilt extraction are Cauchy (`P1641.Gap4`). The placed cell of the piece
number i is the image of a set which depends on a countable reading of (map, marks) only (`P1653.pieceCode`), so its places
are Borel in (record, marks); validity of all pieces is Borel in (map, marks) (`P1653.allValid_measurable`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1670
open I01 P557 P1641 P564

/-- The placed cell of the piece number i; empty if there is none. -/
def obs {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (h i j : ℕ) (ω : Ω) (m : MosaicMarks) : Set ST1.Sphere :=
  (((finiteMosaicPieces (p.finite j ω) (p.scale j) h m)[i]?).map (fun q => p.placement ω j '' q.cell)).getD ∅

/-- Flag and piece on a map of the class c, with the standard tape. -/
abbrev Piece (c : Cls) : Type := Σ t : ST1.Flag (ST4.size c.1), Option (MosaicPiece (tapeAt c.2 t (P1653.baseTape c.2)))

def pieceOf (d : P1653.PieceCode) : Σ c : Cls, Piece c := ⟨⟨d.1,d.2.1⟩,d.2.2⟩

def pieceSet (v : Σ c : Cls, Piece c) : Set (ST1.FlagSphere v.1.map.1.val) :=
  (v.2.2.map fun q => q.cell).getD ∅

theorem obs_eq (P : ℕ → ℝ) (ν : Measure Rec) (h i j : ℕ) (e : Rec) (m : MosaicMarks) :
    obs (copy P ν).primary h i j e m =
      move (pieceOf (P1653.pieceCode (P j) h i (e.1 j).1 m)).1 (e.1 j) ''
        pieceSet (pieceOf (P1653.pieceCode (P j) h i (e.1 j).1 m)) := by
  have h1 : move (cls (e.1 j).1) (e.1 j) = place (e.1 j) := funext (move_cls _)
  change _ = move (cls (e.1 j).1) (e.1 j) '' _
  rw [h1]
  change (((finiteMosaicPieces (e.1 j).1 (P j) h m)[i]?).map (fun q => place (e.1 j) '' q.cell)).getD ∅ =
    place (e.1 j) '' ((((finiteMosaicPieces (e.1 j).1 (P j) h m)[i]?).map
      (conv (M := (e.1 j).1.2.1.1.1) (t := (e.1 j).1.2.2) ((e.1 j).1.2.1.1.2,(e.1 j).1.2.1.2) (P1653.baseTape _))).map
        fun q => q.cell).getD ∅
  cases (finiteMosaicPieces (e.1 j).1 (P j) h m)[i]? with
  | none => exact (image_empty _).symm
  | some q =>
    exact congrArg (place (e.1 j) '' ·) (P1115.cell_conv (M := (e.1 j).1.2.1.1.1) (t := (e.1 j).1.2.2)
      (u := ((e.1 j).1.2.1.1.2,(e.1 j).1.2.1.2)) (v := P1653.baseTape _) q).symm

theorem obs_places (P : ℕ → ℝ) (ν : Measure Rec) (h i j : ℕ) :
    Measurable fun z : Rec × MosaicMarks => P591.placesOf (obs (copy P ν).primary h i j z.1 z.2) := by
  refine measurable_pi_iff.2 fun l => ?_
  simp only [obs_eq, P591.placesOf]
  have hd : Measurable fun z : Rec × MosaicMarks => P1653.pieceCode (P j) h i (z.1.1 j).1 z.2 :=
    (P1653.pieceCode_measurable (P j) h i).comp (((finite_measurable j).comp measurable_fst).prodMk measurable_snd)
  exact (measurable_of_countable fun p : Prop => decide p).comp
    (meets_measurable (F := fun z : Rec × MosaicMarks => pieceOf (P1653.pieceCode (P j) h i (z.1.1 j).1 z.2))
      (fun v => hd (t := pieceOf ⁻¹' {v}) trivial) ((stage_measurable j).comp measurable_fst) pieceSet (P591.ballUnion_open l))

theorem obs_record {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (h i j : ℕ) (ω : Ω) (m : MosaicMarks) :
    obs (rebuilt x).primary h i j (record x ω) m = obs x.primary h i j ω m := by
  change (((finiteMosaicPieces (x.primary.finite j ω) (x.primary.scale j) h m)[i]?).map
    (fun q => place (stageOf x j ω) '' q.cell)).getD ∅ = _
  rw [place_stageOf]; rfl

/-- The clause for one mark, read from the places. -/
def Clause (P : ℕ → ℝ) (ν : Measure Rec) (h : ℕ) (e : Rec) (m : MosaicMarks) : Prop :=
  (∀ᶠ j in atTop, P1653.AllValid (P j) h (e.1 j).1 m) → ∀ i, i < (mosaicRequests h).length → ∀ n : ℕ, ∃ N : ℕ,
    ∀ j, N ≤ j → ∀ k, N ≤ k →
      NearB (1 / ((n : ℝ) + 1)) (P591.placesOf (obs (copy P ν).primary h i j e m)) (P591.placesOf (obs (copy P ν).primary h i k e m)) ∧
      NearB (1 / ((n : ℝ) + 1)) (P591.placesOf (obs (copy P ν).primary h i k e m)) (P591.placesOf (obs (copy P ν).primary h i j e m))

theorem clause_measurable (P : ℕ → ℝ) (ν : Measure Rec) (h : ℕ) :
    Measurable fun z : Rec × MosaicMarks => Clause P ν h z.1 z.2 := by
  refine (eventually_measurable fun j => (P1653.allValid_measurable (P j) h).comp
    (((finite_measurable j).comp measurable_fst).prodMk measurable_snd)).imp ?_
  refine Measurable.forall fun i => measurable_const.imp (Measurable.forall fun n => Measurable.exists fun N =>
    Measurable.forall fun j => measurable_const.imp (Measurable.forall fun k => measurable_const.imp ?_))
  exact (nearB_measurable _ (obs_places P ν h i j) (obs_places P ν h i k)).and
    (nearB_measurable _ (obs_places P ν h i k) (obs_places P ν h i j))

theorem ae_clause_measurable (P : ℕ → ℝ) (ν : Measure Rec) (h : ℕ) :
    Measurable fun e : Rec => ∀ᵐ m ∂mosaicMarkLaw, Clause P ν h e m := by
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hS : MeasurableSet {z : Rec × MosaicMarks | ¬ Clause P ν h z.1 z.2} :=
    (measurableSet_setOfPred.2 (clause_measurable P ν h)).compl
  exact measurableSet_setOfPred.1 (measurable_measure_prodMk_left (ν := mosaicMarkLaw) hS (measurableSet_singleton 0))

/-- **Gap 4 of the plan of P1641.** -/
theorem Gap4_of : CriticalFK.P1641.Gap4 := by
  intro Ω _ x hx h
  have key : ∀ᵐ e ∂lawOf x, ∀ᵐ m ∂mosaicMarkLaw, Clause x.primary.scale (lawOf x) h e m := by
    refine ae_rebuilt' hx (ae_clause_measurable _ _ h) ?_
    filter_upwards [hx.1.1.1.2.2.2.2.2.2.2.2.2.2.2 h] with ω hω
    filter_upwards [hω] with m hm hv i hi n
    obtain ⟨N,hN⟩ := hm hv i hi _ (Nat.one_div_pos_of_nat (n := n))
    refine ⟨N,fun j hj k hk => ?_⟩
    have h1 := hN j hj k hk
    have e1 (l : ℕ) : obs (copy x.primary.scale (lawOf x)).primary h i l (record x ω) m = obs x.primary h i l ω m :=
      obs_record x h i l ω m
    rw [e1, e1]
    refine ⟨nearB_of h1.1,nearB_of fun w hw => ?_⟩
    obtain ⟨z,hz,hd⟩ := h1.2 w hw
    exact ⟨z,hz,by rwa [dist_comm]⟩
  change ∀ᵐ e ∂lawOf x, _
  filter_upwards [key] with e he
  filter_upwards [he] with m hm hv i hi ε hε
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨N,hN⟩ := hm hv i hi n
  refine ⟨N,fun j hj k hk => ⟨near_of hn (hN j hj k hk).1,fun w hw => ?_⟩⟩
  obtain ⟨z,hz,hd⟩ := near_of hn (hN j hj k hk).2 w hw
  exact ⟨z,hz,by rwa [dist_comm]⟩

end CriticalFK.P1670
