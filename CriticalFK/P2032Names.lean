import CriticalFK.P2032Twin
import CriticalFK.P1997Final
import CriticalFK.P557Family

/-! P2032: **names of a common chart** (`P2032.Gap7`, the repaired text of `P1899.Gap7`; `P2032` gives it under the old name). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2032
open S15 I01 P701 P557 P598 P1996 P1997 P1899
open P1602 hiding Full SliceAlike SharedSlices PooledShells

/-- What is known of one surface at almost every point: the entries of every chart are read from spots, and the spot of a terminal belongs to every address which its request follows. -/
theorem known_spots (hi : FieldInputMeasurable) (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (h02 : CriticalFK.S02.T1_1) (h08 : CriticalFK.S08.P5_9)
    {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {T : CostUnits} {F : LocalReaders} {L : BlockLimits Ω} (hx : IsSurfaceBlocks κ x T F L) :
    ∀ᵐ p ∂ptLaw x, P2111.Ok x (ptChart p).1 ∧ Function.Injective (surfaceInput x (ptChart p).1).2.1.1.1.2 ∧ Tidy (surfaceInput x (ptChart p).1) ∧
      ∀ c, c.Separable → Charted x c (ptChart p) → ∀ b, Grouped c b ∧ ∃ l, ReadNames x c b (ptChart p) (L.cut c (ptChart p)) l ∧
        ∀ k, kindAt c b k = some 6 → ∃ r ∈ mosaicRequests c.key.requests, ∀ a, P873.Follows x.primary (ptChart p).1 r.address a → a = (l k).1 := by
  have imp {S : FiniteChartCode → Ω × MosaicMarks → Prop} (h : ∀ c, c.Separable → ∀ᵐ z ∂allChartMeasure x.primary c, S c z) : ∀ c, ∀ᵐ z ∂allChartMeasure x.primary c, c.Separable → S c z :=
    fun c => by
      by_cases hc : c.Separable
      · exact (h c hc).mono fun z hz _ => hz
      · exact .of_forall fun z h => absurd h hc
  filter_upwards [sample_pt hi hx.1 (P2111.ok_ae hT hF h02 h08 hx.1), sample_pt hi hx.1 (P703.surface_marks hx.1), sample_pt hi hx.1 (P2078.Gap1_of hT hF κ Ω x hx.1),
    charts_pt hi hx (placed_ae hT hF hx.1), charts_pt hi hx (imp fun c hc => ready_ae hT hF hx hc), sample_pt hi hx.1 (TidyAe_of hT hF κ Ω x hx.1)] with p a1 a2 a3 a4 a5 a7
  refine ⟨a1, a2, a7, fun c hs hc b => ⟨?_, ?_⟩⟩
  · obtain ⟨n, hn⟩ := mem_iUnion.1 hc
    obtain ⟨j, hj⟩ := Eventually.exists hn
    exact grouped_of hj.2 b
  · obtain ⟨l, hl⟩ := a4 c hc b
    obtain ⟨N, R⟩ := a5 c hc hs
    refine ⟨l, ⟨fun k hk => ⟨(hl.at_sweep hk).1, ?_⟩, fun k hk => ⟨(hl.at_terminal hk).1.1, (hl.at_terminal hk).1.2, ?_⟩, fun i k hk => stopped_ready R hl hk, fun i h => swept_ready R hl h⟩, fun k hk => ?_⟩
    · obtain ⟨⟨_, _, g1, _⟩, g2⟩ := hl.at_sweep hk
      have g3 := (a3 _ _ _ _).1 (g2 0 1 (by norm_num))
      rw [cut_zero, cut_one g1] at g3
      rw [← limit_whole]; exact g3
    · rw [← limit_whole]; exact (a3 _ _ _ 0).2 (hl.at_terminal hk).2
    · obtain ⟨i, r, e1, e2, e3⟩ := request_of hk
      cases r with
      | terminal n s =>
        refine ⟨_, List.mem_of_getElem? e2, fun a ha => ?_⟩
        have h1 := (hl.terminal k i n s e1 e2).2.1.1
        exact P1772.same R.run ((tendsto_add_atTop_nat N).eventually ((ha.and h1).mono fun j hj => hj.1.symm.trans hj.2)).frequently
      | _ => simp [requestKind] at e3

/-- The ring around the shell lies in the image of the disk of radius 3. -/
theorem inner_disk (c : GridCode) : pt '' points (shellInner c) ⊆ shellSphere c '' (pt '' points (disk 3)) := by
  rintro _ ⟨w, hw, rfl⟩
  have hr : 0 < (ringAt c).radius := P557.radius_pos c
  have hr' : size c ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have e : shellShift c + size c * ((size c)⁻¹ * (w - shellShift c)) = w := by rw [mul_inv_cancel_left₀ hr']; ring
  refine ⟨_, ⟨(size c)⁻¹ * (w - shellShift c), ?_, rfl⟩, ?_⟩
  · show dist _ (10 : ℂ) < 3
    have h1 : (size c)⁻¹ * (w - shellShift c) - 10 = (size c)⁻¹ * (w - (ringAt c).center) := by
      have : shellShift c = (ringAt c).center - size c * 10 := rfl
      rw [this]; field_simp; ring
    rw [dist_eq_norm, h1, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, inv_mul_lt_iff₀ hr]
    have h2 : ‖w - (ringAt c).center‖ < 23/8 * (ringAt c).radius := hw.2
    linarith
  · show affineSphere _ _ (pt _) = pt w
    rw [show affineSphere (shellShift c) (size c) (pt ((size c)⁻¹ * (w - shellShift c))) = pt (shellShift c + size c * ((size c)⁻¹ * (w - shellShift c))) from rfl, e]

theorem same_of {c : GridCode} {i : ℕ} {v v' : SurfaceInput} (h : InnerAlike c i v v') {d : S12.Address} (hd : core .marks v d ⊆ pt '' points (shellInner c)) :
    Same (ratio i) (shellShift c) (size c) v v' d := fun b => by
  have ha : size c ≠ 0 := Complex.ofReal_ne_zero.2 (P557.radius_pos c).ne'
  obtain ⟨h1, h2⟩ := h d (hd.trans (inner_disk c)) b
  refine ⟨?_, h2⟩
  rw [show core .marks v (below' d b) = affineSphere (shellShift c) (size c) '' core .marks v' (below' d b) from h1, preimage_image_eq _ (by rw [← P1991.move_coe ha]; exact (P1991.move _ _ ha).injective)]

/-- **Names of a common chart**, for charts below the number of the link. -/
theorem names_below (hi : CriticalFK.I01.FieldInputMeasurable) (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (h02 : CriticalFK.S02.T1_1) (h08 : CriticalFK.S08.P5_9) :
    CriticalFK.P2032.Gap7 := by
  intro Ω Ω' _ _ _ _ x y T T' F F' L N hx hy _ _ _ c i _ _ _ m Λ hΛ hl
  filter_upwards [hl, hΛ.fst_ae (known_spots hi hT hF h02 h08 hx), hΛ.snd_ae (known_spots hi hT hF h02 h08 hy)] with q a1 ⟨O, hd, tx, a2⟩ ⟨O', _, ty, a3⟩ e hc hB
  obtain ⟨-, l, hX, hA⟩ := a2 e.1 hc.1.1.1 (mem_iUnion.2 hc.1.1.2.1) e.2
  obtain ⟨-, l', hY, -⟩ := a3 e.1 hc.2.1.1.1 (mem_iUnion.2 hc.2.1.1.2.1) e.2
  have ht : 0 < ratio i := by positivity
  have ha : size c ≠ 0 := Complex.ofReal_ne_zero.2 (P557.radius_pos c).ne'
  have hin := (inside_of hc.1.2.2).1
  have hw := hc.2.2 e.2
  suffices H : ∀ n, normalMode ((L.cut e.1 (ptChart q.1)).2.1 (some e.2) n) = normalMode ((N.cut e.1 (ptChart q.2)).2.1 (some e.2) n) ∧
      ∀ r, named (normalTree ((L.cut e.1 (ptChart q.1)).2.1 (some e.2) n) ((L.cut e.1 (ptChart q.1)).2.2 (some e.2) n) r) =
        named (normalTree ((N.cut e.1 (ptChart q.2)).2.1 (some e.2) n) ((N.cut e.1 (ptChart q.2)).2.2 (some e.2) n) r) from
    ⟨funext fun n => (H n).1.symm, fun n r => ((H n).2 r).symm⟩
  intro n
  cases hn : terminalAt e.1 e.2 n with
  | some k =>
    obtain ⟨hk, h1⟩ := hX.stopped n k hn
    obtain ⟨-, h2⟩ := hY.stopped n k hn
    obtain ⟨r1, r2, r3⟩ := hX.terminal k hk
    obtain ⟨r4, r5, r6⟩ := hY.terminal k hk
    obtain ⟨r, hr, hr'⟩ := hA k hk
    obtain ⟨b, hb, hf⟩ := hB r hr
    have hb' := hr' b hf
    have E := end_pair O O' ht ha hd r1 r4 (fun d ⟨j, κ, τ, g1, g2, g3⟩ => same_of a1.inner (by
        rw [g1]
        refine Subset.trans ?_ (r3 ▸ hin k)
        exact (subset_biUnion_of_mem (u := fun i => core .marks (surfaceInput x (ptChart q.1).1) (kid (l k).1 i)) (show j ∈ {i | ∃ k_1 τ, BornAt _ _ i k_1 τ ∧ _ < τ} from ⟨κ, τ, g2, g3⟩)).trans subset_closure))
      (by rw [← hb']; exact (a1.first b hb).2.1) (by rw [← r3, ← r6]; exact hw k)
    exact stopped_same (tx.seen ht ha hd) ty E (down_rest ht r1) (h1.seen ht ha hd) h2
  | none =>
    have h1 : (compiledLayout e.1 e.2).terminals.length ≤ n := List.getElem?_eq_none_iff.1 (Option.map_eq_none_iff.1 hn)
    have s1 := hX.swept n h1
    have s2 := hY.swept n h1
    have nodes : ∀ d ∈ ⋃ k ∈ {k | kindAt e.1 e.2 k = some 1}, kidsIn (surfaceInput x (ptChart q.1).1) (l k), ∃ p, nodeAt (surfaceInput x (ptChart q.1).1) d = some p := fun d h => by
      obtain ⟨k, -, h⟩ := mem_iUnion₂.1 h; exact kids_in d h
    refine swept_same (v := seenBy (ratio i) (shellShift c) (size c) (surfaceInput x (ptChart q.1).1)) (R := fun _ _ => True) (Paired.iUnion fun k hk => ?_) ?_ (s1.seen ht ha hd nodes) s2
    · obtain ⟨r1, r2⟩ := hX.sweep k hk
      obtain ⟨r3, r4⟩ := hY.sweep k hk
      refine sweep_pair O O' ha hd r1 r3 (fun d ⟨j, κ, τ, g1, g2, g3⟩ => same_of a1.inner ?_) (by rw [← r2, ← r4]; exact hw k)
      rw [g1]
      refine Subset.trans ?_ (r2 ▸ hin k)
      exact (subset_biUnion_of_mem (u := fun i => core .marks (surfaceInput x (ptChart q.1).1) (kid (l k).1 i)) (show j ∈ {i | ∃ k_1 τ, BornAt _ _ i k_1 τ ∧ _ < τ ∧ τ < _} from ⟨κ, τ, g2, g3⟩)).trans subset_closure
    · intro d h d' h' p p' e1 e2 e3
      obtain ⟨k, -, i, _, _, rfl, -⟩ := mem_iUnion₂.1 h
      obtain ⟨k', -, i', _, _, rfl, -⟩ := mem_iUnion₂.1 h'
      exact ty.apart _ _ _ _ _ _ e1 e2 e3

end CriticalFK.P2032
#check (CriticalFK.P2032.names_below : CriticalFK.I01.FieldInputMeasurable → CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.S02.T1_1 → CriticalFK.S08.P5_9 → CriticalFK.P2032.Gap7)
#print axioms CriticalFK.P2032.names_below
