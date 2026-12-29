import CriticalFK.P491Jumps
import CriticalFK.P491TreeChart

/-! Assembly of the observations for one generation. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P491
open S48

lemma levelTree_of_cells
    (hcell : ∀ (D : S08.Filling) (F : Frame D) a, F.place '' dartCell F.cap a ⊆ closedDisc) :
    S48.LevelTree := by
  intro Ω _ T ω L hL hLate F H hAgree hArea d hKids ε hε
  have hf := large_pieces_finite hL.2.2.2.1 hε
  let A := {j : ℕ | ∃ c, T.piece ω j = some c ∧ ε ≤ c.perimeter}
  have hfin : A.Finite := hf
  have hi : ∀ᶠ n in atTop, Set.InjOn (fun j => L.step j n) A := by
    apply (hfin.eventually_all).2
    intro j hj
    apply (hfin.eventually_all).2
    intro k hk
    by_cases he : j = k
    · exact .of_forall (fun _ _ => he)
    · obtain ⟨c, hc, _⟩ := hj
      obtain ⟨c', hc', _⟩ := hk
      exact (level_steps_distinct hL hc hc' he).mono fun n hn heq => (hn heq).elim
  have hc : ∀ j ∈ A, ∀ᶠ n in atTop,
      ∀ P (h : (L.pieces n)[L.step j n]? = some P) (hp : 0 < P.filling.1),
        TreeNear T ε d (P.filling, childTape (L.x n).2 (L.step j n))
          (fun a => (H n).place '' dartCell (H n).cap (P.dart a)) (T.shift j ω) (id ∘ T.map ω j) := by
    intro j hj
    obtain ⟨c, hpiece, _⟩ := hj
    have hj : (T.piece ω j).isSome := Option.isSome_iff_exists.2 ⟨c, hpiece⟩
    obtain ⟨δ, hδ, _, htransfer⟩ := tree_chart (T.shut ω j) (map_closed hL hj)
      d (T.shift j ω) id (by intro K hK; simpa using hK) ε hε
    filter_upwards [hKids j hj δ hδ, child_cells_agree hL F H hAgree hj hδ]
      with n hn hcn P h hp
    exact htransfer _ _ _ (fun a => hcell _ (F n _ P h hp) a)
      (fun a => hcell _ (H n) (P.dart a)) (hcn P h hp) (hn P h hp)
  have hj : ∀ j ∈ A, ∀ᶠ n in atTop, ∀ c, T.piece ω j = some c →
      (∃ a, S07.toBool a = c.side ∧
        JumpNear ε (L.size n) (L.split n) (L.word n) (L.step j n) (T.path ω) c.time a) ∧
      ∃ P, (L.pieces n)[L.step j n]? = some P ∧ 0 < P.filling.1 ∧
        |(P.filling.1 : ℝ) / L.size n - c.perimeter| < ε := by
    intro j hj
    obtain ⟨c, hc, _⟩ := hj
    filter_upwards [hL.2.2.2.2.2.1 j c hc ε hε, level_piece_ratio hL hc hε]
      with n h1 h2 c' hc'
    obtain rfl := Option.some.inj (hc.symm.trans hc')
    exact ⟨h1, h2⟩
  have hmass : ∀ᶠ n in atTop, |finiteArea (L.x n) - (T.disk ω).totalArea| < ε :=
    (hArea.eventually (Metric.ball_mem_nhds _ hε)).mono fun n hn => hn
  filter_upwards [hi, (hfin.eventually_all).2 hc, (hfin.eventually_all).2 hj,
    hmass, hLate ε hε, hL.2.2.2.2.2.2 ε hε] with n hinj hchildren hjumps hm ht hp
  refine ⟨⟨hm, fun a z hz => ?_⟩, L.split n, L.word n, L.pieces n, hL.2.1 n, hp,
    fun j => L.step j.val n, fun j k h => Subtype.ext (hinj j.property k.property h),
    fun j c hc => (hjumps j.val j.property c hc).1, ?_, ?_⟩
  · have hzD := hcell _ (H n) a hz
    exact ⟨plane z, plane_mem hzD, by rw [id_eq, coe_plane hzD]; simpa using hε⟩
  · intro i P hP hm
    exact ht i P hP (fun j c hc hεc => hm ⟨j, c, hc, hεc⟩)
  · intro j
    obtain ⟨c, hc, _⟩ := j.property
    obtain ⟨P, hP, hp, hr⟩ := (hjumps j.val j.property c hc).2
    refine ⟨P, hP, fun c' hc' => ?_, hchildren j.val j.property P hP hp⟩
    obtain rfl := Option.some.inj (hc.symm.trans hc')
    exact hr

theorem LevelTree_of (hcap : S48.CapSphere) : S48.LevelTree :=
  levelTree_of_cells fun D F a => cell_disc hcap (frame_pos F) F a

end CriticalFK.P491
