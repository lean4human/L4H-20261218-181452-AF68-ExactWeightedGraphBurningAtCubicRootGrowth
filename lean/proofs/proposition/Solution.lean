-- trureturing-ref: f756fd7a6fd9869b09ad875b9114a42b6a8d663d
import Target
import D5.S3.Combinatorics.Graph.WeightedBurning.YuCubicRootRefutation


open D5.S3.Combinatorics.Graph.WeightedBurning

private theorem uniformMaximumDelay {V : Type*} [Fintype V] (hV : Nonempty V) (W : ℕ) :
    YuWeightedBurning.maximumDelay (fun _ : V => W) = W := by
  obtain ⟨v⟩ := hV
  change Finset.univ.sup (fun _ : V => W) = W
  apply le_antisymm
  · exact Finset.sup_le (fun _ _ => le_rfl)
  · exact Finset.le_sup (f := fun _ : V => W) (Finset.mem_univ v)

private theorem uniformActiveBy {V : Type*} (G : SimpleGraph V) (W : ℕ)
    (S : YuWeightedBurning.Calendar V) (r : ℕ) (v : V) :
    YuWeightedBurning.ActiveBy G (fun _ => W) S r v ↔ YuCubicRootRefutation.ActiveBy G W S r v := by
  constructor
  · intro h
    induction h with
    | source hs ht => exact .source hs ht
    | transmit _ e ht ih => exact .transmit ih e ht
  · intro h
    induction h with
    | source hs ht => exact .source hs ht
    | transmit _ e ht ih => exact .transmit ih e ht

private theorem uniformBurningNumber_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {W r : ℕ} {S : YuWeightedBurning.Calendar V}
    (hLegal : YuWeightedBurning.Legal G (fun _ => W) S) (hCompletes : YuWeightedBurning.Completes G (fun _ => W) S r) :
    YuCubicRootRefutation.burningNumber hG W ≤ r := by
  classical
  have hUniformLegal : YuCubicRootRefutation.Legal G W S := by
    intro t v hs ha
    exact hLegal t v hs ((uniformActiveBy G W S t v).mpr ha)
  have hUniformCompletes : YuCubicRootRefutation.Completes G W S r := by
    intro v
    exact (uniformActiveBy G W S r v).mp (hCompletes v)
  unfold YuCubicRootRefutation.burningNumber
  exact Nat.find_min' _ ⟨S, hUniformLegal, hUniformCompletes⟩

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply YuCubicRootRefutation.result
  intro C hC
  obtain ⟨N, hN⟩ := h C hC
  refine ⟨N, ?_⟩
  intro V instV W hOrder hW hGrowth G hG
  have hMax := uniformMaximumDelay hG.nonempty W
  obtain ⟨S, hLegal, hCompletes⟩ :=
    hN V G hG (fun _ => W) (fun _ => hW) hOrder (by simpa only [hMax] using hGrowth)
  have hBurn := uniformBurningNumber_le hG (W := W) hLegal hCompletes
  simpa only [hMax] using hBurn
