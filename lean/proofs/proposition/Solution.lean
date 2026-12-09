-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Combinatorics.Matroids.GangulyQuestionNineTwo

/-- The two definitions use the same rank, isotropy, and admissible-minor conditions. -/
private theorem ganguly_representable_iff (F : Type) [Field F] {n e : ℕ}
    (G : GangulyGraphicalSymplecticJoins.Graph (Fin n) (Fin e)) :
    GangulyGraphicalSymplecticJoins.Representable F G ↔
      D5.S3.Combinatorics.Matroids.GangulyQuestionNineTwo.Representable F ⟨G.source, G.target⟩ := by
  constructor
  · rintro ⟨k, rank, matrix, rows, isotropy, bases⟩
    exact ⟨k, rank, matrix, rows, isotropy, bases⟩
  · rintro ⟨k, rank, matrix, rows, isotropy, bases⟩
    exact ⟨k, rank, matrix, rows, isotropy, bases⟩

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  rintro ⟨F, field, charTwo, size, preserves⟩
  apply D5.S3.Combinatorics.Matroids.GangulyQuestionNineTwo.result
  refine ⟨F, field, charTwo, size, ?_⟩
  rcases preserves with sumClosed | bridgeClosed
  · left
    intro n m l r G K v w hG hK
    let G' : GangulyGraphicalSymplecticJoins.Graph (Fin n) (Fin l) := ⟨G.source, G.target⟩
    let K' : GangulyGraphicalSymplecticJoins.Graph (Fin (m + 1)) (Fin r) := ⟨K.source, K.target⟩
    exact (ganguly_representable_iff F (GangulyGraphicalSymplecticJoins.oneSumAt G' K' v w)).mp
      (sumClosed G' K' v w
        ((ganguly_representable_iff F G').mpr hG)
        ((ganguly_representable_iff F K').mpr hK))
  · right
    intro n m l r G K v w hG hK
    let G' : GangulyGraphicalSymplecticJoins.Graph (Fin n) (Fin l) := ⟨G.source, G.target⟩
    let K' : GangulyGraphicalSymplecticJoins.Graph (Fin (m + 1)) (Fin r) := ⟨K.source, K.target⟩
    exact (ganguly_representable_iff F (GangulyGraphicalSymplecticJoins.bridgeAt G' K' v w)).mp
      (bridgeClosed G' K' v w
        ((ganguly_representable_iff F G').mpr hG)
        ((ganguly_representable_iff F K').mpr hK))
