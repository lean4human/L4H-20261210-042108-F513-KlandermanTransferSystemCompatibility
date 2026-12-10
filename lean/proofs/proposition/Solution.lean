-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.FiniteGroups.KlandermanConjecture42Refutation

private def toTargetTransfer {G : Type} [Group G]
    (T : D5.S3.FiniteGroups.KlandermanConjecture42Refutation.TransferSystem G) :
    Klanderman42.TransferSystem G where
  rel := T.rel
  refines := T.refines
  refl := T.refl
  trans := T.trans
  restrict := T.restrict
  conjugate := T.conjugate

private def toUpstreamTransfer {G : Type} [Group G]
    (T : Klanderman42.TransferSystem G) :
    D5.S3.FiniteGroups.KlandermanConjecture42Refutation.TransferSystem G where
  rel := T.rel
  refines := T.refines
  refl := T.refl
  trans := T.trans
  restrict := T.restrict
  conjugate := T.conjugate

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply D5.S3.FiniteGroups.KlandermanConjecture42Refutation.result
  intro G _ _ T hComponents hIsolated
  have hTarget := h G (toTargetTransfer T) hComponents hIsolated
  constructor
  · intro hLSP
    apply hTarget.1
    intro U hCompatible
    have hUpstreamCompatible :
        D5.S3.FiniteGroups.KlandermanConjecture42Refutation.Compatible
          T (toUpstreamTransfer U) := hCompatible
    rcases hLSP (toUpstreamTransfer U) hUpstreamCompatible with hHull | hComplete
    · left
      intro K H
      refine (hHull K H).trans ?_
      constructor
      · intro hKH V hSaturated hExtends
        exact hKH (toUpstreamTransfer V) hSaturated hExtends
      · intro hKH V hSaturated hExtends
        exact hKH (toTargetTransfer V) hSaturated hExtends
    · exact Or.inr hComplete
  · constructor
    · intro K H hKH V hExtends hAdded
      exact hTarget.2.1 K H hKH (toTargetTransfer V) hExtends hAdded
    · intro A B C hBA hCA hBAinT hMeet V hExtends hAdded
      have hTargetMeet : (Klanderman42.generated (toTargetTransfer T)).rel (B ⊓ C) B := by
        intro U hExtendsU hAddedU
        exact hMeet (toUpstreamTransfer U) hExtendsU hAddedU
      exact hTarget.2.2 A B C hBA hCA hBAinT hTargetMeet (toTargetTransfer V) hExtends hAdded
