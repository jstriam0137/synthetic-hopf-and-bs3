(** Dependent incidence descent in ordinary HoTT.  Membership is an hProp
    by a supplied proof; its inhabitants are never identified by conversion.
    In particular the right edge of the square contains the required transport. *)
From HoTT Require Import Basics Types HFiber Limits.Pullback.
From SyntheticHopf Require Import Cochains.SectionPullback.
Unset Allow StrictProp.
Local Open Scope path_scope.

Section IncidenceSquare.
  Context `{Funext} {U L R I : Type}
    {HU : IsHProp U} {HL : IsHProp L} {HR : IsHProp R} {HI : IsHProp I}.
  Local Existing Instances HU HL HR HI.
  Context (lu : L -> U) (ru : R -> U) (il : I -> L) (ir : I -> R)
    (both : L -> R -> I)
    (neither : (L -> Empty) -> (R -> Empty) -> U -> Empty)
    (square : forall i, lu (il i) = ru (ir i)) (T : U -> Type).

  Definition incidence_left (s : forall u, T u) (l : L) := s (lu l).
  Definition incidence_right (s : forall u, T u) (r : R) := s (ru r).
  Definition incidence_bottom_left (s : forall l, T (lu l)) (i : I)
    := transport T (square i) (s (il i)).
  Definition incidence_bottom_right (s : forall r, T (ru r)) (i : I)
    := s (ir i).
  Definition incidence_section_square (s : forall u, T u)
    : incidence_bottom_left (incidence_left s) =
      incidence_bottom_right (incidence_right s)
    := path_forall _ _ (fun i => apD s (square i)).

  Definition incidence_pullback (dl : Decidable L) (dr : Decidable R)
    : IsPullback incidence_section_square.
  Proof.
    destruct dl as [l|nl].
    - apply pullback_along_equivalences.
      + exact (equiv_isequiv (equiv_functor_forall_pb
          (equiv_iff_hprop lu (fun _ => l)))).
      + exact (equiv_isequiv (equiv_functor_forall_pb
          (equiv_iff_hprop ir (both l)))).
    - destruct dr as [r|nr].
      + apply ispullback_symm, pullback_along_equivalences.
        * exact (equiv_isequiv (equiv_functor_forall_pb
            (equiv_iff_hprop ru (fun _ => r)))).
        * exact (equiv_isequiv (equiv_functor_forall'
            (equiv_iff_hprop il (fun l => both l r))
            (fun i => equiv_transport T (square i)))).
      + apply pullback_along_equivalences.
        * exact (equiv_isequiv (equiv_functor_forall_pb
            (equiv_iff_hprop lu (fun u => Empty_rec (neither nl nr u))))).
        * exact (equiv_isequiv (equiv_functor_forall_pb
            (equiv_iff_hprop ir (fun r => Empty_rec (nr r))))).
  Defined.
End IncidenceSquare.

