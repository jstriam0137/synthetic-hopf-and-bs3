(** Maps of ordinary excision squares.  All square and cube coherences are
    images of paths of inclusions, whose hProp proofs are explicit. *)
From HoTT Require Import Basics Types Limits.Pullback.
From SyntheticHopf Require Import Cochains.GradedSections Carriers.OctonionCarrierCore
  Cochains.SectionRestriction Cochains.RestrictionCoherence Cochains.RegionCovers Cochains.RestrictionCube.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Local Definition marked_pullback {A B C : Type} (i : A -> C) (j : B -> C)
  {a a' : A} {b b' : B} (p : a = a') (q : b = b')
  (m : i a = j b) (m' : i a' = j b')
  (square : m @ ap j q = ap i p @ m')
  : (a;b;m) = (a';b';m') :> Pullback i j.
Proof.
  destruct p,q. apply (path_sigma' _ 1), (path_sigma' _ 1).
  exact ((concat_p1 m)^ @ square @ concat_1p m').
Defined.

Section Comparison.
  Context `{Funext} {C : Type0} (proper inclusive : C -> C -> Type0)
    (weaken : forall p q, proper p q -> inclusive p q) (rank : C -> nat)
    (ident : forall p, inclusive p p) (X : Type0).
  Local Notation sec U := (region_sections17 proper inclusive weaken rank X U).
  Local Notation res := (restrict_region_sections17 proper inclusive weaken rank X).
  Local Notation rpath := (restriction_path proper inclusive weaken rank X).
  Local Notation sq := (cover_square proper inclusive weaken rank X).
  Local Notation pb := (cover_pullback proper inclusive weaken rank ident X).
  Context {U V : DecidableRegion inclusive} (c : BinaryRegionCover U) (d : BinaryRegionCover V)
    (inside : region_inclusion V U)
    (on_l : region_inclusion (cover_left d) (cover_left c))
    (on_r : region_inclusion (cover_right d) (cover_right c))
    (on_i : region_inclusion (cover_overlap d) (cover_overlap c))
    (e_l : IsEquiv (res on_l)) (e_r : IsEquiv (res on_r)) (e_i : IsEquiv (res on_i)).

  Local Definition left_natural (s : sec (cover_left c))
    : res (cover_il d) (res on_l s) = res on_i (res (cover_il c) s)
    := rpath (fun p u => on_l p (cover_il d p u))
         (fun p u => cover_il c p (on_i p u)) s.
  Local Definition right_natural (s : sec (cover_right c))
    : res (cover_ir d) (res on_r s) = res on_i (res (cover_ir c) s)
    := rpath (fun p u => on_r p (cover_ir d p u))
         (fun p u => cover_ir c p (on_i p u)) s.

  Local Opaque cochain17 res17.
  Local Definition pieces
    : Pullback (res (cover_il c)) (res (cover_ir c)) <~>
      Pullback (res (cover_il d)) (res (cover_ir d)) :=
    @equiv_pullback (sec (cover_overlap c)) (sec (cover_left c)) (sec (cover_right c))
      (res (cover_il c)) (res (cover_ir c))
      (sec (cover_overlap d)) (sec (cover_left d)) (sec (cover_right d))
      (res (cover_il d)) (res (cover_ir d))
    (Build_Equiv (sec (cover_overlap c)) (sec (cover_overlap d)) (res on_i) e_i)
    (Build_Equiv (sec (cover_left c)) (sec (cover_left d)) (res on_l) e_l)
    (Build_Equiv (sec (cover_right c)) (sec (cover_right d)) (res on_r) e_r)
    left_natural right_natural.
  Local Transparent cochain17 res17.

  Local Definition pieces_natural (s : sec U)
    : pieces (pullback_corec (sq c) s) = pullback_corec (sq d) (res inside s).
  Proof.
    refine (marked_pullback (res (cover_il d)) (res (cover_ir d))
      (rpath (fun p u => cover_lu c p (on_l p u))
             (fun p u => inside p (cover_lu d p u)) s)
      (rpath (fun p u => cover_ru c p (on_r p u))
             (fun p u => inside p (cover_ru d p u)) s) _ _ _).
    change ((left_natural (res (cover_lu c) s) @
      (ap (res on_i) (sq c s) @ (right_natural (res (cover_ru c) s))^)) @
      ap (res (cover_ir d))
        (rpath (fun p u => cover_ru c p (on_r p u))
               (fun p u => inside p (cover_ru d p u)) s) =
      ap (res (cover_il d))
        (rpath (fun p u => cover_lu c p (on_l p u))
               (fun p u => inside p (cover_lu d p u)) s) @ sq d (res inside s)).
    exact (restriction_cube proper inclusive weaken rank X c d inside on_l on_r on_i s).
  Defined.

  Definition relative_excision : IsEquiv (res inside).
  Proof.
    refine (@cancelL_isequiv _ _ _ (pullback_corec (sq d)) (res inside) (pb d) _).
    exact (isequiv_homotopic (pieces oE equiv_ispullback (sq c) (pb c)) pieces_natural).
  Defined.
End Comparison.

