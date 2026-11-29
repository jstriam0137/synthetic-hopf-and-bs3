(** The two reindexed BR squares for a right-circle middle vertex, with
    all four attaching paths. Reversing both pairs of corners records
    the exchange of summands in the two inputs. *)
From HoTT Require Import Basics Types Pointed Homotopy.Suspension Homotopy.Join.Core
  Homotopy.HSpaceS1 Homotopy.CayleyDickson Spaces.Spheres.
From Octonionic Require Import QuaternionicImaginaroid BRPhases BRDiamond BRDiamondNaturality
  BRMiddleDiamond BRDiamondSymmetry BRDiamondComposition BRImaginaryWords BRImaginaryActions.
Local Open Scope path_scope.

Definition packed_reverse {A B:Type} (u:packed_diamond A B) : packed_diamond A B :=
  (((snd (fst u.1),fst (fst u.1)),(snd (snd u.1),fst (snd u.1)));reverse_diamond u.2).
Local Definition packed_map_reverse {A B X Y}
  (f:A->X) (g:B->Y) (u:packed_diamond A B) :
  packed_map f g (packed_reverse u) = packed_reverse (packed_map f g u).
Proof.
  destruct u as [[[a a'] [b b']] D]. apply (path_sigma' _ 1).
  exact (diamond_map_reverse f g D).
Defined.
Local Definition pack_rebase {A B:Type} {a a' u u':A} {b b' v v':B}
  (p:a=u) (q:a'=u') (r:b=v) (s:b'=v') (D:Diamond a a' b b') :
  (((a,a'),(b,b'));D) = (((u,u'),(v,v'));diamond_rebase p q r s D) :> packed_diamond A B.
Proof. destruct p,q,r,s. reflexivity. Defined.
Local Definition pack_attach {I:Type} {P:I->Type} {k l:I} (p:k=l) (v:P k) :
  (k;v)=(l;transport P p v) :> {i:I & P i}.
Proof. destruct p. reflexivity. Defined.

Local Notation C := (Sphere 1).
Local Notation m := sgop_s1.
Local Notation j := (conjugate_susp (Sphere 0) (susp_neg Empty)).
Local Notation n := (negate_susp (Sphere 0) (susp_neg Empty)).
Definition packed_phase (z:C) : packed_diamond C C :=
  (((South,z),(North,z));br_diamond (Sphere 0) z).

Section Turn.
  Context `{Univalence}.
  Local Notation Z := (phase_parameter circle_imaginaroid).
  Definition packed_turn (z:C) :
    packed_reverse (packed_map (turn_left South z) (turn_right South z) (packed_phase (j z)))
    = packed_phase z.
  Proof.
    refine (ap packed_reverse (pack_rebase (turn_l0 South z) (turn_l1 South z)
      (turn_r0 South z) (turn_r1 South z) _) @ _).
    apply (path_sigma' _ 1). exact (br_diamond_imaginary z).
  Defined.

  Definition packed_attached (a b c d:C) : packed_diamond C C :=
    (br_corners a b c d;br_corner_square a b c d).
  Local Definition attach_phase (a b c d:C) :
    packed_map (first_phase_equiv a c) (second_phase_equiv b c) (packed_phase (Z a b c d))
      = packed_attached a b c d.
  Proof.
    exact (@pack_attach (four_corners C C) corner_diamond
      (BRMiddleDiamond.endpoints (BRMiddleDiamond.br_recipe a b c d)) (br_corners a b c d)
      (BRMiddleDiamond.attach a b c d) (BRMiddleDiamond.normalized (BRMiddleDiamond.br_recipe a b c d))).
  Defined.

  Definition br_imaginary_square (v a b c d:C) :
    packed_attached (column_l v b) (column_r v a) c d
      = packed_reverse (packed_attached a b (row_l v d) (row_r v c)).
  Proof.
    pose (z:=Z (column_l v b) (column_r v a) c d).
    pose (f:=first_phase_equiv (column_l v b) c). pose (g:=second_phase_equiv (column_r v a) c).
    pose (h:=first_phase_equiv a (row_l v d)). pose (k:=second_phase_equiv b (row_l v d)).
    refine ((attach_phase _ _ _ _)^ @ _ @ ap packed_reverse (attach_phase _ _ _ _)).
    refine (ap (packed_map f g) (packed_turn z)^ @ packed_map_reverse f g _ @ ap packed_reverse _).
    refine (packed_map_compose f g (turn_left South z) (turn_right South z) (packed_phase (j z)) @ _).
    refine (_ @ ap (fun t=>packed_map h k (packed_phase t)) (br_imaginary_parameter v a b c d)^).
    exact (ap011 (fun l r=>packed_map l r (packed_phase (j z)))
      (path_forall _ _ (br_imaginary_first v a b c d))
      (path_forall _ _ (br_imaginary_second v a b c d))).
  Defined.
End Turn.
