(** The integral kernel of attaching one cell to a simply connected type. *)
From HoTT Require Import Basics Types Pointed Truncations Spaces.Spheres Spaces.Int
  HFiber Colimits.Pushout Algebra.Groups.Group Algebra.AbGroups.AbelianGroup
  Algebra.AbGroups.Z Homotopy.HomotopyGroup Homotopy.ExactSequence.
From HoTT.WildCat Require Import Core Equiv.
From HopfResearch Require Import SphereDegree SuspensionKernel.
Unset Allow StrictProp.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Open Scope nat_scope.

Section Cell.
  Context `{Univalence} (k : nat) {B : pType@{Set}}
    (f : psphere@{Set} k.+2 ->* B) (conn : IsConnected (Tr 1) B).
  Local Notation d := k.+2.
  Local Notation P := (Pi@{Set _} d B).
  Definition attaching_class : P :=
    (fmap (Pi@{Set _} d) f : GroupHomomorphism (Pi d (psphere@{Set} d)) (Pi d B))
      (sphere_generator (S k)).
  Definition multiple_of_attachment (x : P) :=
    merely {z : Int & grp_pow attaching_class z = x}.

  Definition attachment_kernel_to_multiple (x : P)
    (null : fmap (pPi@{Set _} d) (attach_bottom f) x = point _) : multiple_of_attachment x.
  Proof.
    refine (Trunc_rec _ (attachment_kernel_lift f k (isconnected_sn k) conn x null)).
    intros [y eq]. refine (tr (sphere_degree (S k) y; _)).
    refine ((grp_pow_natural (fmap (Pi d) f) _ (sphere_generator (S k)))^ @ _).
    exact (ap (fmap (Pi d) f) (sphere_degree_decomposition (S k) y) @ eq).
  Defined.

  Definition null_pushforward {X Y Z : pType} (g : X ->* Y) (h : Y ->* Z)
    (null : h o* g ==* pconst) (x : pPi d X) :
    fmap (pPi d) h (fmap (pPi d) g x) = point _.
  Proof.
    exact (iscomplex_ptr 0 _ _ (iscomplex_iterated_loops g h null d) x).
  Defined.

  Definition multiple_to_attachment_kernel (x : P) (a : multiple_of_attachment x) :
    fmap (pPi@{Set _} d) (attach_bottom f) x = point _.
  Proof.
    refine (Trunc_rec _ a). intros [z e].
    refine (ap (fmap (pPi d) (attach_bottom f)) e^ @ _).
    refine (grp_pow_natural (fmap (Pi d) (attach_bottom f)) z attaching_class @ _).
    refine (ap (fun y => grp_pow y z)
      (null_pushforward f (attach_bottom f) (attach_null f) (sphere_generator (S k))) @ _).
    exact (@grp_pow_unit (Pi d [Pushout (const_tt (psphere d)) f, pushl tt]) z).
  Defined.
End Cell.
