(** The source projection adds a contractible index to each boundary cell.
    This construction handles one extension, independently of the rank. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.CochainMatching.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.

Unset Implicit Arguments.
Record MatchingExtension (P X : Type0) := {
  source_base : Type0; target_base : Type0;
  src_face : P -> Type0; dst_face : P -> Type0;
  grade : P -> Type0; member : P -> Type0; extra : P -> Type0;
  compare_base : source_base -> target_base;
  compare_face : forall p, src_face p -> dst_face p;
  src_cut : forall p, member p -> source_base -> src_face p;
  dst_cut : forall p, member p -> extra p -> target_base -> dst_face p;
  src_point : forall p, X -> src_face p;
  dst_point : forall p, X -> dst_face p;
  compare_cut : forall p u i s, compare_face p (src_cut p u s) = dst_cut p u i (compare_base s);
  compare_point : forall p x, compare_face p (src_point p x) = dst_point p x
}.
Arguments source_base {_ _} _.
Arguments target_base {_ _} _.
Arguments src_face {_ _} _ _.
Arguments dst_face {_ _} _ _.
Arguments grade {_ _} _ _.
Arguments member {_ _} _ _.
Arguments extra {_ _} _ _.
Arguments compare_base {_ _} _ _.
Arguments compare_face {_ _} _ _ _.
Arguments src_cut {_ _} _ _ _ _.
Arguments dst_cut {_ _} _ _ _ _ _.
Arguments src_point {_ _} _ _ _.
Arguments dst_point {_ _} _ _ _.
Arguments compare_cut {_ _} _ _ _ _ _.
Arguments compare_point {_ _} _ _ _.

Section Map.
  Context {P X : Type0} (E : MatchingExtension P X).
  Local Definition src_cell (s : source_base E) p (u : member E p) :=
    {x : X & src_cut E p u s = src_point E p x}.
  Local Definition dst_cell (t : target_base E) p (u : member E p) (i : extra E p) :=
    {x : X & dst_cut E p u i t = dst_point E p x}.
  Local Definition src_fields s := forall p, grade E p -> forall u, src_cell s p u.
  Local Definition dst_fields t := forall p, grade E p -> forall u i, dst_cell t p u i.
  Definition source_extension := {s : source_base E & src_fields s}.
  Definition target_extension := {t : target_base E & dst_fields t}.

  Local Definition map_cell s p u i (c : src_cell s p u) : dst_cell (compare_base E s) p u i :=
    (c.1; transport_two (@paths (dst_face E p)) (compare_cut E p u i s)
      (compare_point E p c.1) (ap (compare_face E p) c.2)).
  Local Definition map_fields s (f : src_fields s) : dst_fields (compare_base E s) :=
    fun p r u i => map_cell s p u i (f p r u).
  Definition map_extension : source_extension -> target_extension :=
    @functor_sigma _ src_fields _ dst_fields (compare_base E) map_fields.

  Local Definition path_endpoints {A : Type0} {a b x y : A} (i : a = b) (j : x = y)
    : IsEquiv (transport_two (@paths A) i j).
  Proof. destruct i,j. exact (isequiv_idmap _). Defined.

  Context `{Funext} (base_equiv : IsEquiv (compare_base E))
    (face_equiv : forall p, IsEquiv (compare_face E p))
    (inhabited : forall p, member E p -> Contr (extra E p)).
  Local Definition equiv_cell s p u i : IsEquiv (map_cell s p u i).
  Proof.
    refine (equiv_isequiv (equiv_functor_sigma_id (fun x =>
      Build_Equiv _ _ _ (path_endpoints (compare_cut E p u i s) (compare_point E p x))
      oE equiv_ap (Build_Equiv _ _ _ (face_equiv p)) _ _))).
  Defined.
  Local Definition equiv_fields s : IsEquiv (map_fields s).
  Proof.
    simple refine (equiv_isequiv (equiv_functor_forall_id (fun p =>
      equiv_functor_forall_id (fun r => equiv_functor_forall_id (fun u =>
        Build_Equiv _ _ (fun x i => map_cell s p u i x) _))))).
    exact (@cancelL_isequiv _ _ _ (@equiv_contr_forall _ _ (inhabited p u)
      (dst_cell (compare_base E s) p u)) (fun x i => map_cell s p u i x)
      (equiv_isequiv _) (equiv_cell s p u _)).
  Defined.
  Definition isequiv_map_extension : IsEquiv map_extension :=
    @isequiv_functor_sigma _ src_fields _ dst_fields (compare_base E) base_equiv map_fields equiv_fields.
End Map.

Definition based_contraction {A : Type0} (a : A) (s : {z : A & z = a}) : s = (a;idpath).
Proof. destruct s as [z p]. destruct p. reflexivity. Defined.
