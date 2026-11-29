From HoTT Require Import Basics Types Pointed Truncations Homotopy.ExactSequence.
From HoTT.Modalities Require Import ReflectiveSubuniverse Modality.
From HoTT.WildCat Require Import Core Equiv.

Local Open Scope pointed_scope.
Local Open Scope trunc_scope.
Local Open Scope path_scope.

(** Transport around loops, evaluated at the chosen point of a fiber.
    Its homotopy fiber over y is a path space in the total space. *)
Definition fiber_of_boundary {B : pType} (P : pFam B) (y : P pt)
  : hfiber (connecting_map_family P) y <~>
    ((point B; dpoint P) = (point B; y) :> sig P)
  := equiv_path_sigma P (point B; dpoint P) (point B; y).

Definition loops_of_contractible_bundle {B : pType} (P : pFam B)
  (c : Contr (sig P)) : loops B <~>* [P pt, dpoint P].
Proof.
  refine (Build_pEquiv (connecting_map_family P) _).
  apply isequiv_contr_map; intro y.
  exact (contr_equiv' _ (fiber_of_boundary P y)^-1).
Defined.

Definition loops_of_connected_bundle `{Univalence}
  (n : trunc_index) {B : pType} (P : pFam B)
  (c : IsConnected n.+1 (sig P)) (t : IsTrunc n (P pt))
  : loops (pTr n.+1 B) <~>* [P pt, dpoint P].
Proof.
  refine (_ o*E (ptr_loops n B)^-1*).
  refine ((@pequiv_ptr n [P pt, dpoint P] t)^-1* o*E _).
  snapply (pequiv_O_inverts n (connecting_map_family P)).
  apply O_inverts_conn_map; intro y.
  exact (isconnected_equiv' n _ (fiber_of_boundary P y)^-1
           (isconnected_paths (point B; dpoint P) (point B; y))).
Defined.

(** Truncating every fiber at level n preserves the connectedness of
    the total space through level n. *)
Definition connected_fiberwise_truncation {B : Type} (P : B -> Type)
  (n k : trunc_index)
  (bound : forall b, IsConnMap k (@tr n (P b)))
  (c : IsConnected k (sig P))
  : IsConnected k { b : B & Tr n (P b) }.
Proof.
  pose (f := functor_sigma (P:=P) (Q:=fun b => Tr n (P b)) idmap
               (fun b : B => @tr n (P b))).
  assert (cf : IsConnMap k f) by (unfold f; apply conn_map_functor_sigma; exact _).
  exact (contr_equiv (Tr k (sig P)) (O_functor k f)).
Defined.

(** Over a 6-connected total space, pointed charts valued in an
    8-type extend from one point, provided their domains are
    2-connected.  The type of such pointed maps is 5-truncated. *)
Definition pointed_charts_8 `{Univalence}
  {B : pType} (P : pFam B) (A : pType)
  (fiber_conn : forall b, IsConnected 2 (P b))
  (total_conn : IsConnected 6 (sig P))
  (target_trunc : IsTrunc 8 A)
  (at_base : [P pt, dpoint P] <~>* A)
  : forall (b : B) (x : P b), [P b, x] <~>* A.
Proof.
  assert (levels : forall e : sig P, IsTrunc 5 ([P e.1, e.2] <~>* A)).
  { intro e.
    snapply (istrunc_equiv_istrunc _ (issig_pequiv _ _)).
    snapply istrunc_sigma.
    - exact (istrunc_pmap (m := 1) (n := 5) [P e.1, e.2] A).
    - intro f. apply istrunc_hprop. }
  intros b x.
  exact (@conn_point_elim _ 5 (psigma P) total_conn
    (fun e => [P e.1, e.2] <~>* A) levels at_base (b; x)).
Defined.
