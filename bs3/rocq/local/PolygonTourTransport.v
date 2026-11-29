From HoTT Require Import Basics Types Truncations.
From HoTT.Spaces Require Import Circle.
From HoTT.Universes Require Import BAut.
Require Import PolygonSemicircles PolygonPolarChart.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

(** Both half-walks use the same endpoint correction under subdivision.
    Their difference is the image of the perimeter in the original equator. *)
Section Transfer.
Context `{Univalence} (Z:BAut Bool) {G C:Type} (sub:G<~>C)
  (r:G->G) (a:C->C) (p:sub o r == a o sub) (walk:Z -> forall x, x=r x).
Definition subdivided_walk (s:Z)(y:C) : y=a y :=
  equiv_ind sub (fun y=>y=a y) (fun x=>ap sub (walk s x) @ p x) y.
Local Definition at_node (s:Z)(x:G) :
  subdivided_walk s (sub x)=ap sub (walk s x) @ p x :=
  @equiv_ind_comp _ _ sub _ (fun y=>y=a y) (fun z=>ap sub (walk s z) @ p z) x.
Local Definition erase_terminal {X:Type} {u v w:X} (s t:u=v)(q:v=w) : (s@q)@(t@q)^=s@t^.
Proof. destruct q. rewrite (concat_p1 s), (concat_p1 t). reflexivity. Defined.
Definition tour_subdivision (x:G) (b:Bool<~>Z) :
  polygon_tour (polar_labels Z) C a subdivided_walk (sub x) b ==
  sub o Circle_rec G x (walk (b true) x @ (walk (b false) x)^).
Proof.
  snapply Circle_ind. 1: reflexivity.
  rewrite (transport_paths_FlFr (f:=polygon_tour _ _ _ _ _ _) (g:=sub o _) loop), concat_p1.
  apply moveR_Vp. rewrite concat_p1, ap_compose. unfold polygon_tour.
  rewrite !Circle_rec_beta_loop, !at_node, erase_terminal, ap_pp, ap_V. reflexivity.
Defined.
Definition transfer_tour (w:merely {x:G & {b:Bool<~>Z &
    IsEquiv (Circle_rec G x (walk (b true) x @ (walk (b false) x)^))}}) :
  merely {y:C & {b:Bool<~>Z & IsEquiv (polygon_tour (polar_labels Z) C a subdivided_walk y b)}}.
Proof.
  refine (Trunc_functor (-1) _ w). intros [x [b h]]. exists (sub x),b.
  exact (@isequiv_homotopic _ _ _ _ (equiv_isequiv (sub oE (Build_Equiv _ _ _ h)))
    (fun z=>(tour_subdivision x b z)^)).
Defined.
End Transfer.
