From HoTT Require Import Basics Types Colimits.Coeq.
From HoTT.Spaces Require Import Circle.
From HoTT.Spaces.Finite Require Import Fin.
Local Open Scope path_scope.

(** The internal edges of a finite chain define its rooted spanning tree.
    The wraparound edge is the only edge outside that tree. *)
Local Fixpoint tree (n:nat) {Y : Type} (v:Fin (S n)->Y)
  (e:forall j:Fin n, v (fin_incl j)=v (fsucc j)) : forall j, v fin_zero=v j.
Proof.
  destruct n as [|n].
  - intros [[]|[]]. reflexivity.
  - pose (old := tree n Y (fun j => v (fin_incl j)) (fun k => e (fin_incl k))).
    intros [j|[]].
    + exact (old j).
    + exact (old fin_last @ e fin_last).
Defined.
Local Definition tree_zero (n:nat) {Y : Type} (v:Fin (S n)->Y)
  (e:forall j:Fin n, v (fin_incl j)=v (fsucc j)) : tree n v e fin_zero=1.
Proof. revert v e. induction n as [|n IH]; intros v e; [reflexivity|exact (IH (fun j => v (fin_incl j)) (fun k => e (fin_incl k)))]. Defined.
Local Definition tree_edge (n:nat) {Y : Type} (v:Fin (S n)->Y)
  (e:forall j:Fin n, v (fin_incl j)=v (fsucc j)) (k:Fin n) :
  tree n v e (fin_incl k) @ e k=tree n v e (fsucc k).
Proof. revert v e k. induction n as [|n IH]; intros v e k; [destruct k|].
  destruct k as [k|[]]; [exact (IH (fun j => v (fin_incl j)) (fun j => e (fin_incl j)) k)|reflexivity]. Defined.

Local Definition map_tree {X Y : Type} (f:X->Y) (n:nat) (v:Fin (S n)->X)
  (e:forall j:Fin n, v (fin_incl j)=v (fsucc j)) (k:Fin (S n)) :
  ap f (tree n v e k) = tree n (f o v) (fun j => ap f (e j)) k.
Proof.
  revert v e k. induction n as [|n IH]; intros v e k.
  - destruct k as [[]|[]]. reflexivity.
  - destruct k as [k|[]].
    + exact (IH (fun j => v (fin_incl j)) (fun j => e (fin_incl j)) k).
    + cbn [tree]. rewrite ap_pp. exact (ap (fun r => r @ ap f (e fin_last))
        (IH (fun j => v (fin_incl j)) (fun j => e (fin_incl j)) fin_last)).
Defined.
Local Definition constant_tree (n:nat) {Y:Type} (v:Y) (e:Fin n->v=v) (h:forall j, e j=1)
  (k:Fin (S n)) : tree n (fun _ => v) e k=1.
Proof.
  revert e h k. induction n as [|n IH]; intros e h k.
  - destruct k as [[]|[]]. reflexivity.
  - destruct k as [k|[]].
    + exact (IH _ (fun i => h (fin_incl i)) k).
    + cbn [tree]. rewrite (IH _ (fun i => h (fin_incl i)) fin_last), h. reflexivity.
Defined.

Section Cycle.
Context (n:nat).
Definition finite_polygon := Coeq idmap (@fsucc_mod (S n)).
Local Definition v (i:Fin (S n)) : finite_polygon := coeq i.
Local Definition e (i:Fin n) : v (fin_incl i)=v (fsucc i) := cglue (fin_incl i).
Definition finite_perimeter := tree n v e fin_last @ cglue fin_last.
Definition finite_perimeter_map := Circle_rec finite_polygon (v fin_zero) finite_perimeter.
Local Definition weight (i:Fin (S n)) : base=base := match i with inl _ => 1 | inr _ => loop end.
Local Definition collapse := Coeq_rec (f:=idmap) (g:=@fsucc_mod (S n)) Circle (fun _ => base) weight.
Local Definition collapse_edge (i:Fin (S n)) : ap collapse (cglue i)=weight i :=
  Coeq_rec_beta_cglue Circle (fun _ => base) weight i.
Definition finite_perimeter_equiv : Circle <~> finite_polygon.
Proof.
  refine (equiv_adjointify finite_perimeter_map collapse _ _).
  - refine (Coeq_ind (fun x => finite_perimeter_map (collapse x)=x) (tree n v e) _). intro i.
    rewrite (transport_paths_FlFr (f:=finite_perimeter_map o collapse) (g:=idmap) (cglue i)), concat_pp_p.
    apply moveR_Vp. rewrite ap_idmap, (ap_compose collapse finite_perimeter_map (cglue i)), collapse_edge.
    destruct i as [k|[]].
    + exact (tree_edge n v e k @ (concat_1p _)^).
    + change (finite_perimeter=ap finite_perimeter_map loop @ tree n v e fin_zero).
      unfold finite_perimeter_map. rewrite Circle_rec_beta_loop, tree_zero. symmetry. apply concat_p1.
  - snapply Circle_ind. 1: reflexivity.
    rewrite (transport_paths_FlFr (f:=collapse o finite_perimeter_map) (g:=idmap) loop), concat_p1.
    apply moveR_Vp. rewrite ap_idmap, concat_p1. symmetry.
    rewrite (ap_compose finite_perimeter_map collapse loop). unfold finite_perimeter_map.
    rewrite Circle_rec_beta_loop. unfold finite_perimeter. rewrite ap_pp, collapse_edge, map_tree.
    refine (ap (fun t => t @ loop) (constant_tree n base _ (fun j => collapse_edge (fin_incl j)) fin_last) @ concat_1p _).
Defined.
End Cycle.
