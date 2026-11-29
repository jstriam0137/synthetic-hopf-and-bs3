Require BinaryOctahedral OctahedralAction.
From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Spaces.Finite Require Import Fin Finite.
Require Import TorsorCoordinates.
Require FlagOrbits.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module OrthogonalPolePairs.
Module F:=FlagOrbits.FlagOrbits.
Module R:=F.R.
Module O:=OctahedralAction.OctahedralAction.
Local Existing Instance BinaryOctahedral.BinaryOctahedral.decidable_product.
Local Definition z:O.vertex:=(O.z_axis,true).
Local Definition x:O.vertex:=(O.x_axis,true).
Local Fixpoint search (n:nat)(entry:nat->R.rotation)(test:R.rotation->Bool) : R.rotation :=
  match n with O=>R.identity | S k=>if test (entry k) then entry k else search k entry test end.
Local Definition targets (v w:O.vertex)(r:R.rotation):Bool:=
  BinaryOctahedral.BinaryOctahedral.eqb (R.act r z,R.act r x) (v,w).
Definition carrying (v w:O.vertex):R.rotation :=
  let hit:=targets v w in search 3 (fun t=>search 2 (fun j=> search 4 (fun i=>R.quotient (BinaryOctahedral.BinaryOctahedral.elt t j i)) hit) hit) hit.
Local Definition search_correct (v w:O.vertex) :
  (if BinaryOctahedral.BinaryOctahedral.eqb (fst v) (fst w) then true else targets v w (carrying v w))=true.
Proof. O.each_vertex w. O.each_vertex v. reflexivity. Qed.
Local Opaque carrying R.act.
Definition carries (v w:O.vertex)(d:fst v<>fst w) :
  (R.act (carrying v w) z,R.act (carrying v w) x)=(v,w).
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. pose proof (search_correct v w) as h.
 unfold BinaryOctahedral.BinaryOctahedral.eqb at 1 in h. destruct (dec (fst v=fst w)) as [p|];[contradiction (d p)|exact h]. Defined.

Definition axes_apart T (p:R.vertices T * R.vertices T) :=
  R.forget_sign T (fst p) <> R.forget_sign T (snd p).
Definition pair (T:R.base) := {p : R.vertices T * R.vertices T & axes_apart T p}.
Definition first T (v:pair T):=fst v.1.
Definition second T (v:pair T):=snd v.1.
Section Contract.
Context `{Univalence}.
Local Definition read:=R.vertices_at_origin.
Local Definition raw0:R.vertices R.origin * R.vertices R.origin := (read^-1 z,read^-1 x).
Local Definition axis_of (v:R.vertices R.origin):
  R.axes_at_origin (R.forget_sign R.origin v)=fst (read v) := idpath.
Local Definition apart_coordinates (v:pair R.origin):fst (read (first _ v)) <> fst (read (second _ v)).
Proof. intro h. apply v.2,(equiv_inj R.axes_at_origin). exact h. Defined.
Local Definition pair0:pair R.origin.
Proof.
  exists raw0. intro h. pose proof (ap R.axes_at_origin h) as e.
  change (fst (read (read^-1 z))=fst (read (read^-1 x))) in e.
  rewrite !eisretr in e. discriminate e.
Defined.
Local Definition total:=sig pair.
Local Definition swap_transport {T U:R.base}(p:T=U)(a:pair T):
  (transport pair p a).1=
  (transport R.vertices p (first T a),transport R.vertices p (second T a)).
Proof. destruct p. destruct a as [[v w] h]. reflexivity. Defined.
Local Definition transitive (a:pair R.origin): (R.origin;pair0)=(R.origin;a) :> total.
Proof.
  pose (v:=read (first _ a)). pose (w:=read (second _ a)). pose (r:=carrying v w).
  pose (p:=torsor_turn R.rotation_group r). pose (e:=carries v w (apart_coordinates a)).
  refine (path_sigma pair (R.origin;pair0) (R.origin;a) p _). apply path_sigma_hprop.
  refine (swap_transport p pair0 @ _). apply path_prod; apply (equiv_inj read).
  - exact (R.vertex_monodromy r _ @ ap (R.act r) (eisretr read z) @ ap fst e).
  - exact (R.vertex_monodromy r _ @ ap (R.act r) (eisretr read x) @ ap snd e).
Defined.
Local Instance carrier_set (T:R.base):IsHSet (pair T).
Proof. unfold pair,axes_apart. exact _. Defined.
Local Instance pair_base_trunc:IsTrunc 1 total:=
  @istrunc_sigma R.base pair 1 (torsors_one_type R.rotation_group) (fun T=>@istrunc_succ 0 _ (carrier_set T)).
Local Instance total_set:IsHSet total.
Proof.
  refine (@hset_axiomK total _). intros [t a] p. pose proof (@merely_path_is0connected _ _ (torsors_connected R.rotation_group) R.origin t) as u.
  revert a p. strip_truncations. destruct u. intros a p.
  pose (loops:=(equiv_path_sigma pair (R.origin;a) (R.origin;a))^-1%equiv).
  apply (equiv_inj loops),path_sigma_hprop.
  apply (F.pair_stabilizer pair first second apart_coordinates a (loops p).1 (loops p).2).
Defined.
Definition pairs_contractible : Contr total.
Proof.
  refine (Build_Contr total (R.origin;pair0) _). intros [[T h] a]. revert a. strip_truncations. destruct h. exact transitive.
Defined.
End Contract.
End OrthogonalPolePairs.
