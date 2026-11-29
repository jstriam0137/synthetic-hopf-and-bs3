(** Identity and composition for the specified action on a filled BR
    diamond. The fiber of the pushout universal property keeps track of
    all four recursor beta paths at once. *)
From HoTT Require Import Basics Types Colimits.Pushout Homotopy.Join.Core
  Cubical.PathSquare.
From Octonionic Require Import BRDiamondNaturality BRMiddleDiamond.
Local Open Scope path_scope.

Section JoinAction.
  Context `{Funext} {A B P:Type} (a a':A) (b b':B) (d:Diamond a a' b b').
  Local Definition data := {v:(A->P)*(B->P) & forall k:A*B, (fst v) (fst k)=(snd v) (snd k)}.
  Local Definition fill (v:data) := PathSquare (v.2 (a,b)) (v.2 (a',b'))^
                                               (v.2 (a,b')) (v.2 (a',b))^.
  Local Definition unrec := @pushout_unrec (A*B) A B P fst snd.
  Local Definition raw (f:Join A B->P) : fill (unrec f) :=
    map_oriented_square f idpath idpath idpath idpath d.
  Local Definition extended (v:data) (w:hfiber unrec v) : fill v :=
    transport fill w.2 (raw w.1).

  Local Definition rewrite_edges (f:Join A B->P)
    (e:forall k:A*B,f (joinl (fst k))=f (joinr (snd k)))
    (h:(unrec f).2=e)
    : extended ((unrec f).1;e) (f;path_sigma' _ 1 h) =
      map_oriented_square f (apD10 h (a,b)) (apD10 h (a',b'))
        (apD10 h (a,b')) (apD10 h (a',b)) d.
  Proof. destruct h. reflexivity. Defined.

  Local Definition action_on_edges (f:Join A B->P)
    (e:forall k:A*B,f (joinl (fst k))=f (joinr (snd k)))
    (h:forall k,(unrec f).2 k=e k)
    : extended ((unrec f).1;e) (f;path_sigma' _ 1 (path_forall _ _ h)) =
      map_oriented_square f (h (a,b)) (h (a',b')) (h (a,b')) (h (a',b)) d.
  Proof.
    refine (rewrite_edges f e _ @ _).
    rewrite !apD10_path_forall. reflexivity.
  Defined.
End JoinAction.

Local Definition map_identity_edge_square {X} {x x' y y':X}
  (p:x=y) (q:x'=y') (r:x=y') (s:x'=y) (d:PathSquare p q^ r s^) :
  map_oriented_square idmap (ap_idmap p) (ap_idmap q) (ap_idmap r) (ap_idmap s) d=d.
Proof.
  destruct p,r,q. rename x' into x.
  set (K:= {s:x=x & PathSquare (idpath x) 1 1 s^}).
  assert (one:Contr K).
  { unfold K. refine (contr_equiv' {z:x=x & PathSquare (idpath x) 1 1 z} _).
    exact (equiv_functor_sigma' (equiv_path_inverse x x)
        (fun z=>equiv_transport (fun t=>PathSquare (idpath x) 1 1 t) (inv_V z)^)). }
  exact (transport (fun u:K => map_oriented_square idmap (ap_idmap (idpath x))
    (ap_idmap (idpath x)) (ap_idmap (idpath x)) (ap_idmap u.1) u.2 = u.2)
    (@path_contr _ one (1;sq_id) (s;d)) idpath).
Defined.

Definition diamond_map_identity `{Funext} {A B} {a a':A} {b b':B} (d:Diamond a a' b b') :
  diamond_map idmap idmap d = d.
Proof.
  set (F:=@functor_join A B A B idmap idmap).
  set (v := @exist ((A->Join A B)*(B->Join A B))
    (fun p => forall k:A*B,fst p (fst k)=snd p (snd k))
    (joinl,joinr) (fun k=>jglue (fst k) (snd k))).
  set (beta:=fun k:A*B=>functor_join_beta_jglue idmap idmap (fst k) (snd k)).
  set (unit:=fun k:A*B=>ap_idmap (jglue (fst k) (snd k))).
  refine ((action_on_edges a a' b b' d F v.2 beta)^ @ _).
  refine (_ @ action_on_edges a a' b b' d idmap v.2 unit @
            map_identity_edge_square _ _ _ _ d).
  apply (ap (extended a a' b b' d v)).
  exact (@path_contr _ (contr_map_isequiv (equiv_pushout_unrec fst snd (Join A B)) v) _ _).
Defined.

Definition packed_diamond (A B:Type) := {c:four_corners A B & corner_diamond c}.
Definition packed_map {A B X Y} (f:A->X) (g:B->Y) (s:packed_diamond A B)
  : packed_diamond X Y :=
  (((f (fst (fst s.1)),f (snd (fst s.1))),(g (fst (snd s.1)),g (snd (snd s.1))));
    diamond_map f g s.2).

Definition packed_map_id `{Funext} {A B} (s:packed_diamond A B)
  : packed_map idmap idmap s=s.
Proof. destruct s as [[[a a'] [b b']] d]. apply (path_sigma' _ 1).
  apply diamond_map_identity. Defined.

Definition packed_map_compose `{Univalence} {A B X Y D E} (h:X<~>D) (i:Y<~>E)
  (f:A->X) (g:B->Y) (s:packed_diamond A B) :
  packed_map h i (packed_map f g s)=packed_map (h o f) (i o g) s.
Proof. revert D h E i. srapply equiv_induction. srapply equiv_induction.
  apply packed_map_id. Defined.
