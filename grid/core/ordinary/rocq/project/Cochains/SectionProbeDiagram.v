(** A probe sees one decoded unit translation through a chart and a restriction. *)
From HoTT Require Import Basics Types.
Unset Allow StrictProp.
Local Open Scope path_scope.
Section Diagram.
  Context {S P Y : Type} (axis : S -> P)
    {A B C D : Type} (source : (P -> S) <~> A) (observed : (P -> Y) -> B)
    (coordinate : (S -> Y) <~> D) (target : (S -> Y) <~> D)
    (cut : A -> C) (cutY : B -> D) (s : A) (t : C).
  Context (post_source : (S -> Y) -> A -> B) (post_axis : (S -> Y) -> C -> D)
    (source_post : forall f g, post_source f (source g) = observed (f o g))
    (cut_post : forall f a, post_axis f (cut a) = cutY (post_source f a))
    (slice : forall g, cutY (observed g) = coordinate (g o axis))
    (target_post : forall f, post_axis f t = target f).
  Definition section_probe_square (input : cut s = t) (f : S -> Y) :
    coordinate (f o ((source^-1 s) o axis)) = target f :=
    (slice (f o source^-1 s))^ @ ap cutY (source_post f (source^-1 s))^
    @ (cut_post f (source (source^-1 s)))^
    @ ap (post_axis f) (ap cut (eisretr source s) @ input) @ target_post f.
  Definition section_probe_equiv (input : cut s = t) :
    IsEquiv (fun f : S -> Y => f o ((source^-1 s) o axis)).
  Proof.
    refine (@cancelL_isequiv _ _ _ coordinate _ (equiv_isequiv _) _).
    exact (@isequiv_homotopic _ _ target _ (equiv_isequiv _) (fun f => (section_probe_square input f)^)).
  Defined.
End Diagram.
