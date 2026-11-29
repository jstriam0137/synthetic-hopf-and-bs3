From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Spaces Require Import Finite.Fin.
From HoTT.Algebra.Groups Require Import Group.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

(** A permutation of four letters either has a fixed point or has
    fourth power one. Applied to regular translations this gives the
    exponent bound without choosing a group presentation. *)
Module FourPointTranslation.
Local Definition test {A:Type}(t:A<~>A) :=
  ({x:A & t x=x} + (forall x,t(t(t(t x)))=x))%type.
Local Definition table `{Funext} : forall t:Fin 4<~>Fin 4,test t.
Proof.
  apply (equiv_ind (equiv_fin_equiv 3 3)). intros [a t].
  revert t. apply (equiv_ind (equiv_fin_equiv 2 2)). intros [b t].
  revert t. apply (equiv_ind (equiv_fin_equiv 1 1)). intros [c t].
  revert t. apply (equiv_ind (equiv_fin_equiv 0 0)). intros [d t].
  destruct a as [[[[[]|[]]|[]]|[]]|[]], b as [[[[]|[]]|[]]|[]],
    c as [[[]|[]]|[]], d as [[]|[]];
    first [left; exists (inr tt);reflexivity |
      left; exists (inl(inr tt));reflexivity |
      left; exists (inl(inl(inr tt)));reflexivity |
      left; exists (inl(inl(inl(inr tt))));reflexivity |
      right; intros [[[[[]|[]]|[]]|[]]|[]];reflexivity].
Defined.
Local Definition any `{Univalence} (A:Type)(four:A<~>Fin 4) : forall t:A<~>A,test t.
Proof.
  pose (p:=path_universe_uncurried four). destruct p^.
  exact table.
Defined.
Definition exponent `{Univalence} (G:Group)(four:merely(G<~>Fin 4))(g:G):
  (g*g)*(g*g)=mon_unit.
Proof.
  strip_truncations.
  destruct (any G four (Build_Equiv _ _ (g *.) _)) as [[x fixed] | fourth].
  - change (g*x=x) in fixed. pose proof ((grp_cancelR x)^-1 (fixed @ (grp_unit_l x)^)) as u.
    rewrite u, !grp_unit_l. reflexivity.
  - refine ((grp_assoc g g (g*g))^ @ _).
    exact (ap (fun x=>g*(g*(g*x))) (grp_unit_r g)^ @ fourth mon_unit).
Defined.
End FourPointTranslation.
