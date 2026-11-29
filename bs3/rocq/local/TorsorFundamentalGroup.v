From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Homotopy Require Import HomotopyGroup.
From HoTT.Algebra.Groups Require Import Group.
Require Import TorsorCoordinates.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Open Scope mc_mult_scope.

Section Coordinates.
Context `{Univalence} (G:Group).
Local Notation B := (group_torsors G).
Local Notation b := (trivial_torsor G).
Local Definition underlying (u:B) := u.1.1.
Local Definition carried {u v:B} (p:u=v)(x:underlying u) :
  transport underlying p x=(torsor_path_isom G u v p).1 x.
Proof. destruct p. reflexivity. Defined.
Local Definition action_carried {u v:B} (p:u=v)(g:G)(x:underlying u) :
  transport underlying p (u.1.2 g x)=v.1.2 g (transport underlying p x).
Proof. destruct p. reflexivity. Defined.
Local Definition read (p:b=b) : G := transport underlying p mon_unit.
Local Definition read_product (p q:b=b) : read (p@q)=read p * read q.
Proof.
  refine (transport_pp underlying p q mon_unit @ _).
  exact (ap (transport underlying q) (grp_unit_r (read p))^ @ action_carried q (read p) mon_unit).
Defined.
Local Instance loop_set : IsHSet (b=b) := @istrunc_paths B 0 (torsors_one_type G) b b.
Definition torsor_pi_read : GroupHomomorphism (Pi1 [B,b]) G.
Proof.
  refine (@Build_GroupHomomorphism (Pi1 [B,b]) G (Trunc_rec read) _).
  intros u w. strip_truncations. apply read_product.
  Unshelve. all: exact _.
Defined.
Definition torsor_pi_isom : GroupIsomorphism (Pi1 [B,b]) G.
Proof.
  refine (Build_GroupIsomorphism _ _ torsor_pi_read _).
  pose (equ := torsor_loops G oE (equiv_tr 0 (b=b))^-1).
  refine (@isequiv_homotopic _ _ equ torsor_pi_read (equiv_isequiv equ) _).
  simple refine (Trunc_ind _ _). intro p.
  refine (ap (torsor_loops G) (eissect (equiv_tr 0 (b=b)) p) @ _).
  exact (carried p mon_unit)^%path.
Defined.
Definition turn_is_inverse (g:G) : torsor_pi_read (tr (torsor_turn G g))=inv g :=
  carried (torsor_turn G g) mon_unit @ turn_on_regular G g mon_unit @ grp_unit_l (inv g).
End Coordinates.
