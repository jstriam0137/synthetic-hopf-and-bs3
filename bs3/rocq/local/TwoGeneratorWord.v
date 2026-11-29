From HoTT Require Import Basics Types.
From HoTT.Algebra.Groups Require Import Group.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Module TwoGeneratorWord.
Inductive word:=first | second | one | product (l r:word) | inverse (w:word).
Fixpoint value {G:Group}(a c:G)(w:word):G:=match w with
 | first=>a | second=>c | one=>mon_unit | product l r=>value a c l*value a c r
 | inverse v=>inv(value a c v) end.
Definition natural {G H:Group}(s:GroupHomomorphism G H)(a c:G)(w:word):
 s(value a c w)=value (s a) (s c) w.
Proof. induction w as [ | | | l pl r pr | w pw ]; cbn [value]; try reflexivity.
 - exact (grp_homo_unit s).
 - exact (grp_homo_op s _ _ @ ap011 (.*.) pl pr).
 - exact (grp_homo_inv s _ @ ap inv pw).
Defined.
Definition square w:=product w w.
Definition fourth w:=square (square w).
Definition binary:=product (square(product first second)) (inverse(fourth first)).
Definition axial_conjugate:=product (product(product second first)(inverse second)) first.
Definition axial_fourth:=product (square second)(inverse(fourth first)).
End TwoGeneratorWord.
