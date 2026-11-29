(** A cube between two squares whose four side faces are free. Evaluation at one corner is an equivalence. *)
From HoTT Require Import Basics Types.
From HoTT.Cubical Require Import DPath PathSquare PathCube.
Local Open Scope path_scope.

Record CubeCylinder {A : Type}
  {a00 a10 a01 a11 b00 b10 b01 b11 : A}
  {al : a00 = a10} {ar : a01 = a11}
  {atop : a00 = a01} {ab : a10 = a11}
  {bl : b00 = b10} {br : b01 = b11}
  {bt : b00 = b01} {bb : b10 = b11}
  (sa : PathSquare al ar atop ab) (sb : PathSquare bl br bt bb) := {
  cylinder_vertex00 : a00 = b00;
  cylinder_vertex10 : a10 = b10;
  cylinder_vertex01 : a01 = b01;
  cylinder_vertex11 : a11 = b11;
  cylinder_top : PathSquare al bl cylinder_vertex00 cylinder_vertex10;
  cylinder_bottom : PathSquare ar br cylinder_vertex01 cylinder_vertex11;
  cylinder_front : PathSquare atop bt cylinder_vertex00 cylinder_vertex01;
  cylinder_back : PathSquare ab bb cylinder_vertex10 cylinder_vertex11;
  cylinder_cube : PathCube sa sb cylinder_top cylinder_bottom cylinder_front cylinder_back
}.

Definition cube_cylinder_pack {A : Type}
  {a00 a10 a01 a11 b00 b10 b01 b11 : A}
  {al : a00 = a10} {ar : a01 = a11}
  {atop : a00 = a01} {ab : a10 = a11}
  {bl : b00 = b10} {br : b01 = b11}
  {bt : b00 = b01} {bb : b10 = b11}
  {sa : PathSquare al ar atop ab} {sb : PathSquare bl br bt bb}
  {p00 : a00 = b00} {p10 : a10 = b10}
  {p01 : a01 = b01} {p11 : a11 = b11}
  {st : PathSquare al bl p00 p10} {sbottom : PathSquare ar br p01 p11}
  {sf : PathSquare atop bt p00 p01} {sback : PathSquare ab bb p10 p11}
  (c : PathCube sa sb st sbottom sf sback) : CubeCylinder sa sb :=
  {| cylinder_vertex00 := p00; cylinder_vertex10 := p10;
     cylinder_vertex01 := p01; cylinder_vertex11 := p11;
     cylinder_top := st; cylinder_bottom := sbottom;
     cylinder_front := sf; cylinder_back := sback; cylinder_cube := c |}.

Section CubeCylinderCornerEquivalence.
Context {A : Type}
  {a00 a10 a01 a11 b00 b10 b01 b11 : A}
  {al : a00 = a10} {ar : a01 = a11}
  {atop : a00 = a01} {ab : a10 = a11}
  {bl : b00 = b10} {br : b01 = b11}
  {bt : b00 = b01} {bb : b10 = b11}
  (sa : PathSquare al ar atop ab)
  (sb : PathSquare bl br bt bb).

Definition cube_cylinder_from_corner_path
  (p : a00 = b00) : CubeCylinder sa sb.
Proof.
  destruct sa, sb, p.
  exact (cube_cylinder_pack (idcube _)).
Defined.

End CubeCylinderCornerEquivalence.

Section CubeCylinderCornerEquivalenceLaws.
Context {A : Type}
  {a00 a10 a01 a11 b00 b10 b01 b11 : A}
  {al : a00 = a10} {ar : a01 = a11}
  {atop : a00 = a01} {ab : a10 = a11}
  {bl : b00 = b10} {br : b01 = b11}
  {bt : b00 = b01} {bb : b10 = b11}
  (sa : PathSquare al ar atop ab)
  (sb : PathSquare bl br bt bb).

Definition cube_cylinder_from_corner_path_beta
  (p : a00 = b00)
  : cylinder_vertex00 sa sb (cube_cylinder_from_corner_path sa sb p) = p.
Proof.
  destruct sa, sb, p.
  reflexivity.
Defined.

Definition cube_cylinder_from_corner_path_eta
  (k : CubeCylinder sa sb)
  : cube_cylinder_from_corner_path sa sb (cylinder_vertex00 sa sb k) = k.
Proof.
  destruct k as [p00 p10 p01 p11 st sbottom sf sback cube].
  destruct cube.
  reflexivity.
Defined.

Definition equiv_cube_cylinder_corner
  : CubeCylinder sa sb <~> (a00 = b00).
Proof.
  refine (equiv_adjointify (cylinder_vertex00 sa sb)
    (cube_cylinder_from_corner_path sa sb)
    cube_cylinder_from_corner_path_beta
    cube_cylinder_from_corner_path_eta).
Defined.

Definition cube_cylinder_corner_reflects
  (k0 k1 : CubeCylinder sa sb)
  (p : cylinder_vertex00 sa sb k0 = cylinder_vertex00 sa sb k1)
  : k0 = k1 :=
  (cube_cylinder_from_corner_path_eta k0)^
  @ ap (cube_cylinder_from_corner_path sa sb) p
  @ cube_cylinder_from_corner_path_eta k1.

End CubeCylinderCornerEquivalenceLaws.

Definition cube_cylinder_concat {A : Type}
  {a00 a10 a01 a11 b00 b10 b01 b11 c00 c10 c01 c11 : A}
  {al : a00 = a10} {ar : a01 = a11}
  {atop : a00 = a01} {ab : a10 = a11}
  {bl : b00 = b10} {br : b01 = b11}
  {bt : b00 = b01} {bb : b10 = b11}
  {cl : c00 = c10} {cr : c01 = c11}
  {ct : c00 = c01} {cb : c10 = c11}
  {sa : PathSquare al ar atop ab} {sb : PathSquare bl br bt bb}
  {sc : PathSquare cl cr ct cb}
  (first : CubeCylinder sa sb) (second : CubeCylinder sb sc) : CubeCylinder sa sc.
Proof.
  destruct first as [p00 p10 p01 p11 st sbottom sf sback c1].
  destruct second as [q00 q10 q01 q11 tt tbottom tf tback c2].
  exact (cube_cylinder_pack (cu_concat_lr c1 c2)).
Defined.

(** The corner equivalence sends pasting to path concatenation. *)
Definition cube_cylinder_concat_corner {A : Type}
  {a00 a10 a01 a11 b00 b10 b01 b11 c00 c10 c01 c11 : A}
  {al : a00 = a10} {ar : a01 = a11}
  {atop : a00 = a01} {ab : a10 = a11}
  {bl : b00 = b10} {br : b01 = b11}
  {bt : b00 = b01} {bb : b10 = b11}
  {cl : c00 = c10} {cr : c01 = c11}
  {ct : c00 = c01} {cb : c10 = c11}
  {sa : PathSquare al ar atop ab} {sb : PathSquare bl br bt bb}
  {sc : PathSquare cl cr ct cb}
  (first : CubeCylinder sa sb) (second : CubeCylinder sb sc) : cylinder_vertex00 sa sc (cube_cylinder_concat first second)
  = cylinder_vertex00 sa sb first @ cylinder_vertex00 sb sc second.
Proof.
  destruct first, second.
  reflexivity.
Defined.

Section CubeCylinderHomotopyComposition.
Context `{Funext}.
Context {A B : Type}
  {a00 a10 a01 a11 : A}
  {al : a00 = a10} {ar : a01 = a11} {atop : a00 = a01} {ab : a10 = a11}
  (s : PathSquare al ar atop ab).

(** Composition acts on the entire naturality cube, including its faces and vertex paths. *)
Definition cube_cylinder_naturality_concat (f g k : A -> B)
  (h : f == g) (j : g == k)
  : cube_cylinder_concat (cube_cylinder_pack (sq_ap_nat f g h s))
      (cube_cylinder_pack (sq_ap_nat g k j s))
    = cube_cylinder_pack (sq_ap_nat f k (fun x => h x @ j x) s).
Proof.
  revert g h k j.
  srapply (equiv_path_ind (fun g => equiv_apD10 (fun _ : A => B) f g)).
  intros k j; revert k j.
  srapply (equiv_path_ind (fun k => equiv_apD10 (fun _ : A => B) f k)).
  destruct s; reflexivity.
Defined.

(** A pointwise square of homotopies gives a commuting square of complete cylinders. *)
Definition cube_cylinder_naturality_homotopy_square
  (f0 f1 g0 g1 : A -> B)
  (u : f0 == f1) (v0 : f0 == g0) (v1 : f1 == g1) (u' : g0 == g1)
  (h : forall x, u x @ v1 x = v0 x @ u' x)
  : cube_cylinder_concat (cube_cylinder_pack (sq_ap_nat f0 f1 u s))
      (cube_cylinder_pack (sq_ap_nat f1 g1 v1 s))
    = cube_cylinder_concat (cube_cylinder_pack (sq_ap_nat f0 g0 v0 s))
      (cube_cylinder_pack (sq_ap_nat g0 g1 u' s)).
Proof.
  refine (cube_cylinder_naturality_concat f0 f1 g1 u v1 @ _).
  refine (_ @ (cube_cylinder_naturality_concat f0 g0 g1 v0 u')^).
  exact (ap (fun k : f0 == g1 => cube_cylinder_pack (sq_ap_nat f0 g1 k s))
    (path_forall _ _ h)).
Defined.

End CubeCylinderHomotopyComposition.
