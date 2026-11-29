From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Colimits Require Import Pushout.
From HoTT.Homotopy Require Import Suspension.
From HoTT.Spaces Require Import Circle.
Require Import EquatorPolygon PlaneCofiber.
Require OrthogonalPolePairs AxisPolygonOrientation SquareSemicircles.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module OrientedSquareOrbit.
Module P:=OrthogonalPolePairs.OrthogonalPolePairs.
Module R:=P.R.
Module A:=AxisPolygonOrientation.AxisPolygonOrientation.
Module S:=SquareSemicircles.SquareSemicircles.
Section Orbits.
Context `{Univalence}.
Definition marks:={T:R.base & R.vertices T}.
Definition axial (b:marks):=R.forget_sign b.1 b.2.
Definition sign (b:marks):R.signs b.1 (axial b):=(b.2;1).
Definition corner (b:marks):=square_corners (R.signs b.1) (axial b).
Definition side (b:marks):=square_sides (R.signs b.1) (axial b).
Definition dart (b:marks):=square_flags (R.signs b.1) (axial b).
Local Definition corners_as_pairs:sig corner <~> sig P.pair.
Proof.
  snapply equiv_adjointify.
  - intros [[t p] [[j n] [q h]]]. exists t, (p,q). exact (fun e=>n (h^ @ e^)).
  - intros [t [[p q] d]]. exists (t;p). unfold corner,square_corners.
    simple refine (@exist _ (fun j : SignedFlags.other_axis (R.axes t) (R.forget_sign t p)=>R.signs t j.1)
      (@exist _ (fun j:R.axes t=>j<>R.forget_sign t p) (R.forget_sign t q) (fun u=>d u^)) (q;1)).
  - intros [t [[p q] d]]. apply (ap (exist P.pair t)),path_sigma_hprop. reflexivity.
  - intros [[t p] [[j n] [q h]]]. change (R.forget_sign t q=j) in h. destruct h.
    apply (ap (exist corner (t;p))).
    apply (AxisPolygonPeriod.AxisPolygonPeriod.vertex_injective t (axial (t;p))). reflexivity.
Defined.
Local Instance corners_contr:Contr (sig corner):= @contr_equiv' _ _ corners_as_pairs^-1%equiv P.pairs_contractible.

Local Definition keep_true (V:Type):{p:V*Bool & snd p=true} <~> V.
Proof. snapply equiv_adjointify.
  - exact (fun p=>fst p.1).
  - exact (fun v=>((v,true);1)).
  - reflexivity.
  - intros [[v b] p]. destruct p. reflexivity.
Defined.
Local Definition positive_part {D V:Type}(e:D<~>V*Bool):
  {d:D & snd (e d)=true} <~> V :=
  keep_true V oE equiv_functor_sigma_pb (Q:=fun p:V*Bool=>snd p=true) e.
Local Definition sides_as_corners (b:marks):side b <~> corner b :=
  positive_part (A.corner_bit b.1 (axial b) (sign b)) oE
    (positive_part (A.edge_bit b.1 (axial b) (sign b)))^-1.
Local Instance sides_contr:Contr (sig side):=
  @contr_equiv' _ _ (equiv_functor_sigma_id sides_as_corners)^-1%equiv corners_contr.
Local Definition flag_pairing:{b:marks & corner b*Bool} <~> (sig corner * Bool).
Proof. snapply equiv_adjointify.
 - intros [m [c h]]. exact ((m;c),h).
 - intros [[m c] h]. exact (m;(c,h)).
 - intros [[m c] h]. reflexivity.
 - intros [m [c h]]. reflexivity.
Defined.
Local Definition equiv_snd_with_contr_corner:(sig corner * Bool) <~> Bool.
Proof. refine (equiv_adjointify snd (fun b=>(@center _ corners_contr,b)) (fun _=>1) _).
  intros [c b]. apply path_prod; [apply path_contr|reflexivity]. Defined.
Definition flags_bits:sig dart <~> Bool :=
  equiv_snd_with_contr_corner oE flag_pairing oE equiv_functor_sigma_id (fun m=>A.corner_bit m.1 (axial m) (sign m)).
Definition square_total : {b:marks & S.graph b.1 (axial b)} <~> Circle.
Proof.
  refine (PlaneCofiber.read_equiv oE _ oE equiv_sigma_pushout dart corner side
    (fun b=>A.corner_of b.1 (axial b)) (fun b=>@fst _ _) ).
  exact (equiv_pushout flags_bits (@equiv_contr_unit _ corners_contr) (@equiv_contr_unit _ sides_contr) (fun _=>1) (fun _=>1)).
Defined.
End Orbits.
End OrientedSquareOrbit.
