From HoTT Require Import Basics Types Pointed Truncations HFiber Colimits.Pushout.
From HoTT.Spaces Require Import Spheres.
From HoTT.Universes Require Import TruncType.
Require Import ProjectivePlane CoverSpan FiniteOrbitDelooping.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.

Module QuaternionicMaximalTorus.
Section Pullback.
Context {B:pType} (P:pFam B) (ct:Contr (sig P)).

(** Transport in a family with contractible total space identifies the
    paths out of the basepoint with the fibers of the family. *)
Local Definition transport_equivalence (b:B) : (point B = b) <~> P b.
Proof.
  refine (Build_Equiv _ _ (fun p => transport P p (dpoint P)) _).
  apply isequiv_contr_map. intro y.
  exact (contr_equiv' _ (equiv_path_sigma P (point B;dpoint P) (b;y))^-1).
Defined.

Definition restrict_family {A:pType} (j:A ->* B) :
  pfiber j <~>* [{a:A & P (j a)},(point A;transport P (point_eq j)^ (dpoint P))].
Proof.
  snapply Build_pEquiv'.
  - exact (equiv_functor_sigma_id (fun a =>
      transport_equivalence (j a) oE equiv_path_inverse (j a) (point B))).
  - reflexivity.
Defined.

Definition fiber_of_truncated_vertex (A:pType) (j:pTr 2 A ->* B)
  (e:forall b,cover2_family A b <~> P (j b))
  (p:e (tr (point A)) (point A;1) = transport P (point_eq j)^ (dpoint P)) :
  pfiber j <~>* A.
Proof.
  refine (_^-1* o*E restrict_family j).
  snapply Build_pEquiv'.
  - exact (equiv_functor_sigma_id e oE equiv_fibration_replacement (@tr 2 A)).
  - exact (ap (fun v => (tr (point A);v)) p).
Defined.
End Pullback.

(** The classifying map of the projective-plane double cover is the
    projection of the family of joins over the component of Bool. *)
Definition double_cover : psphere 2 ->* real_projective_plane :=
  Build_pMap (fun x => (two_point_origin; ProjectivePlane.sphere_to_plane_fiber x)) 1.

Definition fiber_inclusion : double_cover ==*
  (pfib antipodal_cover_classifier o* projective_plane_double_cover).
Proof. reflexivity. Defined.

Definition truncated_cover : pTr 2 (psphere 2) ->* pTr 2 real_projective_plane :=
  Build_pMap (Trunc_functor 2 double_cover) 1.

Definition double_cover_set_fibers `{Univalence} : IsTruncMap 0 double_cover.
Proof.
  napply (istruncmap_compose 0 ProjectivePlane.sphere_to_plane_fiber
    (@exist _ plane_family two_point_origin)).
  - intros [Y y]. napply (istrunc_equiv_istrunc _
      (ProjectivePlane.fiber_inclusion_fiber plane_family two_point_origin Y y)^-1).
    assert (IsTrunc 1 two_point_sets) by (unfold two_point_sets; exact _).
    exact _.
  - intro x. apply istrunc_contr.
Defined.

Section Orbit.
  Universe u v. Constraint u < v.
  Local Notation RP := real_projective_plane@{u Set Set Set Set Set Set Set Set Set Set}.
  Context `{Univalence} {X Y Z W : Type@{u}} (f:X->Y) (g:X->Z)
    (tf:IsTruncMap 1 f) (tg:IsTruncMap 1 g)
    (l:Pushout@{u u u u} f g -> RP) (r:Pushout f g -> W)
    (ly:IsTruncMap 1 (l o pushl)) (lz:IsTruncMap 1 (l o pushr))
    (ry:IsTruncMap 1 (r o pushl)) (rz:IsTruncMap 1 (r o pushr)).
  Let B := orbit_diagram_base@{u v} f g tf tg l r.
  Let P := orbit_diagram_family f g tf tg l r ly lz ry rz.
  Context (ct:Contr (Pushout l r)).
  Let contract : Contr (sig P) :=
    @contr_equiv' _ _ (orbit_diagram_total f g tf tg l r ly lz ry rz)^-1 ct.

  Definition plane_vertex : pTr 2 RP ->* B := Build_pMap pushl 1.
  Definition torus : pTr 2 (psphere 2) ->* B :=
    plane_vertex o* truncated_cover.

  Definition plane_vertex_fiber : pfiber plane_vertex <~>* RP.
  Proof.
    refine (fiber_of_truncated_vertex P contract RP plane_vertex (fun _=>equiv_idmap _) _).
    reflexivity.
  Defined.

  Definition torus_fiber : pfiber torus <~>* psphere 2.
  Proof.
    simple refine (fiber_of_truncated_vertex P contract (psphere 2) torus _ _).
    - exact (cover2_equiv double_cover
        (fun y=>@istrunc_succ 0 _ (double_cover_set_fibers y))).
    - reflexivity.
  Defined.

  Definition at_delooping :
    {j:pTr 2 RP ->* (orbit_diagram_delooping f g tf tg l r ly lz ry rz ct).1 &
      prod (pfiber j <~>* RP) (pfiber (j o* truncated_cover) <~>* psphere 2)} :=
    (plane_vertex; (plane_vertex_fiber, torus_fiber)).
End Orbit.
End QuaternionicMaximalTorus.
