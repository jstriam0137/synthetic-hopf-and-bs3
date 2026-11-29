From HoTT Require Import Basics Types Pointed Truncations HFiber Colimits.Pushout.
From HoTT.Spaces Require Import Spheres.
Require Import ProjectivePlane CoverSpan FiniteOrbitDelooping.
Require QuaternionicMaximalTorus.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module MaximalTorusFiberInclusion.
Import QuaternionicMaximalTorus.QuaternionicMaximalTorus.
Definition reindex_fiber {A B C:pType} (j:A ->* B) (e:C <~>* A) :
  pfiber (j o* e) <~>* pfiber j :=
  @pequiv_pfiber _ _ _ _ (j o* e) j e pequiv_pmap_idmap (pmap_postcompose_idmap _).

Definition reindex_projection {A B C:pType} (j:A ->* B) (e:C <~>* A)
  (z:pfiber (j o* e)) :
  pfib j (reindex_fiber j e z) = e (pfib (j o* e) z) := 1.

Section Restriction.
Context {B A : pType} (P:pFam B)(ct:Contr (sig P))(j:pTr 2 A ->* B)
  (e:forall b,cover2_family A b <~> P (j b))
  (p:e (tr (point A)) (point A;1) = transport P (point_eq j)^ (dpoint P)).

(** Under the sphere-fiber equivalence, the map out of the fiber is
    the original truncation unit. *)
Definition truncation_coordinate (z:pfiber j) :
  tr (fiber_of_truncated_vertex
    P ct A j e p z) = (pfib j) z.
Proof.
  pose (total := equiv_functor_sigma_id e oE equiv_fibration_replacement (@tr 2 A)).
  exact (ap pr1 (eisretr total (restrict_family P ct j z))).
Defined.
End Restriction.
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


  Definition with_coordinates :
    { d : {j:pTr 2 RP ->* (orbit_diagram_delooping f g tf tg l r ly lz ry rz ct).1 &
           prod (pfiber j <~>* RP) (pfiber (j o* truncated_cover) <~>* psphere 2)} &
      prod (forall z, tr (fst d.2 z) = (pfib d.1) z)
        (forall z, tr (snd d.2 z) = (pfib (d.1 o* truncated_cover)) z)}.
  Proof.
    exists (at_delooping f g tf tg l r ly lz ry rz ct).
    split; intro z.
    - exact (truncation_coordinate P contract
        (plane_vertex f g tf tg l r)
        (fun _ => equiv_idmap _) 1 z).
    - exact (truncation_coordinate P contract (torus f g tf tg l r)
        (cover2_equiv double_cover
          (fun y=>@istrunc_succ 0 _ (double_cover_set_fibers y))) 1 z).
  Defined.
End Orbit.
End MaximalTorusFiberInclusion.
