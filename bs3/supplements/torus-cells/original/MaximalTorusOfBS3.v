From HoTT Require Import Basics Types Pointed Truncations HFiber Colimits.Pushout.
From HoTT.Spaces Require Import Spheres.
From HoTT.Algebra.AbGroups Require Import AbelianGroup Z.
From HoTT.Homotopy Require Import EMSpace.
From HoTT.Axioms Require Import Univalence.
Require Import ProjectivePlane FiniteOrbitDelooping TorusSource.
Require QuaternionicMaximalTorus MaximalTorusFiberInclusion SyntheticS3Delooping.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module MaximalTorusOfBS3.
Local Opaque orbit_diagram_delooping.

Local Definition certified := ltac:(
  let package := eval hnf in SyntheticS3Delooping.SyntheticS3Delooping.construction in
  lazymatch package with
  | @orbit_diagram_delooping ?ua ?X ?Y ?Z ?W ?f ?g ?tf ?tg ?l ?r ?ly ?lz ?ry ?rz ?ct =>
    exact (@MaximalTorusFiberInclusion.MaximalTorusFiberInclusion.with_coordinates ua X Y Z W f g tf tg l r ly lz ry rz ct)
  | _ => fail "the construction did not reduce to the orbit diagram"
  end).

Local Transparent orbit_diagram_delooping.
Local Definition data := certified.1.

Definition plane_inclusion : pTr 2 real_projective_plane ->* SyntheticS3Delooping.SyntheticS3Delooping.BS3 := data.1.
Definition plane_fiber : pfiber plane_inclusion <~>* real_projective_plane := fst data.2.
Definition sphere_torus : pTr 2 (psphere 2) ->* SyntheticS3Delooping.SyntheticS3Delooping.BS3 :=
  plane_inclusion o* QuaternionicMaximalTorus.QuaternionicMaximalTorus.truncated_cover.
Definition sphere_torus_fiber : pfiber sphere_torus <~>* psphere 2 := snd data.2.
Definition maximal_torus : K(abgroup_Z, 2) ->* SyntheticS3Delooping.SyntheticS3Delooping.BS3 := sphere_torus o* torus_source.
Local Definition change_source : pfiber maximal_torus <~>* pfiber sphere_torus :=
  MaximalTorusFiberInclusion.MaximalTorusFiberInclusion.reindex_fiber sphere_torus torus_source.
Definition maximal_torus_fiber : pfiber maximal_torus <~>* psphere 2 :=
  sphere_torus_fiber o*E change_source.

Definition plane_coordinate (z:pfiber plane_inclusion) :
  tr (plane_fiber z) = pfib plane_inclusion z := fst certified.2 z.
Definition sphere_coordinate (z:pfiber sphere_torus) :
  tr (sphere_torus_fiber z) = pfib sphere_torus z := snd certified.2 z.
Definition torus_coordinate (z:pfiber maximal_torus) :
  tr (maximal_torus_fiber z) = torus_source (pfib maximal_torus z) :=
  sphere_coordinate (change_source z) @
    MaximalTorusFiberInclusion.MaximalTorusFiberInclusion.reindex_projection sphere_torus torus_source z.
End MaximalTorusOfBS3.
