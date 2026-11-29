From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Colimits Require Import Coeq Pushout.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import EMSpace.
From HoTT.Spaces Require Import Circle.
From HoTT.Spaces.Finite Require Import Finite.
Require Import OrbitDimension MarkedDimension FlagCells FlagDimension OctahedralDimension ProjectivePlane.
Require FlagOrbits VertexLinkDimension FlagTopCochains.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.
Module FrameTopCohomology.
Module D:=OctahedralDimension.OctahedralDimension.
Module F:=D.F.
Module W:=D.W.
Module R:=D.R.
Module C:=FlagTopCochains.FlagTopCochains.
Definition overlap_dimension `{Univalence}:dimension_at_most 4 W.marked_overlap :=
 MarkedDimension.MarkedDimension.overlap_dimension VertexLinkDimension.VertexLinkDimension.octahedral_frame_dimension.
Definition pushout_dimension `{Univalence}(l:W.marked_overlap->real_projective_plane):dimension_at_most 5 (Pushout l W.forget_marks) :=
 MarkedDimension.MarkedDimension.pushout_dimension VertexLinkDimension.VertexLinkDimension.octahedral_frame_dimension l.

Section Markings.
Context `{Univalence} (M:R.base->Type)(fin:forall T,Finite (M T)).
Definition presentation (u:sig M):=F.presentation u.1.
Definition tangent (u:sig M):=D.direction u.1.
Local Definition cells (V:R.base->Type)(S:forall T,V T->Type):=
 {T:R.base & {v:V T & S T v}}.
Local Definition coordinates (V:R.base->Type)(S:forall T,V T->Type):
 {x:cells V S & M x.1} <~> {u:sig M & {v:V u.1 & S u.1 v}}.
Proof. snapply equiv_adjointify.
 - intros [[T [v s]] m]. exact ((T;m);(v;s)).
 - intros [[T m] [v s]]. exact ((T;(v;s));m).
 - intros [[T m] [v s]]. reflexivity.
 - intros [[T [v s]] m]. reflexivity.
Defined.
Local Definition cells_bound (V:R.base->Type)(S:forall T,V T->Type) (h:dimension_at_most 1 (cells V S)):
 dimension_at_most 1 {u:sig M & {v:V u.1 & S u.1 v}} :=
 dimension_equiv 1 (coordinates V S) (dimension_finite_cover 1 (fun x:cells V S=>M x.1) (fun x=>fin x.1) h).
Local Definition corner_dim:dimension_at_most 1 (corner_frames presentation tangent) :=
 cells_bound (fun t=>flag_vertex (F.presentation t)) (fun t v=>D.direction t (pushl (coeq v)))
 VertexLinkDimension.VertexLinkDimension.vertex_dimension.
Local Definition edge_dim:dimension_at_most 1 (edge_frames presentation tangent) :=
 cells_bound (fun t=>flag_edge (F.presentation t)) (fun t e=>D.direction t (pushl (coeq (flag_tgt (F.presentation t) e)))) D.edge_orbit_dimension.
Local Definition face_dim:dimension_at_most 1 (face_frames presentation tangent) :=
 cells_bound (fun t=>flag_triangle (F.presentation t)) (fun t i=>D.direction t (pushr i)) D.face_orbit_dimension.
Local Definition orbit_index: {x:sig F.chambers & M x.1}<~>C.regions presentation.
Proof. snapply equiv_adjointify.
 - intros [[T i] m]. exact ((T;m);i).
 - intros [[T m] i]. exact ((T;i);m).
 - intros [[T m] i]. reflexivity.
 - intros [[T i] m]. reflexivity.
Defined.
Definition chamber_indices:Finite (C.regions presentation) :=
 finite_equiv' _ orbit_index (@finite_sigma _ (fun x:sig F.chambers=>M x.1) F.finite_chamber_orbits (fun x=>fin x.1)).
Definition charts:merely (C.region_charts presentation tangent).
Proof.
 exact (@center _ (@finite_sections_connected _ _ chamber_indices (-1)
   (fun u=>Circle<~>C.region_fiber presentation tangent u)
   (fun u=>contr_inhabited_hprop _ (D.direction_circle u.1.1 (pushr u.2))))).
Defined.
Definition representatives (A:AbGroup)(c:C.region_charts presentation tangent)
 (f:C.total presentation tangent->K(A,3)):
 merely {a:C.regions presentation->A & C.realize presentation tangent A c a=f}:=
 C.complete presentation tangent A corner_dim edge_dim face_dim chamber_indices c f.
Definition cochain_presentation (A:AbGroup):merely {c:C.region_charts presentation tangent &
 forall f:C.total presentation tangent->K(A,3), merely {a:C.regions presentation->A & C.realize presentation tangent A c a=f}}.
Proof. refine (Trunc_functor (-1) (fun c=>(c;representatives A c)) charts). Defined.
End Markings.
End FrameTopCohomology.
