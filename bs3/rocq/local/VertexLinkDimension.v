From HoTT Require Import Basics Types Truncations.
Require Import FlagCells FlagDimension OrbitDimension OctahedralDimension.
Require OctahedralVertexStars FiniteVertexLinks EdgeOrbits.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module VertexLinkDimension.
Module S:=OctahedralVertexStars.OctahedralVertexStars.
Local Notation presentation:=S.F.presentation.
Local Notation base:=S.R.base.

(** Each marked rank vertex has its incident polygon as tangent circle.
    The total directed-edge and link-edge sets are finite over all
    markings and rotation torsors. *)
Definition vertex_dimension `{Univalence}: dimension_at_most 1 (corner_frames presentation S.D.direction).
Proof.
 pose (m:={t:base & flag_vertex (presentation t)}).
 assert (d:dimension_at_most 1 {u:m & S.link u.1 u.2}).
 { exact (FiniteVertexLinks.FiniteVertexLinks.link_dimension presentation S.simple S.vert_fin S.G.bool_finite
     EdgeOrbits.EdgeOrbits.finite_edge_orbits S.label S.code (fun T v=>fst (S.stars T v _ (S.code T v)))). }
 refine (dimension_equiv 1 (_ oE (equiv_sigma_assoc (fun T=>flag_vertex (presentation T))
  (fun u=>S.link u.1 u.2))^-1) d).
 exact (equiv_functor_sigma_id (fun T=>equiv_functor_sigma_id (S.direction T))).
Defined.

Definition octahedral_frame_dimension `{Univalence}:dimension_at_most 3 S.W.octahedral_frames :=
 S.D.dimension_from_vertices (dimension_succ 2 _ (dimension_succ 1 _ vertex_dimension)).
End VertexLinkDimension.
Print Assumptions VertexLinkDimension.octahedral_frame_dimension.
