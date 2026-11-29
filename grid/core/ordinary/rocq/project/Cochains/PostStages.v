(** Change of coefficients in the same ordinary suspension chart. *)
From HoTT Require Import Basics Types Limits.Pullback Homotopy.Suspension.
From SyntheticHopf Require Import Cochains.SectionPost Cochains.RegionCovers Cochains.PostCovers
  Cochains.SuspensionStages Cochains.SuspensionDescent Cochains.SuspensionMeridians Cochains.MarkedSeam Cochains.MarkedStage Cochains.MarkedPost.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Local Unset Universe Polymorphism.

Section Stages.
  Context `{Funext} {C : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rank : C -> nat)
    (ident : forall p, le p p) (X Y : Type0) (f : X -> Y).
  Local Notation Reg := (DecidableRegion le).
  Local Notation sec A U := (region_sections17@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank A U : Type0).
  Local Definition post (U : Reg) : sec X U -> sec Y U :=
    post17 pr le weak rank (region_member U) f.
  Local Definition resX {U V : Reg} (j : region_inclusion U V) : sec X V -> sec X U :=
    restrict_region_sections17@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank X j.
  Local Definition resY {U V : Reg} (j : region_inclusion U V) : sec Y V -> sec Y U :=
    restrict_region_sections17@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank Y j.
  Local Notation sq A := (cover_square@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank A).
  Local Notation pb A := (cover_pullback@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank ident A).
  Local Notation stage A := (SuspensionStage pr le weak rank A).
  Local Notation chart A := (equiv_suspension_sections pr le weak rank ident A).
  Local Notation reference A := (stage_reference pr le weak rank A).
  Local Notation equator A := (stage_equator pr le weak rank A).
  Local Notation constant A := (stage_constant pr le weak rank A).
  Local Notation marks A := (stage_marks pr le weak rank A).

  Context {U : Reg} (W : BinaryRegionCover U) {Z P Q : Type0}
    (G : stage X W Z P) (K : stage Y W Z Q)
    (a : P -> Q) (ends : forall p, post U (reference X W Z P G p) = reference Y W Z Q K (a p)).
  Local Notation ix := (resX (cover_il W)).
  Local Notation jx := (resX (cover_ir W)).
  Local Notation iy := (resY (cover_il W)).
  Local Notation jy := (resY (cover_ir W)).
  Local Notation image := (post_cover_map pr le weak rank f W).

  Local Definition left_coefficient (s : sec X (cover_left W)) :=
    (coefficient_restriction pr le weak rank f (cover_il W) s)^.
  Local Definition right_coefficient (s : sec X (cover_right W)) :=
    (coefficient_restriction pr le weak rank f (cover_ir W) s)^.

  Definition post_stage_marks : Cochains.MarkedStage.marks@{Set Set Set Set Set Set} iy jy Z P :=
    image_marks@{Set Set Set Set Set Set Set Set Set Set} ix jx iy jy (post (cover_overlap W)) (post (cover_left W)) (post (cover_right W))
      left_coefficient right_coefficient
      (pullback_corec@{Set Set Set Set Set} (sq X W) o reference X W Z P G)
      (equator X W Z P G) (constant X W Z P G).
  Definition post_stage_ends p :
    marked_end@{Set Set Set Set Set Set} iy jy Z P post_stage_marks p = marked_end@{Set Set Set Set Set Set} iy jy Z Q (marks Y K) (a p) :=
    post_cover_natural pr le weak rank f W (reference X W Z P G p)
      @ ap (pullback_corec@{Set Set Set Set Set} (sq Y W)) (ends p).
  Definition post_stage_constant p :=
    marked_value@{Set Set Set Set Set Set Set Set} iy jy post_stage_marks (marks Y K) a post_stage_ends p.

  Definition post_stage_natural
    (w : forall t, post (cover_overlap W) (equator X W Z P G t) = equator Y W Z Q K (a o t))
    (wc : forall p, w (fun _ => p) = post_stage_constant p)
    (g : Susp@{Set} Z -> P)
    : post U (chart X G g) = chart Y K (a o g).
  Proof.
    apply (equiv_inj (equiv_ispullback@{Set Set Set Set Set Set} (sq Y W) (pb Y W))).
    refine ((post_cover_natural pr le weak rank f W (chart X G g))^ @ _).
    refine (ap image (stage_reads pr le weak rank ident X G g) @ _).
    refine (mapped_marks_reads@{Set Set Set Set Set Set Set Set Set Set Set Set} ix jx iy jy (post (cover_overlap W)) (post (cover_left W)) (post (cover_right W))
      left_coefficient right_coefficient (pullback_corec@{Set Set Set Set Set} (sq X W) o reference X W Z P G)
      (equator X W Z P G) (constant X W Z P G) g @ _).
    refine (marked_stage_natural@{Set Set Set Set Set Set Set Set Set Set} iy jy post_stage_marks (marks Y K) a
      post_stage_ends w wc g @ _).
    exact (stage_reads pr le weak rank ident Y K (a o g))^.
  Defined.
End Stages.

