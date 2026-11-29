From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Colimits Require Import Coeq Pushout.
From HoTT.Spaces Require Import Circle Spheres.
Require Import FlagCells OrbitDimension SpinAxis SignedFlags.
Require OctahedralFrames.
Local Open Scope path_scope.

(** Elimination over a parametrized family of complexes. The indices
    include all choices of a tangent direction. Thus the dimension
    assumptions refer to the actual total spaces over the cell orbits. *)
Section Parametrized.
Context `{Univalence} {T : Type} {A B C : T -> Type}
  (f : forall t, A t -> B t) (g : forall t, A t -> C t)
  (Q : forall t, Pushout (f t) (g t) -> Type).
Local Definition left := {t : T & {b : B t & Q t (pushl b)}}.
Local Definition right := {t : T & {c : C t & Q t (pushr c)}}.
Local Definition seam := {t : T & {a : A t & Q t (pushr (g t a))}}.
Definition dimension_fiberwise_pushout (d : nat)
  (dl : dimension_at_most (S d) left) (dr : dimension_at_most (S d) right)
  (da : dimension_at_most d seam) :
  dimension_at_most (S d) {t : T & sig (Q t)}.
Proof.
  intros P c.
  pose (R := fun t x => forall w : Q t x, P (t;(x;w))).
  pose proof (dl (fun u : left => P (u.1;(pushl u.2.1;u.2.2))) (fun u => c _)) as l.
  pose proof (dr (fun u : right => P (u.1;(pushr u.2.1;u.2.2))) (fun u => c _)) as r.
  strip_truncations.
  pose (L := fun t (b : B t) (w : Q t (pushl b)) => l (t;(b;w))).
  pose (G := fun t (b : C t) (w : Q t (pushr b)) => r (t;(b;w))).
  pose (K := fun u : seam => transport (R u.1) (pglue u.2.1) (L u.1 (f u.1 u.2.1)) u.2.2
    = G u.1 (g u.1 u.2.1) u.2.2).
  pose proof (da K (fun u => @isconnected_paths _ (section_threshold d) _ (c _) _ _)) as m.
  strip_truncations. apply tr. intros [t [x w]].
  exact (Pushout_ind (R t) (L t) (G t) (fun a => path_forall _ _ (fun v => m (t;(a;v)))) x w).
Defined.
End Parametrized.

Section Graphs.
Context `{Univalence} {T : Type} {A B : T -> Type}
  (f g : forall t, A t -> B t) (Q : forall t, Coeq (f t) (g t) -> Type).
Local Definition nodes := {t : T & {b : B t & Q t (coeq b)}}.
Local Definition ends := {t : T & {a : A t & Q t (coeq (g t a))}}.
Definition dimension_fiberwise_coeq (d : nat)
  (dv : dimension_at_most (S d) nodes) (de : dimension_at_most d ends) :
  dimension_at_most (S d) {t : T & sig (Q t)}.
Proof.
  intros P c. pose (R := fun t x => forall w : Q t x, P (t;(x;w))).
  pose proof (dv (fun u : nodes => P (u.1;(coeq u.2.1;u.2.2))) (fun u => c _)) as h.
  strip_truncations. pose (v := fun t (b : B t) (w : Q t (coeq b)) => h (t;(b;w))).
  pose (K := fun u : ends => transport (R u.1) (cglue u.2.1) (v u.1 (f u.1 u.2.1)) u.2.2
    = v u.1 (g u.1 u.2.1) u.2.2).
  pose proof (de K (fun u => @isconnected_paths _ (section_threshold d) _ (c _) _ _)) as m.
  strip_truncations. apply tr. intros [t [x w]].
  exact (Coeq_ind (R t) (v t) (fun a => path_forall _ _ (fun z => m (t;(a;z)))) x w).
Defined.
End Graphs.

Section Flags.
Context `{Univalence} {T : Type} (F : T -> FlagPresentation) (Q : forall t, flag_realization (F t) -> Type).
Definition corner_frames := {t : T & {v : flag_vertex (F t) & Q t (pushl (coeq v))}}.
Definition edge_frames := {t : T & {e : flag_edge (F t) & Q t (pushl (coeq (flag_tgt (F t) e)))}}.
Definition face_frames := {t : T & {a : flag_triangle (F t) & Q t (pushr a)}}.
Local Definition boundary_frames :=
  {t : T & {u : flag_triangle (F t) * Circle & Q t (pushr (fst u))}}.
Local Definition boundary_circle : (face_frames * Circle)%type <~> boundary_frames.
Proof.
  snapply equiv_adjointify.
  - intros [[t [a q]] x]. exact (t;((a,x);q)).
  - intros [t [[a x] q]]. exact ((t;(a;q)),x).
  - intros [t [[a x] q]]. reflexivity.
  - intros [[t [a q]] x]. reflexivity.
Defined.
Definition dimension_flag_frames (dv : dimension_at_most 3 corner_frames)
  (de : dimension_at_most 2 edge_frames) (df : dimension_at_most 1 face_frames) :
  dimension_at_most 3 {t : T & sig (Q t)}.
Proof.
  apply (dimension_fiberwise_pushout (fun t => FlagCells.boundary_loop (F t))
    (fun t => @fst (flag_triangle (F t)) Circle) Q 2).
  - apply (dimension_fiberwise_coeq (fun t => flag_src (F t)) (fun t => flag_tgt (F t))
        (fun t x => Q t (pushl x)) 2 dv de).
  - exact (dimension_succ 2 _ (dimension_succ 1 _ df)).
  - apply (dimension_equiv 2 boundary_circle). intros P c.
    apply (Trunc_functor (-1) (fun (s : forall (w : face_frames) (z : Circle), P (w,z)) u => s (fst u) (snd u))).
    apply df. intro w. exact (circle_sections_connected0 dimension_circle _ (fun z => c (w,z))).
Defined.
End Flags.
