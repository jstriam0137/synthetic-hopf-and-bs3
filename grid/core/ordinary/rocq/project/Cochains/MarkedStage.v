(** Comparing two suspension charts after mapping their excision squares
    to the same pullback. The overlap homotopy can be prescribed on the
    constants solely in terms of the observed end points. *)
From HoTT Require Import Basics Types Limits.Pullback Homotopy.Suspension.
From SyntheticHopf Require Import Cochains.MarkedSeam Cochains.SuspensionMeridians.
Local Open Scope path_scope.

Section Observation.
  Context {L R I:Type} (i:L->I) (j:R->I).
  Record marks (Z P:Type) := {
    marked_end:P->Pullback i j;
    marked_equator:(Z->P)->I;
    marked_constant:forall p,marked_equator (fun _=>p)=i (marked_end p).1
  }.
  Arguments marked_end {_ _} _ _.
  Arguments marked_equator {_ _} _ _.
  Arguments marked_constant {_ _} _ _.
  Definition read_marks `{Funext} {Z P} (G:marks Z P) (f:Susp Z->P) : Pullback i j :=
    glue_marked i j (marked_end G (f North)) (marked_end G (f South))
      (marked_constant G (f North)) (marked_constant G (f South))
      (ap (marked_equator G) (Cochains.SuspensionMeridians.meridian_path f)).
  Context {Z P Q} (G:marks Z P) (K:marks Z Q) (a:P->Q)
    (ends:forall p,marked_end G p = marked_end K (a p)).
  Definition marked_value p :
    marked_equator G (fun _=>p)=marked_equator K (fun _=>a p) :=
    (marked_constant G p @ ap (fun z:Pullback i j=>i z.1) (ends p))
      @ (marked_constant K (a p))^.
  Definition marked_stage_natural `{Funext}
    (w:forall t,marked_equator G t = marked_equator K (a o t))
    (wc:forall p,w (fun _=>p)=marked_value p) (f:Susp Z->P) :
    read_marks G f=read_marks K (a o f).
  Proof.
    refine (change_marks i j (ends _) (ends _) _ _ _ _ _ _ _ _ (wc _) (wc _) _).
    refine (concat_Ap w (Cochains.SuspensionMeridians.meridian_path f) @ _).
    refine (1 @@ (ap_compose (fun t=>a o t) (marked_equator K) _ @ _)).
    exact (ap (ap (marked_equator K)) (Cochains.SuspensionMeridians.meridian_post a f)).
  Defined.
End Observation.

Section Image.
  Context {L R I L' R' I':Type} (i:L->I) (j:R->I)
    (i':L'->I') (j':R'->I') (h:I->I') (k:L->L') (l:R->R')
    (p:i' o k==h o i) (q:j' o l==h o j).
  Local Notation image := (functor_pullback i j i' j' h k l p q).
  Context {Z P:Type} (r:P->Pullback i j) (e:(Z->P)->I)
    (c:forall x,e (fun _=>x)=i (r x).1).
  Definition image_marks : marks i' j' Z P :=
    Build_marks i' j' Z P (image o r) (h o e)
      (fun x=>ap h (c x) @ (p (r x).1)^).
  Local Definition raw_span `{Funext} (f:Susp Z->P) : Pullback i j :=
    let u:=r (f North) in let v:=r (f South) in
    (u.1; v.2.1; (c (f North))^ @
      (ap e (Cochains.SuspensionMeridians.meridian_path f) @ (v.2.2^ @ (c (f South))^)^)).
  Definition image_reads `{Funext} (f:Susp Z->P) :
    image (raw_span f)=read_marks i' j' image_marks f.
  Proof.
    refine (ap image (chart_marks i j (r _) (r _) (c _) (c _) _) @ _).
    refine (map_marks i j i' j' h k l p q (r _) (r _) (c _) (c _) _ @ _).
    exact (ap (glue_marked i' j' _ _ _ _) (ap_compose e h _)^).
  Defined.
End Image.
