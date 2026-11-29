From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Suspension Spaces.Spheres.
From Octonionic Require Import BRDiamondNaturality.
Require CDCanonicalPanel CDRelativeSquareMap CDNormalizerGlobalPanel.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerConeFilling.
Local Notation I:=(Susp@{Set} Unit).
Section Interval.
Context (P:I->Type) {n:P North}{s:P South}.
Definition read (v:CDCanonicalPanel.CDCanonicalPanel.relative P n s):transport P (merid tt) n=s:=
  ap (transport P (merid tt)) (fst v.2)^ @ apD v.1 (merid tt) @ snd v.2.
Definition write (e:transport P (merid tt) n=s):CDCanonicalPanel.CDCanonicalPanel.relative P n s:=
  (Susp_ind P n s (fun k:Unit=>match k as j return transport P (merid j) n=s with tt=>e end);(1,1)).
Definition recovers `{Funext} (v:CDCanonicalPanel.CDCanonicalPanel.relative P n s):v=write(read v).
Proof.
  unfold read,write. destruct v as [f [en es]]. destruct en,es.
  pose (eta:=Susp_ind_eta_homotopic f).
  refine (@CDRelativeSquareMap.CDRelativeSquareMap.fixed_path _ I P North South (f North) (f South) (f;(1,1))
    (Susp_ind P (f North) (f South) (fun k=>apD f (merid k));(1,1)) eta 1 1 @ _).
  apply (ap (fun h=>((Susp_ind P (f North) (f South) h;(1,1)):CDCanonicalPanel.CDCanonicalPanel.relative P (f North) (f South)))).
  apply path_forall. intros []. cbn [read fst snd pr1 pr2 inverse ap].
  exact ((concat_1p _)^ @ (concat_p1 _)^).
Defined.
Definition read_inj `{Funext} (v w:CDCanonicalPanel.CDCanonicalPanel.relative P n s)(e:read v=read w):v=w:=
  recovers v @ ap write e @ (recovers w)^.
End Interval.
Section Sections.
Context `{Funext} {A:Type@{Set}}(P:Susp A->Type) {n:P North}{s:P South}.
Definition restrict_close (w:forall k:A,@CDCanonicalPanel.CDCanonicalPanel.relative I (fun i=>P (chamber_inclusion k i)) North South n s)
  (k:A):CDCanonicalPanel.CDCanonicalPanel.restrict P (CDCanonicalPanel.CDCanonicalPanel.close P w) k=w k.
Proof.
  refine (read_inj (fun i=>P (chamber_inclusion k i)) _ _ _).
  pose (h:=CDNormalizerGlobalPanel.CDNormalizerGlobalPanel.lift_read (chamber_inclusion k) P (CDCanonicalPanel.CDCanonicalPanel.close P w).1 North South (merid tt) (merid k)
    (functor_susp_beta_merid (fun _:Unit=>k) tt) @
    Susp_ind_beta_merid P n s (fun z=>CDCanonicalPanel.CDCanonicalPanel.lift_edge P z (w z)) k).
  exact (cancelL _ _ _ (cancelL _ _ _ h)).
Defined.
End Sections.
Definition canonical_panel `{Funext} {A:Type@{Set}}(k:A):
  CDCanonicalPanel.CDCanonicalPanel.restrict CDCanonicalPanel.CDCanonicalPanel.square (CDCanonicalPanel.CDCanonicalPanel.canonical A) k=CDCanonicalPanel.CDCanonicalPanel.send_panel k (center CDCanonicalPanel.CDCanonicalPanel.disk) :=
  restrict_close CDCanonicalPanel.CDCanonicalPanel.square (fun j=>CDCanonicalPanel.CDCanonicalPanel.send_panel j (center CDCanonicalPanel.CDCanonicalPanel.disk)) k.
End CDNormalizerConeFilling.
