(** Recover the cap cube from the unmarked column and the marked interchange.
    The physical reading may include a final change of its lower endpoint. *)
From HoTT Require Import Basics Types.
Require CDNormalizerAngularComposition.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerCapPasting.

Section Pasting.
Context {X Y Z X' Y' Z':Type}(f:X->Y)(g:Y->Z)(h:X->Z)
  (f':X'->Y')(g':Y'->Z')(h':X'->Z')(u:X->X')(v:Y->Y')(w:Z->Z')
  (c:forall x,g(f x)=h x)(c':forall x,g'(f' x)=h' x)
  (a:forall x,f'(u x)=v(f x))(b:forall y,g'(v y)=w(g y))
  (d:forall x,h'(u x)=w(h x)).
Context {x:X}{y:Y}{z:Z}(s:f x=y)(t:g y=z)(r:h x=z)
  {raw:g(f x)=h x}{upper:g'(f'(u x))=h'(u x)}
  {first:f'(u x)=v(f x)}{direct:h'(u x)=w(h x)}
  {corner:Y'}(unit:v y=corner)(image:g' corner=w z).

Definition cap
  (column:ap g s @ t=raw @ r)
  (computed:(ap g' (a x) @ b (f x)) @ ap w (c x)=c' (u x) @ d x)
  (raw_change:raw=c x)(upper_change:c'(u x)=upper)
  (first_slide:first=a x)(direct_slide:direct=d x)
  (physical:ap g' unit @ image=b y @ ap w t):
  ap g' ((first @ ap v s) @ unit) @ image=upper @ (direct @ ap w r).
Proof.
  rewrite first_slide,direct_slide,<-upper_change.
  refine (whiskerR (ap_pp g' (a x @ ap v s) unit) image @ concat_pp_p _ _ _ @
    whiskerL _ physical @ _).
  exact (CDNormalizerAngularComposition.CDNormalizerAngularComposition.paste
    f g h f' g' h' u v w c c' a b d s t r
    (column @ whiskerR raw_change r) computed).
Defined.
End Pasting.
(** At a single pole the normalizations of the source square and of its
    direct reading are only needed at that square. *)
Section Pole.
Context {Y Z Y' Z':Type}(g:Y->Z)(G:Y'->Z')(v:Y->Y')(w:Z->Z')
 {y0 y:Y}{z0 z:Z}{y0':Y'}{z0':Z'}{corner:Y'}
 (s:y0=y)(t:g y=z)(r:z0=z)
 (disk:y0'=v y)(sphere:z0'=w z)(unit:v y=corner)(image:G corner=w z)
 (raw:g y0=z0)(upper:G y0'=z0')(column:ap g s @ t=raw @ r).

Definition at_pole
  (exterior:forall y,G(v y)=w(g y))
  (first:y0'=v y0)(direct:z0'=w z0)(lower:g y0=z0)(top:G y0'=z0')
  (computed:(ap G first @ exterior y0) @ ap w lower=top@direct)
  (raw_change:raw=lower)(upper_change:top=upper)
  (disk_slide:disk=first@ap v s)(sphere_slide:sphere=direct@ap w r)
  (physical:ap G unit @ image=exterior y@ap w t):
  ap G (disk @ unit) @ image=upper @ sphere.
Proof.
  rewrite disk_slide,sphere_slide.
  exact (@cap Unit Y Z Unit Y' Z' (fun _=>y0) g (fun _=>z0)
     (fun _=>y0') G (fun _=>z0') idmap v w
     (fun _=>lower) (fun _=>top) (fun _=>first) exterior (fun _=>direct)
     tt y z s t r raw upper first direct corner unit image
     column computed raw_change upper_change 1 1 physical).
Defined.
End Pole.
End CDNormalizerCapPasting.
