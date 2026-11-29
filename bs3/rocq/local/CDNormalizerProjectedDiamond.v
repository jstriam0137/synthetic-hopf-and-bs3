From HoTT Require Import Basics Types Colimits.Pushout Cubical.PathSquare
  Homotopy.Suspension Homotopy.Join.Core Homotopy.HSpace Homotopy.HSpaceS1 Spaces.Spheres.
From Octonionic Require Import BRDiamond BRDiamondNaturality BRDiamondComposition
  BRMiddleDiamond BRImaginaryActions BRImaginaryDiamond QuaternionicImaginaroid.
Require CDRelativeSquareMap CDNormalizerPhaseReading CDProjectiveHopfWeyl HopfStage.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDNormalizerProjectedDiamond.
Module M:=CDRelativeSquareMap.CDRelativeSquareMap.
Module F:=CDNormalizerPhaseReading.CDNormalizerPhaseReading.
Local Notation C:=(Sphere@{Set} 1).
Local Notation m:=sgop_s1.
Local Notation j:=HopfStage.complex_conj.
Local Notation n:=HopfStage.complex_neg.
Definition angles:=((C*C)*(C*C))%type.
Definition square_at (t:angles):=PathSquare (merid (fst (fst t))) (merid (snd (fst t)))^
  (merid (fst (snd t))) (merid (snd (snd t)))^.
Definition framed:={t:angles & square_at t}.
Definition draw {U V:Type}(l:U->V->C):Join U V -> Susp C:=
  Join_rec (fun _=>North) (fun _=>South) (fun x y=>merid (l x y)).
Definition edge {U V:Type}(l:U->V->C)(x:U)(y:V):
  ap (draw l) (jglue x y)=merid (l x y):= Join_rec_beta_jglue _ _ _ x y.
Definition read_square {U V:Type}(l:U->V->C)(s:packed_diamond U V):framed.
Proof.
  destruct s as [[[a a'] [b b']] h].
  exact ((((l a b,l a' b'),(l a b',l a' b));
    map_oriented_square (draw l) (edge l a b) (edge l a' b') (edge l a b') (edge l a' b) h)).
Defined.
Definition send (t:C->C)(s:framed):framed.
Proof.
  destruct s as [[[a b][c d]] h].
  exact ((((t a,t b),(t c,t d));map_oriented_square (functor_susp t)
    (functor_susp_beta_merid t a) (functor_susp_beta_merid t b)
    (functor_susp_beta_merid t c) (functor_susp_beta_merid t d) h)).
Defined.
Section Composition.
Context `{Funext} {U V:Type} (a a':U)(b b':V)(d:Diamond a a' b b').
Local Definition prescribed (l:U->V->C) :=
  @exist ((U->Susp C)*(V->Susp C))%type
    (fun k=>forall w:U*V,(fst k)(fst w)=(snd k)(snd w))
    ((fun _=>North),(fun _=>South)) (fun w=>merid (l (fst w) (snd w))).
Local Definition same_reading (l:U->V->C)
  (t u:hfiber (@pushout_unrec (U*V) U V (Susp C) fst snd) (prescribed l)):
  BRDiamondComposition.extended a a' b b' d (prescribed l) t =
  BRDiamondComposition.extended a a' b b' d (prescribed l) u :=
  ap (BRDiamondComposition.extended a a' b b' d (prescribed l))
    (@path_contr _ (contr_map_isequiv (equiv_pushout_unrec fst snd (Susp C)) (prescribed l)) t u).
End Composition.
Section ReadMap.
Context `{Funext} {U V X Y:Type}(f:U->X)(g:V->Y)(l:X->Y->C).
Definition read_map (s:packed_diamond U V):
  read_square l (packed_map f g s)=read_square (fun a b=>l (f a) (g b)) s.
Proof.
  destruct s as [[[a a'] [b b']] d].
  apply (path_sigma' _ 1). cbn [read_square packed_map].
  pose (p:=fun x y=>functor_join_beta_jglue f g x y).
  pose (e:=fun x y=>edge l (f x) (g y)).
  pose (l':=fun x y=>l (f x) (g y)).
  pose (h:=fun t:U*V=>ap_compose (functor_join f g) (draw l) (jglue (fst t) (snd t)) @
    ap (ap (draw l)) (p (fst t) (snd t)) @ e (fst t) (snd t)).
  refine (M.compose (functor_join f g) (draw l) (p a b) (p a' b') (p a b') (p a' b)
    (e a b) (e a' b') (e a b') (e a' b) d @ _).
  refine ((BRDiamondComposition.action_on_edges a a' b b' d (draw l o functor_join f g)
    (prescribed l').2 h)^ @ _).
  refine (_ @ BRDiamondComposition.action_on_edges a a' b b' d (draw l')
    (prescribed l').2 (fun t=>edge l' (fst t) (snd t))).
  apply same_reading.
Defined.
End ReadMap.
Section ReadSusp.
Context `{Funext} {U V:Type}(l:U->V->C)(k:C->C).
Definition read_susp (s:packed_diamond U V):
  send k (read_square l s)=read_square (fun a b=>k (l a b)) s.
Proof.
  destruct s as [[[a a'] [b b']] d].
  apply (path_sigma' _ 1). cbn [read_square send].
  pose (e:=fun x y=>functor_susp_beta_merid k (l x y)).
  pose (l':=fun x y=>k (l x y)).
  pose (h:=fun t:U*V=>ap_compose (draw l) (functor_susp k) (jglue (fst t) (snd t)) @
    ap (ap (functor_susp k)) (edge l (fst t) (snd t)) @ e (fst t) (snd t)).
  refine (M.compose (draw l) (functor_susp k) (edge l a b) (edge l a' b')
    (edge l a b') (edge l a' b) (e a b) (e a' b') (e a b') (e a' b) d @ _).
  refine ((BRDiamondComposition.action_on_edges a a' b b' d (functor_susp k o draw l)
    (prescribed l').2 h)^ @ _).
  refine (_ @ BRDiamondComposition.action_on_edges a a' b b' d (draw l')
    (prescribed l').2 (fun t=>edge l' (fst t) (snd t))).
  apply same_reading.
Defined.
End ReadSusp.
Section Actual.
Context `{Univalence}.
Let ratio:=F.P.angle C C m (fun u=>isequiv_hspace_right_op u).
Let signed (x y:C):=ratio (n x) y.
Definition factor (a b c d:C):
  read_square ratio (packed_attached a b c d)=
    send (m (j (F.outer a b)))
      (read_square signed (packed_phase (m (j (F.inner a b)) (ratio c d)))).
Proof.
  pose (s:=packed_phase (phase_parameter circle_imaginaroid a b c d)).
  refine (ap (read_square ratio) (BRImaginaryDiamond.attach_phase a b c d)^ @
    read_map (first_phase_equiv a c) (second_phase_equiv b c) ratio s @ _).
  refine (ap (fun z=>read_square z s) (path_forall _ _ (fun x=>path_forall _ _ (F.longitude_read a b c x))) @ _).
  refine ((read_susp signed (m (j (F.outer a b))) s)^ @ _).
  exact (ap (fun z=>send (m (j (F.outer a b))) (read_square signed (packed_phase z)))
    (F.index_read a b c d)).
Defined.
End Actual.
End CDNormalizerProjectedDiamond.
