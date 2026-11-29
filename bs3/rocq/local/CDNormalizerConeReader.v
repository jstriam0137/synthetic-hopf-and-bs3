(** A reading of a contractible cone is determined by the two pole
    values and its markings on the interval of meridians. *)
From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Join Homotopy.Suspension Spaces.Spheres.
From Octonionic Require Import BRDiamondNaturality.
Require CDRelativeSquareMap CDCanonicalPanel CDNormalizerWeightedEuler.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerConeReader.
Local Notation I:=(Susp@{Set} Unit).
Local Notation turn:=(susp_neg Unit).
Definition panels {X:Type}{n s:X}(r:I->n=s):=
  @CDCanonicalPanel.CDCanonicalPanel.relative I (fun i=>PathSquare (r North) (r South)^ (r i) (r (turn i))^) North South
    (sq_path 1) (sq_path (concat_pV _ @ (concat_pV _)^)).
Definition map_panel {X Y:Type}(f:X->Y){n s:X}(r:I->n=s)(t:I->f n=f s)
  (e:forall i,ap f (r i)=t i) (u:panels r):panels t :=
  CDRelativeSquareMap.CDRelativeSquareMap.act (fun i=>map_oriented_square f (e North) (e South) (e i) (e (turn i)))
    (map_vertical_cap f (e North) (e South)) (map_horizontal_cap f (e North) (e South)) u.

Section Classifier.
Context `{Funext} {X T:Type} `{Contr X} {n s:X}(r:I->n=s).
Let obs:={v:T*T & I->fst v=snd v}.
Let sigma:Susp I->X:=Susp_rec n s r.
Let observation (f:X->T):obs:=((f n,f s);fun i=>ap f (r i)).
Let observed:IsEquiv observation.
Proof.
  pose (e:=(equiv_Susp_rec I T) oE (equiv_precompose' (Build_Equiv _ _ sigma (isequiv_contr_contr sigma)) (C:=T))).
  refine (isequiv_homotopic' e _). intro f. apply (path_sigma' _ 1),path_forall. intro i.
  refine (ap_compose sigma f _ @ ap (ap f) (@Susp_rec_beta_merid I X n s r i)).
Defined.
Definition charts (z:obs):=
  {f:CDRelativeSquareMap.CDRelativeSquareMap.sections (fun _:X=>T) n s (fst z.1) (snd z.1) &
    forall i,CDNormalizerWeightedEuler.CDNormalizerWeightedEuler.mark f.1 (fst f.2) (snd f.2) (r i) (z.2 i)}.
Let native (f:X->T):charts (observation f):=((f;(1,1));fun _=>1).
Let extend (z:obs)(u:hfiber observation z):charts z:=transport charts u.2 (native u.1).
Let beta (f:X->T)(t:I->f n=f s)(h:(observation f).2=t):
  extend ((observation f).1;t) (f;path_sigma' _ 1 h)=((f;(1,1));apD10 h):>charts ((observation f).1;t).
Proof. destruct h. reflexivity. Defined.
Let lifts (z:obs)(u:charts z):{w:hfiber observation z & extend z w=u}.
Proof.
  destruct z as [[n' s'] t],u as [[f [en es]] h]. cbn [fst snd pr1 pr2] in *.
  destruct en,es. pose (p:=path_forall _ _ h).
  exists (f;@path_sigma' (T*T) (fun v=>I->fst v=snd v) (f n,f s) (f n,f s) _ _ 1 p).
  refine (beta f t p @ _).
  apply (ap (fun j=>((f;(1,1));j):charts ((f n,f s);t))),path_forall. intro i.
  exact (apD10_path_forall _ _ h i).
Defined.
Definition unique (z:obs)(a b:charts z):a=b :=
  (lifts z a).2^ @ ap (extend z)
    (@path_contr _ (contr_map_isequiv (Build_Equiv _ _ observation observed) z) (lifts z a).1 (lifts z b).1) @
    (lifts z b).2.
Definition chosen (z:obs):charts z:=
  extend z (@center _ (contr_map_isequiv (Build_Equiv _ _ observation observed) z)).
Definition action (z:obs)(a:charts z)(u:panels r):panels z.2.
Proof.
  destruct z as [[n' s'] t],a as [[f [en es]] h]. cbn [fst snd pr1 pr2] in *.
  destruct en,es. exact (map_panel f r t h u).
Defined.
Definition same (z:obs)(a b:charts z)(u:panels r):action z a u=action z b u:=
  ap (fun c=>action z c u) (unique z a b).
End Classifier.
Local Definition compose_cap {A B T:Type}(f:A->B)(g:B->T)(h:A->T)
  (v:forall x,g(f x)=h x){x0:A}{y0:B}{z0:T}
  (ef:f x0=y0)(eg:g y0=z0)(eh:h x0=z0)(w:v x0 @ eh=ap g ef @ eg)
  (x:A)(p:x=x0):v x @ (ap h p @ eh)=ap g (ap f p @ ef) @ eg.
Proof.
  revert x p. refine (paths_ind_r _ _ _). cbn [ap]. rewrite !concat_1p. exact w.
Defined.
Definition compose `{Funext} {X Y Z:Type}(f:X->Y)(g:Y->Z){x y:X}
  (r:I->x=y)(s:I->f x=f y)(t:I->g(f x)=g(f y))(a:forall i,ap f (r i)=s i)
  (b:forall i,ap g (s i)=t i)(u:panels r):
  map_panel g s t b (map_panel f r s a u)=
    map_panel (g o f) r t (fun i=>ap_compose f g (r i) @ ap (ap g) (a i) @ b i) u.
Proof.
  lazymatch goal with |- ?l = ?rr=>apply (CDRelativeSquareMap.CDRelativeSquareMap.fixed_path l rr (fun i=>CDRelativeSquareMap.CDRelativeSquareMap.compose f g (a North) (a South) (a i) (a (turn i))
    (b North) (b South) (b i) (b (turn i)) (u.1 i))) end.
  - exact (compose_cap _ _ _ _ _ _ _ (CDRelativeSquareMap.CDRelativeSquareMap.compose_vertical f g (a North) (a South) (b North) (b South))
      _ (fst u.2)).
  - exact (compose_cap _ _ _ _ _ _ _ (CDRelativeSquareMap.CDRelativeSquareMap.compose_horizontal f g (a North) (a South) (b North) (b South))
      _ (snd u.2)).
Defined.
End CDNormalizerConeReader.
