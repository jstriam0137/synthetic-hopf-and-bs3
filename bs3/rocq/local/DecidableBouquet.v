From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Spaces.List Require Import Core Theory Paths.
Local Open Scope path_scope.
Local Open Scope list_scope.
Local Set Universe Minimization ToSet.

(** A word is a stack of signed letters. Pushing an inverse to the top
    letter pops it, so every generator acts by an equivalence. *)
Module DecidableBouquet.
Section Words.
Context `{Funext} {E:Set} `{DecidablePaths E}.
Local Notation letter := (E + E)%type.
Local Instance decide_letter : DecidablePaths letter := @decidablepaths_sum E E H0 H0.
Definition reverse (c:letter) : letter := match c with inl e=>inr e | inr e=>inl e end.
Definition reverse_twice c : reverse (reverse c)=c := match c with inl _=>1 | inr _=>1 end.
Definition fits (c:letter)(s:list letter) :=
  match s with nil=>Unit | cons z _=> (reverse c=z -> Empty) end.
Fixpoint reduced (s:list letter) : Type :=
  match s with nil=>Unit | cons z t=>(fits z t * reduced t)%type end.
Local Instance prop_fits c s : IsHProp (fits c s).
Proof. destruct s; cbn; exact _. Defined.
Local Instance prop_reduced s : IsHProp (reduced s).
Proof. induction s; cbn; exact _. Defined.
Definition word := {s:list letter & reduced s}.
Definition empty : word := (nil;tt).
Definition push (c:letter)(s:word)(h:fits c s.1):word := (cons c s.1;(h,s.2)).
Definition step (c:letter)(s:word) : word.
Proof.
  destruct s as [[|x xs] h].
  - exact (cons c nil;(tt,tt)).
  - destruct (dec_paths (reverse c) x) as [p|n].
    + exact (xs;snd h).
    + exact (cons c (cons x xs);(n,h)).
Defined.
Definition push_step c s (h:fits c s.1): step c s=push c s h.
Proof.
  apply path_sigma_hprop. destruct s as [[|x xs] m]; [reflexivity|].
  cbn [step]. destruct (dec_paths (reverse c) x) as [p|n]; [destruct (h p)|reflexivity].
Defined.
Definition pop_step c s (h:fits c s.1): step (reverse c) (push c s h)=s.
Proof.
  apply path_sigma_hprop. cbn [step push].
  destruct (dec_paths (reverse (reverse c)) c) as [p|n]; [reflexivity|destruct (n (reverse_twice c))].
Defined.
Definition step_inverse (c:letter)(s:word) : step (reverse c) (step c s)=s.
Proof.
  destruct s as [[|x xs] m].
  - refine (ap (step (reverse c)) (push_step c (nil;m) tt) @ pop_step c (nil;m) tt).
  - destruct (dec_paths (reverse c) x) as [p|n].
    + destruct p. pose (t:=((xs;snd m):word)).
      pose (h:=(fst m:fits (reverse c) t.1)).
      refine (ap (step (reverse c)) _ @ push_step (reverse c) t h @ _).
      * refine (ap (fun k=>step k _) (reverse_twice c)^ @ pop_step (reverse c) t h).
      * apply path_sigma_hprop. reflexivity.
    + pose (t:=((cons x xs;m):word)).
      exact (ap (step (reverse c)) (push_step c t n) @ pop_step c t n).
Defined.
Definition turn (e:E) : word <~> word :=
  equiv_adjointify (step (inl e)) (step (inr e)) (step_inverse (inr e)) (step_inverse (inl e)).
End Words.
Section PathRetract.
Context {X Y:Type} (f:X->Y)(g:Y->X)(s:g o f==idmap).
Definition pull {x x':X}(p:f x=f x') : x=x' := (s x)^ @ ap g p @ s x'.
Definition pull_ap {x x':X}(p:x=x'): pull (ap f p)=p.
Proof. destruct p. unfold pull. rewrite concat_p1. apply concat_Vp. Defined.
Definition retract_set (d:IsHSet Y):IsHSet X.
Proof.
  refine (@hset_axiomK X _). intros x p.
  exact ((pull_ap p)^ @ ap pull (@path_ishprop _ (@istrunc_paths _ (-1) d _ _) (ap f p) 1) @ pull_ap 1).
Defined.
End PathRetract.
Definition retract_groupoid {X Y:Type} (f:X->Y)(g:Y->X)(s:g o f==idmap)(d:IsTrunc 1 Y):IsTrunc 1 X.
Proof.
  apply istrunc_S. intros x y.
  exact (retract_set (@ap _ _ f x y) (pull f g s) (@pull_ap _ _ f g s x y) (@istrunc_paths _ 0 d _ _)).
Defined.

Section Bouquet.
Context `{Univalence} (E:Set) `{DecidablePaths E}.
Local Notation letter := (E + E)%type.
Definition bouquet := Coeq (@const E Unit tt) (@const E Unit tt).
Definition origin : bouquet := coeq tt.
Definition turn_path (e:E) : origin=origin := cglue e.
Definition dart (l:letter) : origin=origin := match l with inl e=>turn_path e | inr e=>(turn_path e)^ end.
Definition dart_reverse c : dart (reverse c)=(dart c)^.
Proof. destruct c as [e|e]; [reflexivity|exact (inv_V _)^]. Defined.
Fixpoint evaluate (z:list letter) : origin=origin :=
  match z with nil=>1 | cons c t=>evaluate t @ dart c end.
Definition evaluate_step c (w:@word E) :
  evaluate (step c w).1=evaluate w.1 @ dart c.
Proof.
  destruct w as [[|x xs] m]; [reflexivity|].
  cbn [step]. destruct (@dec_paths letter (@decide_letter E H0) (reverse c) x) as [p|n]; [|reflexivity].
  destruct p. cbn [evaluate pr1].
  rewrite dart_reverse. symmetry. apply concat_pV_p.
Defined.
Definition code : bouquet->Type :=
  @Coeq_rec _ _ (@const E Unit tt) (@const E Unit tt) Type (fun _=>@word E) (fun e=>path_universe (turn e)).
Definition code_beta e : ap code (turn_path e) = path_universe (turn e) :=
  @Coeq_rec_beta_cglue _ _ (@const E Unit tt) (@const E Unit tt) Type (fun _=>@word E) (fun u=>path_universe (turn u)) e.
Definition code_back e (z:@word E) : transport code (turn_path e)^ z=step (inr e) z.
Proof.
  refine (transport_compose idmap code (turn_path e)^ z @ _).
  refine (ap (fun p=>transport idmap p z) (ap_V code (turn_path e) @ ap inverse (code_beta e) @ (path_universe_V (turn e))^) @ _).
  apply transport_path_universe.
Defined.
Definition decode (y:bouquet):code y->origin=y.
Proof.
  revert y. refine (@Coeq_ind _ _ (@const E Unit tt) (@const E Unit tt)
    (fun y=>code y->origin=y) (fun z=>match z as z' return code (coeq z')-> origin=coeq z' with
                                         tt=>fun w=>evaluate w.1 end) _).
  intro e. apply path_forall. intro w. refine (transport_arrow _ _ _ @ transport_paths_r _ _ @ _).
  refine (whiskerR (ap (fun s:@word E=>evaluate s.1) (code_back e w) @ evaluate_step (inr e) w) _ @ _).
  apply concat_pV_p.
Defined.
Definition encode (y:bouquet)(p:origin=y) : code y := transport code p (@empty E).
Definition decode_encode (y:bouquet)(p:origin=y) : decode y (encode y p)=p.
Proof. destruct p. reflexivity. Defined.
Definition groupoid : IsTrunc 1 bouquet.
Proof.
  enough (forall y:bouquet,IsHSet (origin=y)) as from_origin.
  { apply istrunc_S. intros x y. revert x. snapply Coeq_ind_hprop. 1:exact _. intros []. apply from_origin. }
  snapply Coeq_ind_hprop. 1:exact _. intros [].
  apply (retract_set (encode origin) (decode origin) (decode_encode origin)).
  change (IsHSet (@word E)). unfold word.
  assert (he:IsHSet E) by exact _.
  assert (hl:IsHSet letter) by exact _.
  assert (hs:IsHSet (list letter)) by exact (@istrunc_list letter (-2) hl).
  pose proof (@prop_reduced _ E) as h. exact _.
Defined.
End Bouquet.
End DecidableBouquet.
