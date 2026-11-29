(** Normalization acts on full paths of raw operations with their translation
    equivalences. Its induced product comparison is the manuscript formula. *)
From HoTT Require Import Basics Types Pointed Homotopy.HSpace.Core Homotopy.IdentitySystems.
Require Import ChartChange.ChartTransport ChartChange.ChartChangeClient ChartChange.ManuscriptChartFormula.
Unset Allow StrictProp.
Local Open Scope pointed_scope.
Local Open Scope path_scope.

Section Raw.
  Context `{Univalence} (I : pType).
  Definition RawModel := {Y : pType & {m : I -> Y -> Y &
    (IsEquiv (m (point I)) * IsEquiv (fun i => m i (point Y)))%type}}.
  Definition RawArrow (s t : RawModel) := {a : s.1 <~>* t.1 &
    forall i y, a (s.2.1 i y) = t.2.1 i (a y)}.
  Definition raw_identity (s : RawModel) : RawArrow s s :=
    (pequiv_pmap_idmap; fun _ _ => 1).
  Local Definition raw_torsor (s : RawModel) : Contr {t : RawModel & RawArrow s t}.
  Proof.
    apply (Build_Contr _ (s; raw_identity s)).
    destruct s as [X [m [l r]]]. intros [[Y [n [l' r']]] [a h]].
    cbn in *. revert n l' r' h. revert a.
    equiv_intro (Build_Equiv _ _ (@pequiv_path X Y) _) p. destruct p.
    intros n l' r' h.
    revert l' r' h. intros l' r'. revert l' r'.
    assert (all : forall (h : forall i y, m i y = n i y)
      (ln : IsEquiv (n (point I))) (rn : IsEquiv (fun i => n i (point X))),
      ((X;(m;(l,r)));raw_identity (X;(m;(l,r)))) =
      ((X;(n;(ln,rn)));(pequiv_pmap_idmap;h)) :> {t : RawModel & RawArrow (X;(m;(l,r))) t}).
    { equiv_intro (equiv_path_forall11 m n)^-1%equiv q. destruct q. intros ln rn.
      destruct (path_ishprop l ln), (path_ishprop r rn). reflexivity. }
    intros ln rn h. exact (all h ln rn).
  Defined.
  Definition raw_path (s t : RawModel) : RawArrow s t <~> s = t :=
    equiv_path_from_contr s (RawArrow s) (raw_identity s) (raw_torsor s) t.
  Definition raw_compose {s t u : RawModel} (a : RawArrow s t) (b : RawArrow t u) :
    RawArrow s u := (b.1 o*E a.1; fun i x => ap b.1 (a.2 i x) @ b.2 i (a.1 x)).
  Definition model_normalize (s : RawModel) : HSpaceModel :=
    (s.1; orbit_hspace I s.1 s.2.1 (fst s.2.2) (snd s.2.2)).
  Definition formula_path {s t} (a : RawArrow s t) :
    model_normalize s = model_normalize t := ap model_normalize (raw_path s t a).

  Definition product_arrow (s t : HSpaceModel) := {a : s.1 <~>* t.1 &
    forall x y, a (@hspace_op _ s.2 x y) = @hspace_op _ t.2 (a x) (a y)}.
  Definition path_arrow {s t : HSpaceModel} (p : s = t) : product_arrow s t :=
    (model_map p; model_product p).
  Definition exact_formula {s t} (a : RawArrow s t) :
    product_arrow (model_normalize s) (model_normalize t) :=
    (a.1; manuscript_comparison I s.1 t.1 a.1 t.2.1 s.2.1 a.2
       (fst t.2.2) (snd t.2.2) (fst s.2.2) (snd s.2.2)).
  Definition path_yields_formula {s t} (p : s = t) :
    path_arrow (ap model_normalize p) = exact_formula ((raw_path s t)^-1 p).
  Proof.
    destruct p. apply (path_sigma' _ 1). apply path_forall11. intros x y.
    symmetry. apply manuscript_comparison_identity.
  Defined.
  Definition formula_readback {s t} (a : RawArrow s t) : path_arrow (formula_path a) = exact_formula a :=
    path_yields_formula (raw_path s t a) @ ap exact_formula (eissect (raw_path s t) a).

  Definition compose_raw_paths {s t u} (p : s = t) (q : t = u) :
    raw_compose ((raw_path s t)^-1 p) ((raw_path t u)^-1 q) = (raw_path s u)^-1 (p @ q).
  Proof.
    destruct p,q.
    assert (same : forall (a : s.1 ->* s.1) (u v : IsEquiv a)
      (h : forall i x, a (s.2.1 i x) = s.2.1 i (a x)),
      (Build_pEquiv a u;h) = (Build_pEquiv a v;h) :> RawArrow s s).
    { intros a u v h. destruct (path_ishprop u v). reflexivity. }
    apply same.
  Defined.
  Definition formula_path_compose {s t u} (a : RawArrow s t) (b : RawArrow t u) :
    formula_path a @ formula_path b = formula_path (raw_compose a b).
  Proof.
    unfold formula_path. refine ((ap_pp model_normalize _ _)^ @ _).
    apply (ap (ap model_normalize)).
    apply (equiv_inj (raw_path s u)^-1%equiv).
    exact ((compose_raw_paths (raw_path s t a) (raw_path t u b))^
      @ ap011 (@raw_compose s t u) (eissect (raw_path s t) a) (eissect (raw_path t u) b)
      @ (eissect (raw_path s u) (raw_compose a b))^).
  Defined.
End Raw.

(** Compatibility of both ways of composing three normalized chart paths.
    Evaluating this at the paths classified by raw_path includes all raw
    coordinate changes and keeps both unit paths in the codomain. *)
Definition three_chart_paths (I : pType) {s t u v : RawModel I}
  (p : s = t) (q : t = u) (r : u = v) :
  ap_pp (model_normalize I) (p @ q) r
     @ whiskerR (ap_pp (model_normalize I) p q) (ap (model_normalize I) r)
     @ concat_pp_p (ap (model_normalize I) p) (ap (model_normalize I) q) (ap (model_normalize I) r)
  = ap (ap (model_normalize I)) (concat_pp_p p q r)
     @ ap_pp (model_normalize I) p (q @ r)
     @ whiskerL (ap (model_normalize I) p) (ap_pp (model_normalize I) q r).
Proof. destruct p,q,r. reflexivity. Defined.

