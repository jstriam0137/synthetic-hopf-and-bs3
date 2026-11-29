(** Solid rectangular grids over the ordinary certificate backend.
    Both the grid dimension and its subdivision are arbitrary. *)
From HoTT Require Import Basics Types HFiber Limits.Pullback Spaces.Nat.Core.
From SyntheticHopf Require Import Geometry.GridBoxes Cochains.GradedSections Carriers.OctonionCarrierCore
  Cochains.SectionRestriction Cochains.Regions Carriers.SectionPrincipal
  Cochains.SectionStageExcision.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Open Scope nat_scope.
Local Set Universe Minimization ToSet.

Global Instance in_box_hprop n (s : grid_cell n) (r : grid_box n)
  : IsHProp (in_box n s r).
Proof.
  induction n as [|k IH]; cbn; exact _.
Defined.

Global Instance proper_face_hprop n (s t : grid_cell n)
  : IsHProp (proper_face s t).
Proof. unfold proper_face, face. exact _. Defined.

Definition face_then_proper n (a b c : grid_cell n)
  (f : face a b) (g : proper_face b c) : proper_face a c.
Proof.
  split.
  - exact (box_downward n a b (cell_span n c) f (fst g)).
  - exact (lt_leq_lt_trans (face_dim_mono n a b f) (snd g)).
Defined.

Local Definition pullback_top_equiv {A L R I : Type}
  {f : A -> L} {h : A -> R} {l : L -> I} {r : R -> I}
  (p : l o f == r o h) (pb : IsPullback p) (er : IsEquiv r) : IsEquiv f.
Proof.
  refine (@isequiv_compose _ _ _ (pullback_corec p) pb pr1 _).
  refine (@isequiv_pr1_contr _ _ _). intro x.
  refine (contr_equiv' (hfiber r (l x)) _).
  apply equiv_functor_sigma_id. intro y. apply equiv_path_inverse.
Defined.

Section Boxes.
  Context `{Funext} (n : nat).
  Local Notation proper := (@proper_face n).
  Local Notation inclusive := (@face n).
  Local Definition weaken a b : proper a b -> inclusive a b := fst.
  Local Notation rank := (cell_dim n).
  Local Definition region (r : grid_box n) := fun s => in_box n s r.

  Definition box_constant (r : grid_box n) (X : Type0)
    := @const17 _ proper inclusive weaken rank (region r) X.

  Definition cell_constant_equiv (p : grid_cell n) (X : Type0)
    (bound : rank p < 17) : IsEquiv (box_constant (cell_span n p) X).
  Proof.
    refine (principal17 proper inclusive weaken rank (face_reflexive n)
      (face_then_proper n) (region (cell_span n p)) p
      (fun q f => f) (elementary_box_top n p) (fun q f => snd f)
      (fun q => decidable_proper_face n q p) X bound).
  Defined.

  Local Definition restrict_box {a b : grid_box n}
    (j : forall s, in_box n s a -> in_box n s b) (X : Type0)
    := @res17 _ proper inclusive weaken rank (region a) (region b) j X.

  Local Definition box_certificate_decision (r : grid_box n) p
    : Decidable (certificate inclusive (region r) p)
    := certificate_decision inclusive (region r) (face_reflexive n)
      (fun a b f u => box_downward n a b r f u) p (decidable_in_box n p r).

  Local Definition cut_certificate_cover {w l r t : grid_box n} (c : BoxCut w l r t)
    p (nl : certificate inclusive (region l) p -> Empty)
    (nr : certificate inclusive (region r) p -> Empty)
    (u : certificate inclusive (region w) p) : Empty.
  Proof.
    destruct (@cut_cover _ _ _ _ _ c p (u p (face_reflexive n p))) as [a|b].
    - exact (nl (fun q h => box_downward n q p l h a)).
    - exact (nr (fun q h => box_downward n q p r h b)).
  Defined.

  Definition box_split {w l r t : grid_box n} (c : BoxCut w l r t) (X : Type0)
    (cl : IsEquiv (box_constant l X)) (cr : IsEquiv (box_constant r X))
    (ct : IsEquiv (box_constant t X)) : IsEquiv (box_constant w X).
  Proof.
    pose (il := @seam_left _ _ _ _ _ c). pose (ir := @seam_right _ _ _ _ _ c).
    pose (lu := @cut_left _ _ _ _ _ c). pose (ru := @cut_right _ _ _ _ _ c).
    pose (p := excision17 proper inclusive weaken rank
      (region w) (region l) (region r) (region t) lu ru il ir
      (fun p l r q h => @seam_overlap _ _ _ _ _ c q (l q h) (r q h))
      (cut_certificate_cover c) (box_certificate_decision l) (box_certificate_decision r) X).
    pose (e := @cancelR_isequiv _ _ _ (box_constant r X) (restrict_box ir X) cr ct).
    pose (j := @pullback_top_equiv _ _ _ _ (restrict_box lu X) (restrict_box ru X)
      (restrict_box il X) (restrict_box ir X) _ p e).
    exact (@cancelL_isequiv _ _ _ (restrict_box lu X) (box_constant w X) j cl).
  Defined.

  Definition solid_box (r : grid_box n) (valid : valid_box n r)
    (bound : forall s, in_box n s r -> rank s < 17) (X : Type0)
    : IsEquiv (box_constant r X).
  Proof.
    pose (d := assemble_box n r valid). clearbody d. clear valid. revert bound.
    induction d as [p|w l r t c dl IHl dr IHr dt IHt]; intro b.
    - exact (cell_constant_equiv p X (b p (face_reflexive n p))).
    - apply (box_split c X).
      + exact (IHl (fun s u => b s (@cut_left _ _ _ _ _ c s u))).
      + exact (IHr (fun s u => b s (@cut_right _ _ _ _ _ c s u))).
      + exact (IHt (fun s u => b s (@cut_left _ _ _ _ _ c s (@seam_left _ _ _ _ _ c s u)))).
  Defined.
End Boxes.

