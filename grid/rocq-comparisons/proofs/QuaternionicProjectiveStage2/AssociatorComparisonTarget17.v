(** Full matching through target height seventeen.  Heights eleven
    through fifteen reuse the checked relations and functionality in
    OctonionCarrierCore; the final two relation stages are added here.
    The comparison theorem consumes an explicit target relation seed.
    No automatic diagonal-seed construction is asserted by this module. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.GradedSections Cochains.CochainMatching
  Carriers.OctonionCarrierCore Cochains.SectionRestriction.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Definition comparison_relation_forall_matching `{Funext} {C} {J M:C->Type}
  (F:forall p,J p->M p->Type) (W:forall p h u,F p h u->Type)
  (each:forall p h u,Contr {v:F p h u & W p h u v}) :
  Contr {s:forall p h u,F p h u & forall p h u,W p h u (s p h u)}.
Proof.
  refine (@contr_equiv' (forall p h u,{v:F p h u & W p h u v}) _ _ _).
  - snapply equiv_adjointify.
    + intro s. exact (fun p h u=>(s p h u).1; fun p h u=>(s p h u).2).
    + intros s p h u. exact (s.1 p h u;s.2 p h u).
    + reflexivity.
    + reflexivity.
Defined.

Section FullRelation16.
  Context {Cell:Type0} (proper inclusive : Cell->Cell->Type0)
    (weaken:forall p q,proper p q->inclusive p q) (rank:Cell->nat).
  Local Notation Reg := (Cell -> Type0).
  Local Notation cert := (certificate inclusive).
  Local Notation bd := (proper_region proper).
  Local Notation inc := (include_faces proper inclusive weaken).
  Local Notation mapcert := (map_certificate inclusive).
  Local Notation co := (cochain16 proper inclusive weaken rank).
  Local Notation res := (res16 proper inclusive weaken rank).
  Local Notation constant := (const16 proper inclusive weaken rank).
  Local Notation pco := (cochain15 proper inclusive weaken rank).
  Local Notation pres := (res15 proper inclusive weaken rank).
  Local Notation pconst := (@const15 Cell proper inclusive weaken rank).
  Local Notation prel := (rel15 proper inclusive weaken rank).
  Local Notation prr := (@rr15 Cell proper inclusive weaken rank).
  Local Notation prc := (@rc15 Cell proper inclusive weaken rank).

  Definition comparison_rel16 {A B:Type0} (U:Reg) (R:A->B->Type0)
    (s:co U A) (t:co U B) : Type0 :=
    {v:prel U R s.1 t.1 &
      forall p h (u:cert U p),
      let a:=s.2 p h u in let b:=t.2 p h u in
      {w:R a.1 b.1 &
        transport_two (prel (bd p) R) a.2 b.2
          (@rr15 Cell proper inclusive weaken rank A B (bd p) U (inc u) R s.1 t.1 v)=@rc15 Cell proper inclusive weaken rank A B (bd p) R _ _ w}}.
  Definition comparison_rr16 {A B:Type0} {U V:Reg}
    (j:forall q,U q->V q) {R:A->B->Type0}
    {s:co V A} {t:co V B} (w:comparison_rel16 V R s t)
    : comparison_rel16 U R (res j s) (res j t) :=
    (@rr15 Cell proper inclusive weaken rank A B U V j R s.1 t.1 w.1;fun p h u=>w.2 p h (mapcert j u)).
  Definition comparison_rc16 {A B:Type0} (U:Reg) (R:A->B->Type0)
    {a b} (w:R a b)
    : comparison_rel16 U R (constant U a) (constant U b) :=
    (@rc15 Cell proper inclusive weaken rank A B U R _ _ w;fun p h u=>@exist (R a b)
      (fun v => @rc15 Cell proper inclusive weaken rank A B (bd p) R _ _ w=@rc15 Cell proper inclusive weaken rank A B (bd p) R _ _ v) w idpath).
  Section Functional.
    Context `{Funext} {A B:Type0} (R:A->B->Type0)
      (unique:forall a,Contr {b:B & R a b}).
    Local Notation pf := (functional15 proper inclusive weaken rank R unique).
    Definition comparison_functional16 (U:Reg) (s:co U A) :
      Contr {t:co U B & comparison_rel16 U R s t}.
    Proof.
      destruct s as [s f].
      pose (F:=fun (t:pco U B) p (h:rank p=15%nat) (u:cert U p)=>
        {b:B & pres (inc u) t=@const15 Cell proper inclusive weaken rank (bd p) B b}).
      pose (W:=fun t (v:prel U R s t) p h u (b:F t p h u)=>
        {w:R (f p h u).1 b.1 & transport_two (prel (bd p) R) (f p h u).2 b.2
          (@rr15 Cell proper inclusive weaken rank A B (bd p) U (inc u) R s t v)=@rc15 Cell proper inclusive weaken rank A B (bd p) R _ _ w}).
      refine (assemble_functional (fun t=>forall p h u,F t p h u)
        (prel U R s) (fun t f v=>forall p h u,W t v p h u (f p h u))
        (pf U s) _).
      intros t v. apply (comparison_relation_forall_matching (F t) (W t v)).
      intros p h u.
      exact (cell_functional R (prel (bd p) R) (f p h u).2
        (@rr15 Cell proper inclusive weaken rank A B (bd p) U (inc u) R s t v) (@const15 Cell proper inclusive weaken rank (bd p) B)
        (fun b w=>@rc15 Cell proper inclusive weaken rank A B (bd p) R _ b w)
        (unique _) (pf (bd p) _)).
    Qed.
  End Functional.
End FullRelation16.

Section FullRelation17.
  Context {Cell:Type0} (proper inclusive : Cell->Cell->Type0)
    (weaken:forall p q,proper p q->inclusive p q) (rank:Cell->nat).
  Local Notation Reg := (Cell -> Type0).
  Local Notation cert := (certificate inclusive).
  Local Notation bd := (proper_region proper).
  Local Notation inc := (include_faces proper inclusive weaken).
  Local Notation mapcert := (map_certificate inclusive).
  Local Notation co := (cochain17 proper inclusive weaken rank).
  Local Notation res := (res17 proper inclusive weaken rank).
  Local Notation constant := (const17 proper inclusive weaken rank).
  Local Notation pco := (cochain16 proper inclusive weaken rank).
  Local Notation pres := (res16 proper inclusive weaken rank).
  Local Notation pconst := (@const16 Cell proper inclusive weaken rank).
  Local Notation prel := (comparison_rel16 proper inclusive weaken rank).
  Local Notation prr := (@comparison_rr16 Cell proper inclusive weaken rank).
  Local Notation prc := (@comparison_rc16 Cell proper inclusive weaken rank).

  Definition comparison_rel17 {A B:Type0} (U:Reg) (R:A->B->Type0)
    (s:co U A) (t:co U B) : Type0 :=
    {v:prel U R s.1 t.1 &
      forall p h (u:cert U p),
      let a:=s.2 p h u in let b:=t.2 p h u in
      {w:R a.1 b.1 &
        transport_two (prel (bd p) R) a.2 b.2
          (@comparison_rr16 Cell proper inclusive weaken rank A B (bd p) U (inc u) R s.1 t.1 v)=@comparison_rc16 Cell proper inclusive weaken rank A B (bd p) R _ _ w}}.
  Definition comparison_rr17 {A B:Type0} {U V:Reg}
    (j:forall q,U q->V q) {R:A->B->Type0}
    {s:co V A} {t:co V B} (w:comparison_rel17 V R s t)
    : comparison_rel17 U R (res j s) (res j t) :=
    (@comparison_rr16 Cell proper inclusive weaken rank A B U V j R s.1 t.1 w.1;fun p h u=>w.2 p h (mapcert j u)).
  Definition comparison_rc17 {A B:Type0} (U:Reg) (R:A->B->Type0)
    {a b} (w:R a b)
    : comparison_rel17 U R (constant U a) (constant U b) :=
    (@comparison_rc16 Cell proper inclusive weaken rank A B U R _ _ w;fun p h u=>@exist (R a b)
      (fun v => @comparison_rc16 Cell proper inclusive weaken rank A B (bd p) R _ _ w=@comparison_rc16 Cell proper inclusive weaken rank A B (bd p) R _ _ v) w idpath).
  Section Functional.
    Context `{Funext} {A B:Type0} (R:A->B->Type0)
      (unique:forall a,Contr {b:B & R a b}).
    Local Notation pf := (comparison_functional16 proper inclusive weaken rank R unique).
    Definition comparison_functional17 (U:Reg) (s:co U A) :
      Contr {t:co U B & comparison_rel17 U R s t}.
    Proof.
      destruct s as [s f].
      pose (F:=fun (t:pco U B) p (h:rank p=16%nat) (u:cert U p)=>
        {b:B & pres (inc u) t=@const16 Cell proper inclusive weaken rank (bd p) B b}).
      pose (W:=fun t (v:prel U R s t) p h u (b:F t p h u)=>
        {w:R (f p h u).1 b.1 & transport_two (prel (bd p) R) (f p h u).2 b.2
          (@comparison_rr16 Cell proper inclusive weaken rank A B (bd p) U (inc u) R s t v)=@comparison_rc16 Cell proper inclusive weaken rank A B (bd p) R _ _ w}).
      refine (assemble_functional (fun t=>forall p h u,F t p h u)
        (prel U R s) (fun t f v=>forall p h u,W t v p h u (f p h u))
        (pf U s) _).
      intros t v. apply (comparison_relation_forall_matching (F t) (W t v)).
      intros p h u.
      exact (cell_functional R (prel (bd p) R) (f p h u).2
        (@comparison_rr16 Cell proper inclusive weaken rank A B (bd p) U (inc u) R s t v) (@const16 Cell proper inclusive weaken rank (bd p) B)
        (fun b w=>@comparison_rc16 Cell proper inclusive weaken rank A B (bd p) R _ b w)
        (unique _) (pf (bd p) _)).
    Qed.
  End Functional.
End FullRelation17.

Print Assumptions comparison_functional17.
