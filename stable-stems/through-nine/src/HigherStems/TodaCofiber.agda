{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HigherStems.TodaCofiber where

-- The actual suspension-meridian Toda map is the composite of the
-- specified extension and coextension over the middle map's cofiber.
-- Both supplied pointed nullhomotopies, including their point paths,
-- are retained. This is the geometric bridge used for cohomology tests.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Susp using (Susp; Susp∙; north; south; merid; suspFun; suspFun∙)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HigherStems.Toda as Toda
import HigherStems.TodaNaturality as Natural

module For {A B C D : Pointed₀}
  (f : C →∙ D) (g : B →∙ C) (h : A →∙ B) where

  module Bracket = Toda.Bracket f g h
  module Middle = Cof.PointedArrow g

  extension : Bracket.LeftNull → Middle.Cofiber →∙ D
  extension p = Middle.specified-extension f p

  extension-restrict : (p : Bracket.LeftNull) → extension p ∘∙ Middle.quotient ≡ f
  extension-restrict p = Middle.specified-extension-codomain f p

  coextension : Bracket.RightNull → Susp∙ (typ A) →∙ Middle.Cofiber
  coextension q .fst north = inl tt
  coextension q .fst south = inr (pt C)
  coextension q .fst (merid a i) =
    (push (h .fst a) ∙ cong inr (λ j → q j .fst a)) i
  coextension q .snd = refl

  collapse : Middle.Cofiber →∙ Susp∙ (typ B)
  collapse = Cof.connecting∙ (g .fst)

  private
    collapsed : (q : Bracket.RightNull) (x : Susp (typ A)) →
      collapse .fst (coextension q .fst x) ≡ suspFun (h .fst) x
    collapsed q north = refl
    collapsed q south = refl
    collapsed q (merid a i) j =
      (cong-∙ (collapse .fst) (push (h .fst a)) (cong inr (λ k → q k .fst a))
        ∙ sym (rUnit (merid (h .fst a)))) j i

  coextension-collapse : (q : Bracket.RightNull) →
    collapse ∘∙ coextension q ≡ suspFun∙ (h .fst)
  coextension-collapse q = ΣPathP (funExt (collapsed q) , sym (rUnit refl))

  private
    module With (p : Bracket.LeftNull) (q : Bracket.RightNull) where
      P : (a : typ A) → f .fst (g .fst (h .fst a)) ≡ pt D
      P a i = p i .fst (h .fst a)
      Q : (a : typ A) → g .fst (h .fst a) ≡ pt C
      Q a i = q i .fst a

      edge : (a : typ A) →
        cong (extension p .fst) (push (h .fst a) ∙ cong inr (Q a))
          ≡ sym (P a) ∙ cong (f .fst) (Q a)
      edge a = cong-∙ (extension p .fst) (push (h .fst a)) (cong inr (Q a))

      square : (a : typ A) → Square
        (cong (extension p .fst) (push (h .fst a) ∙ cong inr (Q a)))
        (Bracket.loop p q a) refl (f .snd)
      square a = subst (λ u → Square u (Bracket.loop p q a) refl (f .snd))
        (sym (edge a))
        (subst (λ v → Square (sym (P a) ∙ cong (f .fst) (Q a)) v refl (f .snd))
          (sym (assoc (sym (P a)) (cong (f .fst) (Q a)) (f .snd)))
          (compPath-filler (sym (P a) ∙ cong (f .fst) (Q a)) (f .snd)))

      homotopy : (x : Susp (typ A)) →
        extension p .fst (coextension q .fst x) ≡ Bracket.representative p q .fst x
      homotopy north = refl
      homotopy south = f .snd
      homotopy (merid a i) j = square a j i

  factorization : (p : Bracket.LeftNull) (q : Bracket.RightNull) →
    extension p ∘∙ coextension q ≡ Bracket.representative p q
  factorization p q = ΣPathP (funExt (With.homotopy p q) , sym (rUnit refl))

  Presentation : Bracket.Classes → Type₀
  Presentation x = Σ[ p ∈ Bracket.LeftNull ] Σ[ q ∈ Bracket.RightNull ]
    ST.∣ extension p ∘∙ coextension q ∣₂ ≡ x

  present : (c : Bracket.Candidate) → PT.∥ Presentation (fst c) ∥₁
  present (x , member) = PT.map
    (λ { ((p , q) , path) → p , q , cong ST.∣_∣₂ (factorization p q) ∙ path }) member

module Pre {W A B C D : Pointed₀}
  (f : C →∙ D) (g : B →∙ C) (h : A →∙ B) (k : W →∙ A) where

  module Source = For f g h
  module Target = For f g (h ∘∙ k)
  module N = Natural.Pre f g h k

  private
    const-pre : const∙ A C ∘∙ k ≡ const∙ W C
    const-pre = ΣPathP (refl , sym (rUnit refl))

    at-point : (q : Source.Bracket.RightNull) (w : typ W) →
      (λ i → N.right-null q i .fst w) ≡ (λ i → q i .fst (k .fst w))
    at-point q w =
      cong-∙ (λ m → m .fst w) (sym (∘∙-assoc g h k))
        (cong (_∘∙ k) q ∙ const-pre)
      ∙ cong (refl ∙_)
        (cong-∙ (λ m → m .fst w) (cong (_∘∙ k) q) const-pre)
      ∙ sym (lUnit ((λ i → q i .fst (k .fst w)) ∙ refl))
      ∙ sym (rUnit (λ i → q i .fst (k .fst w)))

    edge : (w : typ W) → g .fst (h .fst (k .fst w)) ≡ pt C →
      Path (typ Source.Middle.Cofiber) (inl tt) (inr (pt C))
    edge w r = push (h .fst (k .fst w)) ∙ cong inr r

    homotopy : (q : Source.Bracket.RightNull) (x : Susp (typ W)) →
      Source.coextension q .fst (suspFun (k .fst) x)
        ≡ Target.coextension (N.right-null q) .fst x
    homotopy q north = refl
    homotopy q south = refl
    homotopy q (merid w i) j =
      cong (edge w) (sym (at-point q w)) j i

  coextension-natural : (q : Source.Bracket.RightNull) →
    Source.coextension q ∘∙ suspFun∙ (k .fst)
      ≡ Target.coextension (N.right-null q)
  coextension-natural q = ΣPathP (funExt (homotopy q) , sym (rUnit refl))
