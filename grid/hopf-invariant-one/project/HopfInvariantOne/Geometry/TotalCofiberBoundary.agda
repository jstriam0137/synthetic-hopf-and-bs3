{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.TotalCofiberBoundary where

-- A total-cofiber equivalence with the actual connecting-map equation.
-- It is assembled from specified-square cofiber maps and pushout pasting.
-- The collapse map has its full original pushout glue, not just vertices.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (Pushout; cofib; cofib∙; inl; inr; push)
open import Cubical.HITs.Susp.Base using (Susp∙; north; south; merid; suspFun∙)
open import Cubical.HITs.Susp.Properties using (congSuspEquiv)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CofiberEquivalence as CofEquiv
import HopfInvariantOne.Geometry.PushoutCofiberEquivalence as PushoutCof
import HopfInvariantOne.Geometry.CommonSourceCofiber as Common
import HopfInvariantOne.Geometry.TotalCofiberArrow as Arrow
import HopfInvariantOne.Geometry.InverseConeFace as Face

module Construction {ℓ : Level} {A B C D : Type ℓ}
  (f : A → B) (g : A → C) (u : B → D) (v : C → D)
  (square : (a : A) → u (f a) ≡ v (g a)) where

  module T = Arrow.Construction f g u v square
  module L = PushoutCof.Construction f g
  module CommonSource = Common.Construction L.left T.attachment

  private
    between : cofib L.left → cofib u
    between = CommonSource.between

    relative-agrees : (x : cofib g)
      → between (L.left-map .fst x) ≡ T.relative x
    relative-agrees (inl tt) = refl
    relative-agrees (inr c) = refl
    relative-agrees (push a k) j =
      (cong-∙ between (push (f a)) (λ t → inr (push a t))
       ∙ cong (_∙ cong inr (square a)) (sym (rUnit (push (f a))))) j k

    module Change = CofEquiv.Construction T.relative between
      (L.left-equivalence .fst) (idEquiv (cofib u)) (λ x → sym (relative-agrees x))

  equivalence : cofib∙ T.attachment ≃∙ cofib∙ T.relative
  equivalence = compEquiv∙ CommonSource.equivalence (invEquiv∙ Change.cofiberEquiv)

  comparison : cofib∙ T.attachment →∙ cofib∙ T.relative
  comparison = ≃∙map equivalence

  comparison-ambient : (d : D) → comparison .fst (inr d) ≡ inr (inr d)
  comparison-ambient d = retEq (Change.cofiberEquiv .fst) (inr (inr d))

  private
    changed-comparison : ≃∙map Change.cofiberEquiv ∘∙ comparison ≡ CommonSource.comparison
    changed-comparison =
      sym (∘∙-assoc (≃∙map Change.cofiberEquiv)
        (≃∙map (invEquiv∙ Change.cofiberEquiv)) CommonSource.comparison)
      ∙ cong (_∘∙ CommonSource.comparison) (≃∙→ret/sec∙ Change.cofiberEquiv .snd)
      ∙ ∘∙-idʳ CommonSource.comparison

    change-boundary : Cof.connecting∙ between ∘∙ ≃∙map Change.cofiberEquiv
      ≡ suspFun∙ (L.left-map .fst) ∘∙ Cof.connecting∙ T.relative
    change-boundary = Cof.connecting-natural∙ T.relative between (L.left-map .fst)
      (idfun (cofib u)) (λ x → sym (relative-agrees x))

    quotient : T.P → cofib L.left
    quotient = inr

    collapse-agrees : L.collapse ≡ T.collapse
    collapse-agrees = funExt λ
      { (inl b) → refl ; (inr c) → refl ; (push a k) → refl }

    collapse-quotient : (x : T.P) → L.left-map .fst (T.collapse x) ≡ quotient x
    collapse-quotient x = cong (L.left-map .fst) (sym (funExt⁻ collapse-agrees x))
      ∙ L.left-quotient-square x

    collapse-suspension : suspFun∙ (L.left-map .fst) ∘∙ suspFun∙ T.collapse
      ≡ suspFun∙ quotient
    collapse-suspension = ΣPathP
      ((funExt λ
        { north → refl
        ; south → refl
        ; (merid x k) → λ j → merid (collapse-quotient x j) k
        }) , sym (rUnit refl))

    left-suspension-equivalence : Susp∙ (cofib g) ≃∙ Susp∙ (cofib L.left)
    left-suspension-equivalence = congSuspEquiv (L.left-equivalence .fst) , refl

    after-left : suspFun∙ (L.left-map .fst) ∘∙ (Cof.connecting∙ T.relative ∘∙ comparison)
      ≡ suspFun∙ quotient ∘∙ Cof.connecting∙ T.attachment
    after-left =
      sym (∘∙-assoc (suspFun∙ (L.left-map .fst)) (Cof.connecting∙ T.relative) comparison)
      ∙ cong (_∘∙ comparison) (sym change-boundary)
      ∙ ∘∙-assoc (Cof.connecting∙ between) (≃∙map Change.cofiberEquiv) comparison
      ∙ cong (Cof.connecting∙ between ∘∙_) changed-comparison
      ∙ CommonSource.connecting-square

    collapse-after-left : suspFun∙ (L.left-map .fst)
        ∘∙ (suspFun∙ T.collapse ∘∙ Cof.connecting∙ T.attachment)
      ≡ suspFun∙ quotient ∘∙ Cof.connecting∙ T.attachment
    collapse-after-left =
      sym (∘∙-assoc (suspFun∙ (L.left-map .fst)) (suspFun∙ T.collapse)
        (Cof.connecting∙ T.attachment))
      ∙ cong (_∘∙ Cof.connecting∙ T.attachment) collapse-suspension

  connecting-square : Cof.connecting∙ T.relative ∘∙ comparison
    ≡ suspFun∙ T.collapse ∘∙ Cof.connecting∙ T.attachment
  connecting-square = invEq (congEquiv (isoToEquiv (pre∘∙equiv left-suspension-equivalence)))
    (after-left ∙ sym collapse-after-left)


  cone-base : comparison .fst (inl tt) ≡ inl tt
  cone-base = retEq (Change.cofiberEquiv .fst) (inl tt)

  module LeftCone (b : B) where
    module K = CommonSource.Cone (inl b)
    private
      E = Change.cofiberEquiv .fst
      inner : Path (cofib u) (inl tt) (inr (u b))
      inner = push b
      inc : cofib u → cofib T.relative
      inc = inr
      inc' : cofib u → cofib between
      inc' = inr
      move : Path (cofib L.left) (inl tt) (inr (inl b))
      move = push b
      cap : Path (cofib T.relative) (inl tt) (inr (inl tt))
      cap = push (inl tt)
      cap' : Path (cofib between) (inl tt) (inr (inl tt))
      cap' = push (inl tt)
    normal : Path (cofib T.relative) (inl tt) (inr (inr (u b)))
    normal = cap ∙ cong inc inner

    private
      normal-image : cong (E .fst) normal ≡ K.normal
      normal-image = cong-∙ (E .fst) cap (cong inc inner)
        ∙ cong (_∙ cong inc' inner) (sym (rUnit cap'))
        ∙ cong (λ t → cap' ∙ cong inc' t) (rUnit inner)
        ∙ Face.Cone.slide between move
    face = Face.reflected E normal (cong (CommonSource.comparison .fst) (push (inl b)))
      (normal-image ∙ sym K.computes)

  module RightCone (c : C) where
    module K = CommonSource.Cone (inr c)
    private E = Change.cofiberEquiv .fst
    normal : Path (cofib T.relative) (inl tt) (inr (inr (v c)))
    normal = push (inr c)
    private
      normal-image : cong (E .fst) normal ≡ K.normal
      normal-image = sym (rUnit K.normal)
    face = Face.reflected E normal (cong (CommonSource.comparison .fst) (push (inr c)))
      (normal-image ∙ sym K.computes)
