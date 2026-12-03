{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.CartesianStaircaseHead where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Algebra.Group.Morphisms using (isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Continuation.SmashAmbientQuotientNull as Null
import HopfInvariantOne.Continuation.CartesianStaircaseCellChart as Chart

module At {A B C D : Pointed₀} (f : A →∙ B) (g : C →∙ D) where
  module T = Chart.At f g
  private
    X = T.X.X.total
    tensor = T.X.X.tensor
    module E = T.X.X.Into tensor
    data-id = Iso.inv E.tensor-mapping (idfun∙ tensor)
    ambient : (b : typ B) (d : typ D) →
      T.X.forward .fst (inr (b , d)) ≡ inr (inr b , inr d)
    ambient b d = cong (λ v → v .fst (inr (inr b , inr d)))
      (sym (E.tensor-computes data-id) ∙ Iso.sec E.tensor-mapping (idfun∙ tensor))
    BD : Pointed₀
    BD = (typ B × typ D) , (pt B , pt D)
    pure : BD →∙ B ⋀∙ D
    pure = inr , sym (push (inl (pt B)))
    cell : BD →∙ X
    cell = inr , cong (λ b → inr (b , pt D)) (sym (f .snd)) ∙ sym (push (inl (pt A , pt D)))
    q = Cof.PointedArrow.quotient f ⋀→∙ Cof.PointedArrow.quotient g
    enter : typ (Cof.PointedArrow.Cofiber (idfun∙ B ⋀→∙ g)) → typ T.Cell
    enter = inr
    qamb : B ⋀∙ D →∙ T.Cell
    qamb .fst z = inr (inr z)
    qamb .snd = cong enter (Cof.PointedArrow.quotient (idfun∙ B ⋀→∙ g) .snd)
      ∙ sym (push (inl tt))
  ambient-inclusion = qamb
  module With (G : AbGroup ℓ-zero) (d : ℕ) where
    private
      module P = Exact.Functor G d
      module S = Exact.Exact pure G d
      module H = T.With G d
      injective : isInjective S.restriction
      injective x k = PT.rec (ST.squash₂ _ _) (λ { (v , p) → sym p ∙
        P.homotopy S.C.quotient (const∙ (B ⋀∙ D) S.C.Cofiber)
          (λ z → sym (Null.At.null B D z) ∙ Null.At.null B D (pt (B ⋀∙ D)) ∙ S.C.quotient .snd) v
        ∙ P.constant _ _ v }) (S.kernel-to-image x k)
    base : (z : coHomRed d G tensor) →
      coHomFun∙ d qamb (H.chart .fst .fst z) ≡ coHomFun∙ d q z
    base z = isInjective→isMono S.restriction injective
      (P.compose pure qamb v ∙ P.homotopy (qamb ∘∙ pure) (T.vertex ∘∙ cell) (λ { (b , d) → refl }) v
        ∙ sym (P.compose cell T.vertex v) ∙ cong (coHomFun∙ d cell) (H.reads z)
        ∙ P.compose cell T.X.forward z ∙ P.homotopy (T.X.forward ∘∙ cell) (q ∘∙ pure) (λ { (b , d) → ambient b d }) z
        ∙ sym (P.compose pure q z)) where v = H.chart .fst .fst z
