{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Continuation.SplitTailCofiberInclusion where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Pushout.Base using (cofib∙; cofib; inl; inr; push)
open import Cubical.HITs.Susp.Base using (suspFun∙)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CofiberEquivalence as CE
import HopfInvariantOne.Geometry.PointedCofiberPushoutSplit as Split
import HopfInvariantOne.Geometry.TransportConeFace as Face

module At {ℓ : Level} {A B C A′ B′ C′ : Pointed ℓ}
  (f : A →∙ B) (f′ : A′ →∙ B′) (g′ : A′ →∙ C′)
  (a : A →∙ A′) (b : B →∙ B′) (c : C →∙ C′) (t : A′ →∙ C)
  (left-square : b ∘∙ f ≡ f′ ∘∙ a) (factorization : c ∘∙ t ≡ g′) where
  module Q = Split.Construction f f′ g′ a b c t left-square factorization
  private module M = Q.M
  private module R = M.R
  step = M.M.map
  Tail = cofib∙ (c .fst)
  Whole = cofib∙ (step .fst)
  enter : Tail →∙ Whole
  enter .fst (inl tt) = inl tt
  enter .fst (inr y) = inr (inr y)
  enter .fst (push z i) = push (inr z) i
  enter .snd = refl
  private
    module Change = CE.Construction (step .fst) R.map (idEquiv _) (idEquiv _) (funExt⁻ M.underlying-map)
    raw : (z : typ Tail) → M.equivalence .fst .fst (enter .fst z) ≡ inr z
    raw (inl tt) = R.right-apex
    raw (inr y) = R.forward-right y
    raw (push y i) j = Face.pull (Change.cofiberEquiv .fst .fst) (R.equivalence .fst .fst)
      (push (inr y)) (push (inr y)) (sym (rUnit (push (inr y)))) R.right-apex (R.forward-right (c .fst y))
      (R.RightCone.presented y) (R.RightCone.face y) j i
  abstract
    reads : (z : typ Tail) → Q.equivalence .fst .fst (enter .fst z) ≡ inr z
    reads z = cong (Q.W.equivalence .fst .fst) (raw z) ∙ Q.W.forward-right z
    connecting : Cof.connecting∙ (step .fst) ∘∙ enter ≡ suspFun∙ inr ∘∙ Cof.connecting∙ (c .fst)
    connecting = ΣPathP ((funExt λ { (inl tt) → refl ; (inr _) → refl ; (push _ _) → refl }) , refl)
