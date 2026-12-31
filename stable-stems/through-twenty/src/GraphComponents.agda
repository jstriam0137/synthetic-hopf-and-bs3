{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module GraphComponents where

-- An invertible cohomology column controls the components of
-- the evaluation graph. To deduce connectedness of a fibre,
-- only the loops in the target need still be connected.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Susp using (Susp∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom≅coHomRed)
open import ColumnShift using (Connected; Component; by-equiv; move)
open import GraphEdge using (along)
import WordGraph

abstract
  connected : {A B : Type} (f : A → B) (x : A) (b : B) → f x ≡ b
    → Component f → Connected (b ≡ b) → Connected (fiber f b)
  connected {A} f x b p a v = ST.∣ x , p ∣₂ , ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
    (λ { (y , q) → T.rec (ST.squash₂ _ _) (λ r → step y r q)
      (Iso.fun ST.PathIdTrunc₀Iso (invEq (congEquiv {x = ST.∣ x ∣₂} {y = ST.∣ y ∣₂}
        (ST.map f , a)) (cong ST.∣_∣₂ (p ∙ sym q)))) })
    where
    paths : Connected (f x ≡ b)
    paths = along (compPathlEquiv p) v
    step : (y : A) → x ≡ y → (q : f y ≡ b) → ST.∣ x , p ∣₂ ≡ ST.∣ y , q ∣₂
    step _ = J (λ y _ → (q : f y ≡ b) → ST.∣ x , p ∣₂ ≡ ST.∣ y , q ∣₂)
      (λ q → T.rec (ST.squash₂ _ _) (λ r → cong ST.∣_∣₂ (ΣPathP (refl , r)))
        (Iso.fun ST.PathIdTrunc₀Iso (isContr→isProp paths ST.∣ p ∣₂ ST.∣ q ∣₂)))

module At (X : Pointed₀) (c : isConnected 3 (typ (Ω (Susp∙ (typ X)))))
  (A : AbGroup ℓ-zero) (n : ℕ) where
  module G = WordGraph.For X c
  module C = G.With A
  module D = C.Degree n
  module P = D.D.P
  private
    inp = compEquiv (_ , by-equiv P.pack P.packing)
      (invEquiv (fst (coHom≅coHomRed n A G.H.H)))
    out = compEquiv (_ , by-equiv _ (snd D.D.out))
      (invEquiv (fst (coHom≅coHomRed n A G.Q)))

  abstract
    column : isEquiv (C.C.H (suc n)) → Component D.D.W.compare
    column e = lCancelIsEquiv (fst out) (ST.map D.D.W.compare)
      (subst isEquiv (funExt (ST.elim (λ _ → ST.isSetPathImplicit) λ g →
        cong ST.∣_∣₂ (cong fst (D.D.square g)))) (snd (compEquiv inp (_ , e)))) (snd out)
