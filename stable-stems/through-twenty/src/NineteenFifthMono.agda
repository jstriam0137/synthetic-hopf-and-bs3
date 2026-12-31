{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenFifthMono where

-- Double suspension covers π₂₆(S¹¹). Since every map S⁹ → S⁵
-- kills π₂₄(S⁹), every incoming boundary is zero, integrally.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Algebra.Group.Morphisms
open import SixHopfParity using (module L)
open import NineteenSixExact using (A₅; E₅)
open import NineteenFifthSquare using (kills)
open import FifteenNineDescent using (B₁₁; onto)
open import NineSeparation using (live)
import EighteenFifthExact
import LoopBoundaryAction
import SixJames
open IsGroupHom

module At (h : SixJames.James) (p : SixJames.Agreement h) where
  module J = EighteenFifthExact.On h p
  private module X = L.With h J.D.j (λ _ → refl) 23
  module D = LoopBoundaryAction.At.Over 8 h J.D.j
    (isConnectedSubtr 3 3 J.D.first) J.lift 23 (J.comparison 22 J.through₂₄)

  abstract
    zero : (y : fst B₁₁) → isInKer D.edge y
    zero y = T.rec (S.squash₂ _ _) (λ { (v , t) →
      cong (fst D.edge) (sym t) ∙ D.vanishes v (λ w → kills w v) }) (onto live y)

    reflect : isInjective E₅
    reflect x t = T.rec (S.squash₂ _ _) (λ { (y , r) → sym r ∙ zero y })
      (D.kernel x (X.lower x ∙ cong (Iso.inv X.adj) t ∙ pres1 (snd (L.Source.down 23))))

abstract
  mono : isInjective E₅
  mono x t = T.rec (S.squash₂ _ _) (λ { (h , p) → At.reflect h p x t }) SixJames.extension
