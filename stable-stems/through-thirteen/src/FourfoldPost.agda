{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourfoldPost where

-- Postcomposing the first arrow sends actual defining systems to
-- defining systems. Only one of the two triangular fillers changes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.PropositionalTruncation as T
import HigherStems.TodaNaturality as Natural
import FourfoldToda as Four

module For {W A B C D E : Pointed₀}
  (a : D →∙ E) (f : C →∙ D) (g : B →∙ C) (h : A →∙ B) (k : W →∙ A) where
  module Source = Four.Bracket f g h k
  module Target = Four.Bracket (a ∘∙ f) g h k
  module N = Natural.Post a f g h

  system : Source.System → Target.System
  system (p , q , r , s , t) = N.left-null p , q , r ,
    (sym (N.representative-natural p q) ∙ cong (a ∘∙_) s ∙ post∘∙ _ a .snd) , t

  defined : T.∥ Source.System ∥₁ → T.∥ Target.Candidate ∥₁
  defined = T.map (λ c → Target.from-system (system c))
