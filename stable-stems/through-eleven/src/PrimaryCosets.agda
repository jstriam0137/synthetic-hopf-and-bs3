{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PrimaryCosets where

-- The suspension of any map S¹⁴ → S⁶ is represented by one of
-- four classes. Fix any lift of ησ. Subtracting it interchanges
-- the two values of the James invariant after composition with ν.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (Fin)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import MarkedSixth using (sixth-stem)
open import SixHopfParity using (module L)
open import SevenDescent using (lower)
open import NineWhitehead using (ησ)
open import SixDescent using (A₆; E₆; E₅)
open import SuspensionComposition using (iterate)
import SixHopfNu as Q
import SixJames
import EtaSigmaLift as Lift
open IsGroupHom

Lifts : fst A₆ → Type₀
Lifts v = fst lower v ≡ ησ

exists : T.∥ Σ[ v ∈ fst A₆ ] Lifts v ∥₁
exists = Lift.lift

module V = GroupStr (snd A₆)
from-five = iterate 12 4 2
Cases : fst A₆ → fst A₆ → Type₀
Cases u v = T.∥ isInIm from-five (fst E₆ v) ⊎ isInIm from-five (fst E₆ (v V.· V.inv u)) ∥₁

private
  module A = GroupStr (snd Q.W)
  e = fst (sixth-stem 3)
  a = fst e (1 , tt)
  module On (h : SixJames.James) (p : SixJames.Agreement h) where
    test = compGroupHom Q.right (L.H h 15)
    descend = Q.At.descend h p

    abstract
      value : (x : fst A₆) → isInKer test x ⊎ (fst test x ≡ a)
      value x = at (invEq e (fst test x)) (secEq e _)
        where
        at : (i : Fin 2) → fst e i ≡ fst test x → isInKer test x ⊎ (fst test x ≡ a)
        at (0 , _) q = inl (sym q ∙ pres1 (snd (sixth-stem 3)))
        at (1 , _) q = inr (sym q)
        at (2 , ())

      compare : (u : fst A₆) → Lifts u → (v : fst A₆) → Cases u v
      compare u r v = Sum.rec (λ q → T.∣ inl (descend v q) ∣₁)
        (λ q → T.∣ inr (descend _ (pres· (snd test) v (V.inv u)
          ∙ cong₂ A._·_ (q ∙ sym one) (presinv (snd test) u) ∙ A.·InvR _)) ∣₁)
        (value v)
        where
        one : fst test u ≡ a
        one = Sum.rec (λ t → Empty.rec (Lift.obstruction u r (descend u t))) (λ t → t) (value u)

abstract
  compare : (u : fst A₆) → Lifts u → (v : fst A₆) → Cases u v
  compare u r v = T.rec T.squash₁ (λ { (h , p) → On.compare h p u r v }) SixJames.extension
