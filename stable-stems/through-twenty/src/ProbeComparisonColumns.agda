{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeComparisonColumns where

-- Only the first three equations contribute in degree 59.
-- Below degree 55 the last of those disappears as well.

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙; _+ₕ∙_)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙)
open import AdamsTerms using (H)
open import SuspendedProjectiveClass using (K)

open import ProbeComparisonProduct using (_∧c_; module Split)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
open IsGroupHom

High = Product∙ (K 60) (Product∙ (K 61) (Product∙ (K 63) (K 75)))
Y = Product∙ (K 51) (Product∙ (K 53) (Product∙ (K 59) High))
B = Product∙ (K 59) High
A = Product∙ (K 53) B
j : Y →∙ K 51
j = fst , refl
l : Y →∙ K 53
l = (λ y → fst (snd y)) , refl
m : Y →∙ K 59
m = (λ y → fst (snd (snd y))) , refl

abstract
  high : isConnected 61 (typ High)
  high = isConnectedEM {G' = ℤ/2} 60 ∧c (isConnectedSubtr 61 1 (isConnectedEM {G' = ℤ/2} 61)
    ∧c (isConnectedSubtr 61 3 (isConnectedEM {G' = ℤ/2} 63) ∧c isConnectedSubtr 61 15 (isConnectedEM {G' = ℤ/2} 75)))
  bottom : isConnected 60 (typ B)
  bottom = isConnectedEM {G' = ℤ/2} 59 ∧c isConnectedSubtr 60 1 high
  middle : isConnected 54 (typ A)
  middle = isConnectedEM {G' = ℤ/2} 53 ∧c isConnectedSubtr 54 6 bottom
  connected : isConnected 52 (typ Y)
  connected = isConnectedEM {G' = ℤ/2} 51 ∧c isConnectedSubtr 52 2 middle

module Common (d : ℕ) (bound : 2 + d ≤ 82) where
  private
    module S = Split d bound {K 51} {A} (isConnectedSubtr 42 10 (isConnectedEM {G' = ℤ/2} 51))
      (isConnectedSubtr 42 12 middle) using (combine; l; q; r)
    module T = Split d bound {K 53} {B} (isConnectedSubtr 42 12 (isConnectedEM {G' = ℤ/2} 53))
      (isConnectedSubtr 42 18 bottom) using (combine; l; p; q; r)
    module F = Exact.Functor ℤ/2 d using (compose; homotopy)

  i : Y →∙ B
  i = (λ y → snd (snd y)) , refl

  abstract
    combine : (x : fst (H Y d)) →
      Σ[ a ∈ fst (H (K 51) d) ] Σ[ b ∈ fst (H (K 53) d) ] Σ[ c ∈ fst (H B d) ]
      x ≡ coHomFun∙ d j a +ₕ∙ (coHomFun∙ d l b +ₕ∙ coHomFun∙ d i c)
    combine x = z , a , b , S.combine x ∙ cong (coHomFun∙ d j z +ₕ∙_)
      (cong (coHomFun∙ d S.q) (T.combine y)
        ∙ pres· (snd (coHomHom∙ d S.q)) (coHomFun∙ d T.p a) (coHomFun∙ d T.q b)
        ∙ cong₂ _+ₕ∙_ (F.compose S.q T.p a ∙ F.homotopy _ l (λ _ → refl) a)
          (F.compose S.q T.q b ∙ F.homotopy _ i (λ _ → refl) b))
      where
      y : fst (H A d)
      y = coHomFun∙ d S.r x
      z : fst (H (K 51) d)
      z = coHomFun∙ d S.l x
      a : fst (H (K 53) d)
      a = coHomFun∙ d T.l y
      b : fst (H B d)
      b = coHomFun∙ d T.r y
