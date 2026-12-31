{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeComparisonLower where

-- The first two columns span below degree 55.

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙; _+ₕ∙_)
open import AdamsTerms using (H)
open import SuspendedProjectiveClass using (K)

open import ProbeComparisonProduct using (below; module Split)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
open IsGroupHom

open import ProbeComparisonColumns using (High; Y; B; j; l; m; high; module Common)
module Lower (d : ℕ) (bound : 2 + d ≤ 82) where
  open Common d bound
  abstract
    lower : isConnected (2 + d) (typ B) → (x : fst (H Y d)) →
      Σ[ a ∈ fst (H (K 51) d) ] Σ[ b ∈ fst (H (K 53) d) ]
      x ≡ coHomFun∙ d j a +ₕ∙ coHomFun∙ d l b
    lower con x = at (combine x)
      where
      at : (Σ[ a ∈ fst (H (K 51) d) ] Σ[ b ∈ fst (H (K 53) d) ] Σ[ c ∈ fst (H B d) ]
        x ≡ coHomFun∙ d j a +ₕ∙ (coHomFun∙ d l b +ₕ∙ coHomFun∙ d i c)) →
        Σ[ a ∈ fst (H (K 51) d) ] Σ[ b ∈ fst (H (K 53) d) ]
        x ≡ coHomFun∙ d j a +ₕ∙ coHomFun∙ d l b
      at (a , b , c , h) = a , b , h ∙ cong (coHomFun∙ d j a +ₕ∙_)
        (cong (coHomFun∙ d l b +ₕ∙_) (cong (coHomFun∙ d i) (below B d con c)
          ∙ pres1 (snd (coHomHom∙ {G = ℤ/2} d i))) ∙ AbGroupStr.+IdR (snd (H Y d)) (coHomFun∙ d l b))

private
  module M = Common 59 (21 , refl) using (combine; i)
  module N = Split 59 (21 , refl) {K 59} {High} (isConnectedSubtr 42 18 (isConnectedEM {G' = ℤ/2} 59))
    (isConnectedSubtr 42 19 high) using (combine; l; p; q; r)
  module F = Exact.Functor ℤ/2 59 using (compose; homotopy)

abstract
  upper : (x : fst (H Y 59)) →
    Σ[ a ∈ fst (H (K 51) 59) ] Σ[ b ∈ fst (H (K 53) 59) ] Σ[ c ∈ fst (H (K 59) 59) ]
    x ≡ coHomFun∙ 59 j a +ₕ∙ (coHomFun∙ 59 l b +ₕ∙ coHomFun∙ 59 m c)
  upper x = step (M.combine x)
    where
    step : (Σ[ a ∈ fst (H (K 51) 59) ] Σ[ b ∈ fst (H (K 53) 59) ] Σ[ c ∈ fst (H B 59) ]
      x ≡ coHomFun∙ 59 j a +ₕ∙ (coHomFun∙ 59 l b +ₕ∙ coHomFun∙ 59 M.i c)) →
      Σ[ a ∈ fst (H (K 51) 59) ] Σ[ b ∈ fst (H (K 53) 59) ] Σ[ c ∈ fst (H (K 59) 59) ]
      x ≡ coHomFun∙ 59 j a +ₕ∙ (coHomFun∙ 59 l b +ₕ∙ coHomFun∙ 59 m c)
    step (a , b , c , h) = a , b , u , h ∙ cong (coHomFun∙ 59 j a +ₕ∙_)
      (cong (coHomFun∙ 59 l b +ₕ∙_) (cong (coHomFun∙ 59 M.i) left ∙ F.compose M.i N.p u
        ∙ F.homotopy _ m (λ _ → refl) u))
      where
      u : fst (H (K 59) 59)
      u = coHomFun∙ 59 N.l c
      left : c ≡ coHomFun∙ 59 N.p u
      left = N.combine c ∙ cong (coHomFun∙ 59 N.p u +ₕ∙_)
        (cong (coHomFun∙ 59 N.q) (below High 59 high (coHomFun∙ 59 N.r c))
          ∙ pres1 (snd (coHomHom∙ {G = ℤ/2} 59 N.q))) ∙ AbGroupStr.+IdR (snd (H B 59)) (coHomFun∙ 59 N.p u)
