{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthReflection where

-- The kernel of E₆ in stem thirteen is killed by two, hence no
-- odd class is lost. For the marked product, only E₄ remains.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat.Base using (ℕ; suc; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StableStems.Range using (module Stem)
open import ThreeByThree using (send; Period)
open import EighthClassification using (C₂; Klein; eighth-stem)
open import SixthOnto public using (A; E₆; onto)
open import SixthSuspensionKernel using (attaching; trace)
open import ThirteenAlphaBeta using (αβ)
open import AlphaBetaRise using (first; product; up; zero-criterion)
open import AlphaBetaFive using (second; three; on-first; reflect)
open import FiveSuspensionReflection using (module Degree)
open Degree 16 using (E₄; E₅)
open IsGroupHom

private
  module X = GroupStr (snd A)
  H = Stem.G 8 1
  e = eighth-stem 1
  module Bit = Chart 1 C₂ idGroupEquiv

  abstract
    plane : (v : fst Klein) → Period 2 Klein v
    plane (i , j) = ΣPathP (Bit.period i , Bit.period j)

    two : (x : fst H) → Period 2 H x
    two x = subst (Period 2 H) (secEq (fst e) x)
      (send {n = 2} (GroupEquiv→GroupHom e) _ (plane (invEq (fst e) x)))

abstract
  kernel : (x : fst A) → isInKer E₆ x → Period 2 A x
  kernel x p = T.rec (X.is-set _ _) (λ { (v , t) →
    cong (pos 2 ℤ[ A ]·_) (sym t) ∙ send {n = 2} attaching v (two v) }) (trace x p)

  odd : (k : ℕ) (x : fst A) → Period (suc (k · 2)) A x → isInKer E₆ x → x ≡ 1π' 19
  odd k x t p = sym (X.·IdR x) ∙ cong (x X.·_)
    (sym (multiply A x k 2 ∙ cong (pos k ℤ[ A ]·_) (kernel x p) ∙ rUnitℤ· A (pos k))) ∙ t

  criterion : (second ≡ 1π' 18) ≡ (αβ ≡ 1π' 28)
  criterion = hPropExt (ST.squash₂ _ _) (ST.squash₂ _ _) forward back
    where
    compare : fst up product ≡ fst E₆ (fst E₅ second)
    compare = cong (fst E₆) (cong (fst E₅) on-first)
    forward : second ≡ 1π' 18 → αβ ≡ 1π' 28
    forward z = transport zero-criterion (compare ∙ cong (fst E₆)
      (cong (fst E₅) z ∙ pres1 (snd E₅)) ∙ pres1 (snd E₆))
    back : αβ ≡ 1π' 28 → second ≡ 1π' 18
    back z = reflect (odd 1 (fst E₅ second) (send {n = 3} E₅ second three)
      (sym compare ∙ transport (sym zero-criterion) z))
