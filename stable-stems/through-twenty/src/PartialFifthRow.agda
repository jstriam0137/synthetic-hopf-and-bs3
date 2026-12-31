{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PartialFifthRow where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt; Unit)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)
open ST using (∣_∣₂)
open IsGroupHom

-- The fifth test uses only observations zero, two, three and five.
-- Forgetting the fourth observation fixes its entire boundary.
open import Cubical.Data.Nat.Order using (≤SumLeft; ≤SumRight)
open import SteenrodChains using (Word; Chain; _#_; shift; weight)
open import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal using (output)
open import TwentyRelativeDomain using (Q; test)
import SteenrodShift as Shift
import FreeSteenrodLayer
module M = FreeSteenrodLayer.Layer Q 41

keep : (i : M.Idx) → typ (M.L) → typ (M.factors i)
keep (4 , tt) _ = pt (K 61)
keep i x = x i

erase : M.L →∙ M.L
fst erase x i = keep i x
snd erase t (0 , tt) = pt (K 46)
snd erase t (1 , tt) = pt (K 53)
snd erase t (2 , tt) = pt (K 55)
snd erase t (3 , tt) = pt (K 60)
snd erase t (4 , tt) = pt (K 61)
snd erase t (5 , tt) = pt (K 63)

Boundary = M.expression 22 test
private
  module A = At M.L using (module R)
  module V = AbGroupStr (snd (H M.L 64))
  pull = coHomHom∙ {G = ℤ/2} 64 erase
  d : ℕ → ℕ
  d i = 42 + shift Q i

  Fixed : Chain → Type
  Fixed [] = Cubical.Data.Unit.Unit
  Fixed ((i # w) ∷ t) = (weight Q (i # w) ≡ 22) × (output (d i) w ≡ 64) ×
    (coHomFun∙ (d i) erase (M.fundamental i) ≡ M.fundamental i) × Fixed t

  abstract
    letter : (i : M.Idx) → ((x : typ M.L) → keep i x ≡ x i) →
      coHomFun∙ (d (fst i)) erase (M.fundamental (fst i)) ≡ M.fundamental (fst i)
    letter i e = cong (coHomFun∙ (d (fst i)) erase) (M.reads i)
      ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM (d (fst i))) (funExt e)) ∙ sym (M.reads i)

    word : (i : ℕ) (w : Word) → weight Q (i # w) ≡ 22 → output (d i) w ≡ 64 →
      coHomFun∙ (d i) erase (M.fundamental i) ≡ M.fundamental i →
      fst pull (M.term 22 (i # w)) ≡ M.term 22 (i # w)
    word i w p e h = A.R.faithful 64 _ _
      (Shift.On.word (Shift.pull erase (d i + 64)) (d i) w ≤SumLeft (M.fundamental i)
        64 e ≤SumRight (M.term 22 (i # w)) (M.C.actual 22 (i # w) p)
       ∙ cong (A.R.Words.evaluate w) (cong (fst (A.R.embed (d i))) h) ∙ sym (M.C.actual 22 (i # w) p))

    terms : (t : Chain) → Fixed t → fst pull (M.expression 22 t) ≡ M.expression 22 t
    terms [] _ = pres1 (snd pull)
    terms ((i # w) ∷ t) (p , e , h , s) = pres· (snd pull) (M.term 22 (i # w)) (M.expression 22 t)
      ∙ cong₂ V._+_ (word i w p e h) (terms t s)

abstract
  fixed : coHomFun∙ 64 erase Boundary ≡ Boundary
  fixed = terms test
    (refl , refl , letter (5 , tt) (λ _ → refl) ,
     refl , refl , letter (3 , tt) (λ _ → refl) ,
     refl , refl , letter (2 , tt) (λ _ → refl) ,
     refl , refl , letter (2 , tt) (λ _ → refl) ,
     refl , refl , letter (0 , tt) (λ _ → refl) ,
     refl , refl , letter (0 , tt) (λ _ → refl) , tt)
