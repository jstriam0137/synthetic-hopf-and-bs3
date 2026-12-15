{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EleventhCoset where

-- The only possible translation in ⟨σ₂,16,ν₂⟩ besides zero is ν̄ν₂.
-- Both translations occur. Their values may coincide.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StableStems.Range using (module Stem)
open import EleventhStemCandidate using (left; middle; right; Candidate; exists; module Bracket;
  eight; four-through-marked; moore-image; module Companion)
open import EleventhProducts public using (product; twice)
import EleventhProducts as P
import HigherStems.FourthVanishing as Fourth
import TodaCoset

G = Stem.G 11 0
module C = TodaCoset.For left middle right
private
  module M = GroupStr (snd G)
  open IsGroupHom
  zero = GroupStr.1g (snd C.R)
  double = Torsion.scale G (π'-comm 22 {A = S₊∙ 13}) 2

  abstract
    right-zero : (b : fst C.R) → fst C.post b ≡ M.1g
    right-zero b = cong (fst C.post) (isContr→isProp Fourth.contractible b zero) ∙ pres1 (snd C.post)

    left-two : (a : fst C.L) → fst double (fst C.pre a) ≡ M.1g
    left-two a = by-cases (P.alternatives a)
      where
      by-cases : (fst C.pre a ≡ M.1g) ⊎ (fst C.pre a ≡ product) → fst double (fst C.pre a) ≡ M.1g
      by-cases (inl p) = cong (fst double) p ∙ pres1 (snd double)
      by-cases (inr p) = cong (fst double) p ∙ twice

    sum : (x : fst G) (a : fst C.L) (b : fst C.R) → C.sum x a b ≡ fst C.pre a M.· x
    sum x a b = cong (fst C.pre a M.·_) (cong (x M.·_) (right-zero b) ∙ M.·IdR _)

  module Test = C.Read double left-two (λ b → cong (fst double) (right-zero b) ∙ pres1 (snd double))

Values : (c : Candidate) → fst G → Type₀
Values c x = T.∥ (fst c ≡ x) ⊎ (product M.· fst c ≡ x) ∥₁

abstract
  other : (c : Candidate) → Bracket.Member (product M.· fst c)
  other c = subst Bracket.Member (sum (fst c) P.bar zero) (C.translate c P.bar zero)

  values : (c : Candidate) (x : fst G) → Bracket.Member x ≡ Values c x
  values c x = hPropExt T.squash₁ T.squash₁
    (λ p → T.map (λ { (a , b , e) → choose a (sym (sum (fst c) a b) ∙ e) (P.alternatives a) })
      (C.difference c (x , p)))
    (T.rec T.squash₁ λ { (inl e) → subst Bracket.Member e (snd c)
                         ; (inr e) → subst Bracket.Member e (other c) })
    where
    choose : (a : fst C.L) → fst C.pre a M.· fst c ≡ x →
      (fst C.pre a ≡ M.1g) ⊎ (fst C.pre a ≡ product) →
      (fst c ≡ x) ⊎ (product M.· fst c ≡ x)
    choose a e (inl q) = inl (sym (cong (M._· fst c) q ∙ M.·IdL _) ∙ e)
    choose a e (inr q) = inr (cong (M._· fst c) (sym q) ∙ e)

-- This class needs no choice of either defining nullhomotopy.
twice-bracket : fst G
twice-bracket = Test.value exists

abstract
  computes : (c : Candidate) → twice-bracket ≡ pos 2 ℤ[ G ]· fst c
  computes = Test.computes exists

  period : pos 4 ℤ[ G ]· twice-bracket ≡ M.1g
  period = T.rec (M.is-set _ _) (λ c → cong (pos 4 ℤ[ G ]·_) (computes c)
    ∙ sym (multiply G (fst c) 4 2) ∙ eight c) exists

  moore : T.∥ Σ[ p ∈ Companion.LeftNull ] pos 2 ℤ[ G ]· twice-bracket ≡ moore-image p ∥₁
  moore = T.rec T.squash₁ (λ c → T.map (λ { (p , e) → p ,
    cong (pos 2 ℤ[ G ]·_) (computes c) ∙ sym (multiply G (fst c) 2 2) ∙ e })
    (four-through-marked c)) exists
