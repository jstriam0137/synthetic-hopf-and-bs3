{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ColoredJoinBoundaryRecursion where

-- Recursive calculation of the whole boundary read for a new coned cell.
-- Omitting the newest color collapses its side cone. Retaining it sends
-- each radial path to the suspension unit of the previous boundary read.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (symDistr)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.List.Base using (_∷_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma
import Cubical.Data.Sum.Base as S
open import Cubical.HITs.Pushout.Base using (inl; inr; push; cofib∙)
open import Cubical.HITs.Susp.Base using (Susp; north; south; merid)
open import HopfInvariantOne.Geometry.ColoredJoinSkeleton
open import HopfInvariantOne.Geometry.ColoredJoinCells
open import HopfInvariantOne.Geometry.ColoredJoinFacetIncidence using (Label; read)
open import HopfInvariantOne.Geometry.ColoredJoinAttachingMaps
import HopfInvariantOne.Geometry.ColoredJoinSimplexOrientation as O
import HopfInvariantOne.Geometry.CofiberCounit as C

module OldCoordinate (ps : Colors) (P : Type₀) (s : ℕ) (Z : Pointed₀)
  (u : Relative (skeleton ps) s Z) (l : Label ps s) (p : P) where
  A = skeleton ps
  f = into (pair s)
  g = step A s
  t : Label (P ∷ ps) (suc s)
  t = S.inr (l .fst) , l .snd , p
  e = attachment ps s l
  prev : cofib∙ f →∙ Z
  prev = C.cofiber-extension∙ g (pt Z) (value u) (null u) ∘∙ C.cofiber-map∙ f g (attach e) (read ps s l) (square e)
  read-new : boundary (pair (suc s)) → typ Z
  read-new b = value (Keep.track A P s Z u) (attach (attachment (P ∷ ps) (suc s) t) b)
  private
    vanish : (b : boundary (pair s)) → pt Z ≡ value u (step A s (attach e b))
    vanish b = null u (attach e b)
    agree : (b : boundary (pair s)) → value u (read ps s l (f b)) ≡ value u (step A s (attach e b))
    agree b = cong (value u) (square e b)
    form = C.cofiber-extension f (pt Z) (λ h → value u (read ps s l h))
      (λ b → sym (agree b ∙ sym (vanish b)))
    normalize : form ≡ prev .fst
    normalize = cong (C.cofiber-extension f (pt Z) (λ h → value u (read ps s l h)))
      (funExt (λ b → symDistr (agree b) (sym (vanish b)))) ∙ sym (C.extension-after-cofiber-map f g
        (attach e) (read ps s l) (square e) (pt Z) (value u) (null u))
    move : (b : boundary (pair (suc s))) → read-new b ≡ form (O.One.last s .fst b)
    move (inl d) = refl
    move (inr (inl b)) j = vanish b (~ j)
    move (inr (inr tt)) = refl
    move (inr (push b k)) j = vanish b (~ k ∧ ~ j)
    move (push b k) j = compPath-filler (agree b) (sym (vanish b)) j k

  collapse-last : (b : boundary (pair (suc s))) → read-new b ≡ prev .fst (O.One.last s .fst b)
  collapse-last b = move b ∙ funExt⁻ normalize (O.One.last s .fst b)

module NewCoordinate (ps : Colors) (P : Type₀) (s : ℕ) (Z Y : Pointed₀)
  (u : Relative (skeleton ps) s Z) (letter : P → typ Z → pt Y ≡ pt Y)
  (based : (p : P) → refl ≡ letter p (pt Z)) (l : Label ps (suc s)) (p : P) where
  A = skeleton ps
  t : Label (P ∷ ps) (suc (suc s))
  t = S.inr (l .fst) , l .snd , p
  previous-read : boundary (pair (suc s)) → typ Z
  previous-read b = value u (attach (attachment ps (suc s) l) b)
  read-new : boundary (pair (suc (suc s))) → typ Y
  read-new b = value (Cone.track A P s Z Y u letter based)
    (attach (attachment (P ∷ ps) (suc (suc s)) t) b)
  suspended : Susp (boundary (pair (suc s))) → typ Y
  suspended north = pt Y
  suspended south = pt Y
  suspended (merid b i) = letter p (previous-read b) i
  collapse-side : (b : boundary (pair (suc (suc s)))) → read-new b ≡ suspended (O.One.side (suc s) .fst b)
  collapse-side (inl h) = refl
  collapse-side (inr (inl b)) = refl
  collapse-side (inr (inr tt)) = refl
  collapse-side (inr (push b k)) = refl
  collapse-side (push b k) = refl
