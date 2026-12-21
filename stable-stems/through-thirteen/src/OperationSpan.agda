{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module OperationSpan where

-- An additive proposition after pullback may be tested on a finite
-- list of admissible operations. The degree bound excludes products.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Algebra.AdmissibleWords as Words
import HopfInvariantOne.Geometry.StableReducedWordInclusion as Red
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Raw
import HopfInvariantOne.Geometry.StableWordInduction as Ind
import StemSeven.TenTools as Tools
open import HopfInvariantOne.Algebra.BoundedAdmissibleCandidates
open import LayerWords using (H; module A)
open Words using (Word)
open IsGroupHom

K = EM∙ ℤ/2
u : {n : ℕ} → H n (K n)
u = ST.∣ idfun∙ _ ∣₂

module Data {X : Pointed₀} (n d : ℕ) (g : H n X) (P : H (n + d) X → Type₀) where
  private module W = Raw.At X
  Test : Word → Type₀
  Test w = (p : Raw.output n w ≡ n + d) → P (subst (λ k → H k X) p (W.reduced-word n w g))

  Every : List Word → Type₀
  Every [] = Unit
  Every (w ∷ ws) = Test w × Every ws

  Checks = Every (candidates d d (d + d))

  lookup : {w : Word} {ws : List Word} → Member w ws → Every ws → Test w
  lookup here z = fst z
  lookup (next p) z = lookup p (snd z)

  abstract
    complete : Checks → (w : Word) (p : Words.degree w ≡ d) → Words.Admissible w →
      P (Red.At.Data.word X n w g d p)
    complete c w p a = lookup (enumerates d w a p) c _

module Span (k d : ℕ) (small : d < suc k) where
  n = suc k
  t = n + d
  private module B = Ind.At k d small
  abstract
    along : {X : Pointed₀} (f : X →∙ K n) (g : H n X) → ST.∣ f ∣₂ ≡ g →
      (P : H t X → Type₀) → ((x : H t X) → isProp (P x)) → P (0ₕ∙ t)
      → ({x y : H t X} → P x → P y → P (A._+_ X t x y))
      → Data.Checks n d g P
      → (x : H t (K n)) → P (coHomFun∙ t f x)
    along {X} f g eq P prop z add checks = B.span (λ x → P (coHomFun∙ t f x)) (λ _ → prop _)
      (subst P (sym (pres1 (snd (coHomHom∙ t f)))) z)
      (λ {x} {y} a b → subst P (sym (pres· (snd (coHomHom∙ t f)) x y)) (add a b))
      (λ w p a → subst P (sym (Tools.Along.natural f n B.fundamental w d p
        ∙ cong (λ x → Red.At.Data.word X n w x d p)
          (cong ST.∣_∣₂ (∘∙-idʳ f) ∙ eq))) (Data.complete n d g P checks w p a))

    whole : (P : H t (K n) → Type₀) → ((x : H t (K n)) → isProp (P x)) → P (0ₕ∙ t)
      → ({x y : H t (K n)} → P x → P y → P (A._+_ (K n) t x y))
      → Data.Checks n d u P → (x : H t (K n)) → P x
    whole P prop z add c = B.span P prop z add (Data.complete n d u P c)

abstract
  tested : {X : Pointed₀} {t : ℕ} (P : H t X → Type₀) (x : H t X) → P x
    → (p : t ≡ t) → P (subst (λ k → H k X) p x)
  tested {X} {t} P x ok p = subst P (sym (Tools.RedGroup.strip X t p x)) ok
