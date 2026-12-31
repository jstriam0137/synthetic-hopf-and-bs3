{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ExactChartUnder where

-- Pull back a chart along the first map of an exact sequence
-- 0 → X → Y → Z, preserving the values of marked elements.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open IsGroupHom

module Under {X Y Z D : Group₀} (i : GroupHom X Y) (p : GroupHom Y Z)
  (mono : isInjective i) (vanish : (x : fst X) → isInKer p (fst i x))
  (exact : (y : fst Y) → isInKer p y → isInIm i y)
  (e : GroupEquiv D Y) where
  read = compGroupHom (GroupEquiv→GroupHom e) p
  private
    u = compGroupHom i (GroupEquiv→GroupHom (invGroupEquiv e))
    up : GroupHom X (kerGroup read)
    fst up x = fst u x , (cong (fst p) (secEq (fst e) _) ∙ vanish x)
    snd up = makeIsGroupHom λ x y → kerGroup≡ read (pres· (snd u) x y)

    abstract
      inj : isInjective up
      inj x h = mono x (sym (secEq (fst e) _) ∙ cong (fst (fst e)) (cong fst h) ∙ pres1 (snd e))

      onto : isSurjective up
      onto (v , t) = T.map (λ { (x , q) → x , kerGroup≡ read
        (cong (invEq (fst e)) q ∙ retEq (fst e) v) }) (exact (fst (fst e) v) t)

    code : GroupEquiv X (kerGroup read)
    code = BijectionIsoToGroupEquiv (bijIso up inj onto)

  chart : GroupEquiv (kerGroup read) X
  chart = invGroupEquiv code

  abstract
    marked : (v : fst (kerGroup read)) → fst i (fst (fst chart) v) ≡ fst (fst e) (fst v)
    marked v = sym (secEq (fst e) _) ∙ cong (fst (fst e)) (cong fst (secEq (fst code) v))
