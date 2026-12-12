{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ProjectiveBasis where

-- Evaluate bundle squaring on the projective line, retaining an
-- actual homotopy after passage to the loop-suspension unit.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (doubleCompPath-elim; rUnit; rCancel)
open import Cubical.Foundations.Pointed
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.HITs.Susp using (Susp; north; south; merid; suspFun; toSusp)
open import Cubical.HITs.Sn using (S₊∙; ptSn)
open import TorusSmallRestriction using (BT)
open import StemSeven.ProjectiveExtension using (module CP; circle; basis; power; L)
open import StemSeven.ProjectiveDouble using (α; line-natural; square)
open import StemSeven.CirclePower using (scale; diag; dbl)

private
  A = typ (Ω BT)
  g : Susp A → L
  g x = toSusp (S₊∙ 2) (suspFun (fst circle) x)

  c : g north ≡ refl
  c = rCancel (merid (ptSn 2))
  p : (a : A) → g north ≡ g south
  p a = cong g (merid a)
  d : g south ≡ refl
  d = sym (sym c ∙ p refl)

  action : A → Path L refl refl
  action a = sym c ∙∙ p a ∙∙ d
  base : action refl ≡ refl
  base = doubleCompPath-elim (sym c) (p refl) d ∙ rCancel (sym c ∙ p refl)

  normal : Susp A → L
  normal north = refl
  normal south = refl
  normal (merid a i) = action a i

  compare : (x : Susp A) → g x ≡ normal x
  compare north = c
  compare south = d
  compare (merid a i) j = doubleCompPath-filler (sym c) (p a) d j i

  step : (x : Susp A) → normal (suspFun α x) ≡ dbl (normal x)
  step north = rUnit refl
  step south = rUnit refl
  step (merid a i) j =
    (_◁_ {A = λ k → rUnit (refl {x = ptSn 3}) k ≡ rUnit refl k}
      (scale action base a) (diag (action a))) j i

  law : (x : Susp A) → g (suspFun α x) ≡ dbl (g x)
  law x = compare (suspFun α x) ∙ step x ∙ cong dbl (sym (compare x))

abstract
  twice : (x : CP.HP 1) → basis (square 1 x) ≡ power 2 (basis x)
  twice x = cong g (line-natural x) ∙ law (fst CP.line-suspension x)
    ∙ cong (basis x ∙_) (rUnit (basis x))
