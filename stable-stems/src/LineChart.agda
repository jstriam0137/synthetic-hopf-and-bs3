{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LineChart where

-- Compare the two suspension coordinates on the projective line.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Susp using (Susp; suspFun; merid)
import Cubical.HITs.Join as Jn
import Cubical.HITs.Pushout as P
open import DiagonalTorus using (Line; o)
open import ProjectiveThom using (module CP; module Block)

module A = Block 0
private
  cell = P.Pushout (CP.projection 0) (λ _ → tt)
  to-susp : cell → Susp (Line o)
  to-susp = λ z → P.PushoutSusp→Susp (fst (P.pushoutEquiv (CP.projection 0) (λ _ → tt)
    (λ _ → tt) (λ _ → tt) (CP.total-coordinates 0) CP.HP0-equiv (idEquiv Unit) refl refl) z)

abstract
  line-chart : (z : CP.HP 1) → fst CP.line-suspension z ≡ A.collapse z
  line-chart (x , Jn.inl a) = refl
  line-chart (x , Jn.inr p) = refl
  line-chart (x , Jn.push a p i) j =
    (cong (cong to-susp) (sym (doubleCompPath-filler refl r refl))
      ∙ cong (cong P.PushoutSusp→Susp) (sym (doubleCompPath-filler refl s refl))) j i
    where
    r : Path cell (P.inl (x , a)) (P.inr tt)
    r = P.push ((x , a) , p)
    s : Path (P.PushoutSusp (Line o)) (P.inl tt) (P.inr tt)
    s = P.push (CP.total-coordinates 0 .fst ((x , a) , p))
