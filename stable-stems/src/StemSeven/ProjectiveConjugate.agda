{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ProjectiveConjugate where

-- Conjugating the tautological circle bundle on the finite projective
-- stages, with its actual maps on the total spaces and attaching cells.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (-ₖ_; cong-₂)
open import Cubical.HITs.Susp using (suspFun; merid)
import Cubical.HITs.Join as Join
import Cubical.HITs.Pushout as P
open import TorusSmallRestriction using (BT)
open import StemSeven.ProjectiveExtension using (module CP)

conjugateBT : typ BT → typ BT
conjugateBT x = -ₖ_ {G = ℤAbGroup} {n = 2} x

α : typ (Ω BT) → typ (Ω BT)
α = cong conjugateBT

negated : (ω : typ (Ω BT)) → α ω ≡ sym ω
negated ω = cong-₂ {G = ℤAbGroup} 0 ω

coord : (n : ℕ) (b : typ BT) → CP.coordinates n b → CP.coordinates n (conjugateBT b)
coord zero b = cong conjugateBT
coord (suc n) b = Join.join→ (coord n b) (cong conjugateBT)
D : (n : ℕ) → CP.coordinates n (pt BT) → CP.coordinates n (pt BT)
D n = coord n (pt BT)

conjugate : (n : ℕ) → CP.HP n → CP.HP n
conjugate n (b , a) = conjugateBT b , coord n b a
total : (n : ℕ) → CP.Total n → CP.Total n
total n (x , p) = conjugate n x , cong conjugateBT p

inclusion : (n : ℕ) (x : CP.HP n) →
  conjugate (suc n) (CP.inclusion n x) ≡ CP.inclusion n (conjugate n x)
inclusion n x = refl
projection : (n : ℕ) (u : CP.Total n) →
  CP.projection n (total n u) ≡ conjugate n (CP.projection n u)
projection n u = refl

abstract
  coord-natural : (n : ℕ) (u : CP.Total n) →
    fst (CP.total-coordinates n) (total n u) ≡ D n (fst (CP.total-coordinates n) u)
  coord-natural n ((b , a) , p) = J (λ b p → (a : CP.coordinates n b) →
    fst (CP.total-coordinates n) (total n ((b , a) , p)) ≡
    D n (fst (CP.total-coordinates n) ((b , a) , p)))
    (λ z → transportRefl (D n z) ∙ cong (D n) (sym (transportRefl z))) p a

private
  B = P.Pushout (CP.projection 0) (λ _ → tt)
  A = typ (Ω BT)
  step : B → P.PushoutSusp A
  step = fst (P.pushoutEquiv (CP.projection 0) (λ _ → tt) (λ _ → tt) (λ _ → tt)
    (CP.total-coordinates 0) CP.HP0-equiv (idEquiv Unit) refl refl)

  seam : (b : typ BT) (p q : pt BT ≡ b) →
    (λ i → fst CP.line-suspension (b , Join.push p q i))
    ≡ merid (fst (CP.total-coordinates 0) ((b , p) , q))
  seam b p q = cong (cong (P.PushoutSusp→Susp ∘ step))
    (sym (doubleCompPath-filler refl path refl)) ∙ cong (cong P.PushoutSusp→Susp)
    (sym (doubleCompPath-filler refl path' refl))
    where
    path : Path B (P.inl (b , p)) (P.inr tt)
    path = P.push ((b , p) , q)
    path' : Path (P.PushoutSusp A) (P.inl tt) (P.inr tt)
    path' = P.push (fst (CP.total-coordinates 0) ((b , p) , q))

abstract
  line-natural : (x : CP.HP 1) →
    fst CP.line-suspension (conjugate 1 x) ≡ suspFun α (fst CP.line-suspension x)
  line-natural (b , Join.inl x) = refl
  line-natural (b , Join.inr x) = refl
  line-natural (b , Join.push p q i) j =
    (seam (conjugateBT b) (cong conjugateBT p) (cong conjugateBT q)
      ∙ cong merid (coord-natural 0 ((b , p) , q))
      ∙ cong (cong (suspFun α)) (sym (seam b p q))) j i
