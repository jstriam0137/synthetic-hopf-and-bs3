{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.DirectionAtPole where

-- Identifying directions at one actual pole only needs the two endpoint
-- readbacks of its sphere chart.  A separate global frame chart is not
-- required for the connected pole inclusion.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function hiding (flip)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false)
import Cubical.HITs.Join as Join
import Cubical.HITs.Susp as Susp
import Cubical.HITs.Truncation as Tr
open import SyntheticGeometry.BS3.ProjectivePlane using (TwoPointSets; two-point-origin)
open import SyntheticGeometry.BS3.Polar.PlaneCofiber using (Marked; marked-contractible)
open import SyntheticGeometry.BS3.Polar.CircleTruncation using (CircleModel; equator-at-poles)
import SyntheticGeometry.BS3.TwoPointSymmetry as Two

flip : (T : TwoPointSets) → T .fst → T .fst
flip T = Two.Swap.flip (T .fst) (T .snd)

PoleDirection : (T : TwoPointSets) (C : Type₀) → T .fst → Type₀
PoleDirection T C s = Path (Tr.∥ Join.join (T .fst) C ∥ 4)
  Tr.∣ Join.inl s ∣ₕ Tr.∣ Join.inl (flip T s) ∣ₕ

private
  standard : (C : Type₀) → CircleModel C → C ≃ PoleDirection two-point-origin C true
  standard C circle = compEquiv (equator-at-poles C circle) (invEquiv to-suspension)
    where
    chart : Join.join Bool C ≃ Susp.Susp C
    chart = compEquiv (isoToEquiv Join.join-comm) (invEquiv Susp.Susp≃joinBool)
    coefficient : Tr.∥ Join.join Bool C ∥ 4 ≃ Tr.∥ Susp.Susp C ∥ 4
    coefficient = Tr.trunc-respects-≃ 4 chart
    end : coefficient .fst Tr.∣ Join.inl (flip two-point-origin true) ∣ₕ ≡ Tr.∣ Susp.south ∣ₕ
    end = cong (λ b → coefficient .fst Tr.∣ Join.inl b ∣ₕ)
      (Two.flip-bool (two-point-origin .snd) true)
    to-suspension : PoleDirection two-point-origin C true
      ≃ Path (Tr.∥ Susp.Susp C ∥ 4) Tr.∣ Susp.north ∣ₕ Tr.∣ Susp.south ∣ₕ
    to-suspension = compEquiv
      (congEquiv {x = Tr.∣ Join.inl true ∣ₕ} {y = Tr.∣ Join.inl (flip two-point-origin true) ∣ₕ} coefficient)
      (compPathrEquiv end)

at-signed-pole : (T : TwoPointSets) (s : T .fst) (C : Type₀)
  → CircleModel C → C ≃ PoleDirection T C s
at-signed-pole T s = subst
  (λ (z : Marked) → (C : Type₀) → CircleModel C → C ≃ PoleDirection (z .fst) C (z .snd))
  (marked-contractible .snd (T , s)) standard

module FromChart (V : Type₀) (anti : V → V) (T : TwoPointSets) (C : Type₀)
  (circle : CircleModel C) (chart : V ≃ Join.join (T .fst) C)
  (pole : V) (s : T .fst)
  (at-pole : chart .fst pole ≡ Join.inl s)
  (at-opposite : chart .fst (anti pole) ≡ Join.inl (flip T s)) where
  private
    coefficient : Tr.∥ V ∥ 4 ≃ Tr.∥ Join.join (T .fst) C ∥ 4
    coefficient = Tr.trunc-respects-≃ 4 chart
    direction-coordinate : Path (Tr.∥ V ∥ 4) Tr.∣ pole ∣ₕ Tr.∣ anti pole ∣ₕ
      ≃ PoleDirection T C s
    direction-coordinate = compEquiv
      (congEquiv {x = Tr.∣ pole ∣ₕ} {y = Tr.∣ anti pole ∣ₕ} coefficient)
      (compEquiv (compPathlEquiv (sym (cong Tr.∣_∣ₕ at-pole)))
        (compPathrEquiv (cong Tr.∣_∣ₕ at-opposite)))
  equivalence : C ≃ Path (Tr.∥ V ∥ 4) Tr.∣ pole ∣ₕ Tr.∣ anti pole ∣ₕ
  equivalence = compEquiv (at-signed-pole T s C circle) (invEquiv direction-coordinate)
