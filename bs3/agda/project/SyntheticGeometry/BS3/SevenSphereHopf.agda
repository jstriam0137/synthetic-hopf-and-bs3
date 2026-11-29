{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.SevenSphereHopf where

-- The actual Hopf family, total sphere, and fiber for a specified unital
-- multiplication on S7. Division is derived inside HopfJoin.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Connected
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Sn.Properties using (sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (joinSphereEquiv∙)
import Cubical.HITs.Susp as S
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.Functions.Fibration as Fib
import SyntheticGeometry.BS3.HopfJoin as Hopf
import SyntheticGeometry.BS3.CayleyPlane as Cayley

module Construction (multiply : S₊ 7 → S₊ 7 → S₊ 7)
  (unit-left : (x : S₊ 7) → multiply (ptSn 7) x ≡ x)
  (unit-right : (x : S₊ 7) → multiply x (ptSn 7) ≡ x) where

  module Fibration = Hopf.Construction (S₊∙ 7) multiply unit-left unit-right
    (isConnectedSubtr 2 6 (sphereConnected 7)) using (Family; pointed-total)
  open Fibration using (Family) public

  abstract
    total : (Σ (S₊ 8) Family , (S.north , ptSn 7)) ≃∙ S₊∙ 15
    total = compEquiv∙ Fibration.pointed-total (joinSphereEquiv∙ 7 7)
    inverse-total-point : invEq (total .fst) (ptSn 15) ≡ (S.north , ptSn 7)
    inverse-total-point = invEquiv∙ total .snd

  projection : S₊∙ 15 →∙ S₊∙ 8
  projection = (λ x → fst (invEq (total .fst) x)) , cong fst inverse-total-point

  base-fiber : (fiber (projection .fst) S.north , (ptSn 15 , projection .snd)) ≃∙ S₊∙ 7
  base-fiber .fst = compEquiv (Σ-cong-equiv-fst (invEquiv (total .fst))) (Fib.fiberEquiv Family S.north)
  base-fiber .snd = fromPathP (λ i → snd (inverse-total-point i))

  all-fibers : (y : S₊ 8) → PT.∥ fiber (projection .fst) y ≃ S₊ 7 ∥₁
  all-fibers y = Tr.rec PT.squash₁
    (λ p → subst (λ y → PT.∥ fiber (projection .fst) y ≃ S₊ 7 ∥₁) p PT.∣ base-fiber .fst ∣₁)
    (isConnectedPath 1 (isConnectedSubtr 2 7 (sphereConnected 8)) S.north y .fst)

  inclusion : S₊∙ 7 →∙ S₊∙ 15
  inclusion = (λ x → total .fst .fst (S.north , x)) , total .snd

  module Plane = Cayley.OctonionicAttachment projection using (Plane; line; attaching-cone; quotient-by-line)

