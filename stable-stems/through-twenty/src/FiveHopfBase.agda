{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FiveHopfBase where

-- The cofiber of the fivefold sum on K(ℤ,21), based at the
-- zero of its bottom copy. The construction uses no choices.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.ZCohomology.Base using (coHomK; coHomK-ptd)
open import Cubical.ZCohomology.GroupStructure using (0ₖ; _+ₖ_; lUnitₖ)
open import Cubical.ZCohomology.Properties using (isConnectedKn)

K = coHomK-ptd 21
ι : S₊∙ 21 →∙ K
ι = Tr.∣_∣ₕ , refl
μ : coHomK 21 → coHomK 21
μ x = x +ₖ (x +ₖ (x +ₖ (x +ₖ x)))

private
  u = 0ₖ 21
  t : coHomK 21 → coHomK 21
  t x = _+ₖ_ {n = 21} u x
  z = lUnitₖ 21 u
μ∙ : K →∙ K
μ∙ = μ , cong t (cong t (cong t z ∙ z) ∙ z) ∙ z

T : Pointed₀
T = P.cofib μ , P.inr (0ₖ 21)

j : K →∙ T
j = P.inr , refl

abstract
  bottom : isConnected 22 (typ K)
  bottom = isConnectedKn 20

  fibres : isConnectedFun 21 μ
  fibres = isConnectedFunCancel' μ (λ _ → tt) 21
    (isConnected→isConnectedFun _ bottom)
    (isConnected→isConnectedFun _ (isConnectedSubtr 21 1 bottom))

  connected : isConnected 22 (typ T)
  connected = isConnectedCofib 20 {f = μ} fibres
