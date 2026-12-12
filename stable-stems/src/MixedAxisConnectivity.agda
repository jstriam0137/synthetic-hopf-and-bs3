{-# OPTIONS --safe --cubical --guardedness --syntactic-equality=1 #-}
module MixedAxisConnectivity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.HITs.Sn.Base using (S₊)
open import Cubical.HITs.Sn.Properties using (sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (joinSphereEquiv∙)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
import Cubical.HITs.Truncation as Tr
import Cubical.Functions.Fibration as Fib
import SyntheticGeometry.BS3.Polar.JoinMaps as J
import TorusSmallRestriction as Small
import SmallProjectiveDesuspension as Stage

module CP = Stage.CP

private
  j₃ : CP.coordinates 1 (pt Small.BT) ≃ S₊ 3
  j₃ = compEquiv (J.map-equiv Stage.circle Stage.circle) (fst (joinSphereEquiv∙ 1 1))

  abstract
    plane : isConnectedFun 4 (CP.classifier 1)
    plane b = Tr.rec isPropIsContr (λ p → subst (λ u → isConnected 4 (fiber (CP.classifier 1) u)) p
      (isConnectedRetractFromIso 4 (equivToIso
        (compEquiv (Fib.fiberEquiv (CP.coordinates 1) (pt Small.BT)) j₃))
        (sphereConnected 3))) (fst (isConnectedPath 1
          (isConnectedSubtr 2 1 (isConnectedEM {G' = ℤAbGroup} 2)) (pt Small.BT) b))

  -- Keep the two equivalences as variables while comparing their inverses.
  pre : {A B C : Type₀} (f : B → C) (e : B ≃ A) →
    isConnectedFun 4 f → isConnectedFun 4 (λ x → f (invEq e x))
  pre f e c = isConnectedComp f (invEq e) 4 c
    (isEquiv→isConnected (invEq e) (snd (invEquiv e)) 4)

  post : {A B C : Type₀} (e : C ≃ B) (f : A → B) →
    isConnectedFun 4 f → isConnectedFun 4 (λ x → invEq e (f x))
  post e f c = isConnectedComp (invEq e) f 4
    (isEquiv→isConnected (invEq e) (snd (invEquiv e)) 4) c

-- Compare the inverses before specializing the projective sphere chart.
-- This leaves the full projective coordinates out of conversion.
module WithChart (chart : CP.HP 1 ≃ S₊ 2) where
  line : S₊ 2 → typ Small.BT
  line x = CP.classifier 1 (invEq chart x)

  abstract
    line-connected : isConnectedFun 4 line
    line-connected = pre (CP.classifier 1) chart plane

-- Likewise keep the second, independent comparison as a variable.
module WithModel (chart : typ Small.BT ≃ Tr.∥ S₊ 2 ∥ 4) where
  model : S₊ 2 → typ Small.BT
  model x = invEq chart Tr.∣ x ∣

  abstract
    model-connected : isConnectedFun 4 model
    model-connected = post chart (Tr.∣_∣ₕ {n = 4})
      (elim.isConnectedPrecompose (λ (x : S₊ 2) → Tr.∣_∣ₕ {n = 4} x) 4
        (λ P → Tr.elim (λ z → P z .snd) , λ _ → refl))
