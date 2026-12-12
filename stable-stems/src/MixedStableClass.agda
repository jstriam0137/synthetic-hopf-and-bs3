{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module MixedStableClass where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Transport using (substComposite; transport⁻Transport)
open import Cubical.Foundations.Univalence using (uaβ)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (merid; toSuspPointed)
import Cubical.HITs.Truncation as T
import Cubical.HITs.James.Base as W
import Cubical.HITs.James.LoopSuspEquiv as JL
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.ZCohomology.GroupStructure using (rUnitₖ)
import JamesThreeLetterProduct as Words
import LoopSphereCube as James
import ThreeCellLift as Lift
import SignedProjectiveCube as O

private
  sphere = S₊∙ 2
  conn = isConnectedSubtr 2 1 (sphereConnected 2)
  code = JL.Code sphere conn
  σ = toSuspPointed sphere .fst
  meridian : (x : S₊ 2) (w : W.James sphere) → subst code (merid x) w ≡ x W.∷ w
  meridian x w = uaβ (_ , JL.isEquiv∷ sphere conn x) w
  singleton : (x : S₊ 2) → JL.ΩΣ≃J sphere conn .fst (σ x) ≡ x W.∷ W.[]
  singleton x = substComposite code (merid x) (sym (merid (ptSn 2))) W.[]
    ∙ cong (subst code (sym (merid (ptSn 2)))) (meridian x W.[]
      ∙ W.unit (x W.∷ W.[]) ∙ sym (meridian (ptSn 2) _))
    ∙ transport⁻Transport (cong code (merid (ptSn 2))) _

bottom-sphere = Lift.DoubleUnit.g .fst
bottom-inclusion = λ (x : S₊ 2) → bottom-sphere (σ x)

abstract
  stable-on-bottom : (x : S₊ 2) → O.stable-class (bottom-inclusion x) ≡ T.∣ x ∣ₕ
  stable-on-bottom x = sym (O.stable-reads (σ x)) ∙ cong Words.linear (singleton x)
    ∙ rUnitₖ 2 T.∣ x ∣ₕ

  bottom-connected : isConnectedFun 4 bottom-inclusion
  bottom-connected = isConnectedComp _ _ 4
    (isConnectedFunSubtr 4 1 bottom-sphere Lift.DoubleUnit.connected)
    (isConnectedσ 1 (sphereConnected 2))

  stable-connected : isConnectedFun 4 O.stable-class
  stable-connected = isConnectedFunCancel bottom-inclusion O.stable-class 3
    (isConnectedFunSubtr 3 1 _ bottom-connected)
    (subst (isConnectedFun 4) (sym (funExt stable-on-bottom))
      (elim.isConnectedPrecompose (λ (x : S₊ 2) → T.∣_∣ₕ {n = 4} x) 4
        (λ P → T.elim (λ z → P z .snd) , λ _ → refl)))
