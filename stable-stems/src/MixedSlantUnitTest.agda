{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MixedSlantUnitTest where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.Truncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
import Cubical.ZCohomology.RingStructure.CupProduct as Cup
import JamesLowDimension as Dim
import MixedSlant as S
import MixedSlantCoefficient as C

private
  pair = S₊ 2 × S₊ 2
  σ : S₊ 4 → typ S.L
  σ = toSuspPointed (S₊∙ 4) .fst

  -- The swap is intentional. The inverse sphere-product coordinate
  -- reads the suspension variable in the first position.
  target : pair → coHomK 4
  target z = Cup._⌣ₖ_ {n = 2} {m = 2} T.∣ snd z ∣ₕ T.∣ fst z ∣ₕ

module On (φ : typ S.L → coHomK 4) (unit : (x : S₊ 4) → φ (σ x) ≡ T.∣ x ∣ₕ) where
  private
    connected : isConnectedFun 5 φ
    connected = isConnectedFunCancel σ φ 4
      (isConnectedFunSubtr 4 4 σ (isConnectedσ 3 {A = S₊∙ 4} (sphereConnected 4)))
      (subst (isConnectedFun 5) (sym (funExt unit))
        (isConnectedFunSubtr 5 1 _ (elim.isConnectedPrecompose
          (λ (x : S₊ 4) → T.∣_∣ₕ {n = 6} x) 6
          (λ P → T.elim (λ z → P z .snd) , λ _ → refl))))

    PairLift = (z : pair) → fiber φ (target z)
    lifted : PT.∥ PairLift ∥₁
    lifted = Dim.dim-pair (λ z → fiber φ (target z)) (λ z → connected (target z))

    Test = Σ[ h ∈ (S₊ 2 → typ S.W) ] (coHomFun 2 h ST.∣ S.slantClass φ ∣₂ ≡ C.sphere-class)

    evaluate : PairLift → Test
    evaluate section = S.mixedVariation f , (Read.integer-coefficient (pos 1)
      (on-top ∙ sym (rUnitₕ 4 C.product-class)) ∙ rUnitₕ 2 C.sphere-class)
      where
      f : pair → typ S.L
      f z = fst (section z)
      module Read = C.On φ f

      on-top : Read.top ≡ C.product-class
      on-top = cong ST.∣_∣₂ (funExt (λ z → snd (section (snd z , fst z))))

  abstract
    unit-test : PT.∥ Test ∥₁
    unit-test = PT.map evaluate lifted
