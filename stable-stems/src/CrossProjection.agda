{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=120 #-}
module CrossProjection where

-- A null multiple of the suspension of the loop-associator Hopf map
-- makes the two families comparable on the fourth projective stage.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Foundations.Pointed using (Pointed; typ; pt; _≃∙_)
open import Cubical.Data.Nat using (ℕ; zero; suc; _·_)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (merid; toSusp)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
open import StemSeven.ProjectiveExtension using (module CP)
open import StemSeven.JamesThirdStem using (EtaOnto)
import SyntheticGeometry.BS3.LoopMultiplication as L
import SyntheticGeometry.BS3.OctonionicHopf as O
import CofiberLoopPower
import HopfMeridianExtension
open import CrossLow using (Q∙)
open import CrossBase using (Seven; twice)
open import CrossPower using (bottom)
import CrossDiagonal

module On {ℓ : Level} (P : Pointed ℓ) (e : Q∙ ≃∙ Ω P) (c : isConnected 2 (typ P)) where
  module X = CrossDiagonal.On P e c
  module H = O.Construction P e (L.multiply P Q∙ e)
    (L.unit-left P Q∙ e) (L.unit-right P Q∙ e) (L.preserves P Q∙ e)
    (λ x y z → sym (L.associator P Q∙ e x y z))
  module Power = CofiberLoopPower.On 14 (S₊∙ 8) H.projection
  module M (k : ℕ) = X.C.Marked (fst H.coordinates) k

  private
    module V = HopfMeridianExtension.On (S₊∙ 7) H.octonion-product
      H.octonion-left-unit H.octonion-right-unit (isConnectedSubtr 2 6 (sphereConnected 7))
    module Law (k : ℕ) = V.For (fst H.total) (bottom k)
    mark = fst (fst H.coordinates)

    same : (k : ℕ) (x : S₊ 8) → fst (Power.power k) x ≡ bottom k x
    same zero x = refl
    same (suc k) x = cong (toSusp (S₊∙ 8) x ∙_) (same k x)

    read : (k : ℕ) → Power.Extension k → M.D.Law k
    read k (g , h) z w =
      Law.extension→law k (g , λ x → h x ∙ same k x) (mark (twice z)) (mark (twice w))
      ∙ cong (λ a → cong (bottom k) (merid (mark a)))
        (cong₂ H.Double.multiply (retEq (fst H.coordinates) (twice z))
          (retEq (fst H.coordinates) (twice w)))

  abstract
    constant : EtaOnto → (k : ℕ) → Power.Extension k → T.∥ X.C.Constant (16 · k) (pt P) ∥₁
    constant eta k h = M.close k eta (read k h)

  module At (t : CrossDiagonal.T → typ P) (base : t CrossDiagonal.o ≡ pt P)
    (over : (u : CP.HP 3) → X.C.HT (t (fst u)) (t (fst u))) where
    module D = X.At t base over
    open D public using (HS; HT; Maps; Result; marked)

    abstract
      extend : EtaOnto → (k : ℕ) → Power.Extension k → T.∥ Result (16 · k) ∥₁
      extend eta k h = T.map (D.Build.result (16 · k)) (constant eta k h)
