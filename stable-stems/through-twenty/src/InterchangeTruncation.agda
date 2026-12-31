{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module InterchangeTruncation where

-- The obstruction survives a finite truncation of the target.
-- Maps from the product cost 36 degrees and the square costs two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import SyntheticGeometry.Cellular.HomotopyDimension using (sphere)
open import StemSeven.JamesDimension using (section-connectivity)
open import EvenSquareNorm using (Zero)
import InterchangePaths as I
import CancelTurns as D
open import EighteenInterchange using (P; X; Y; M; swap; obstruction)

Z = Tr.hLevelTrunc 40 (S₊ 37)
z : Z
z = Tr.∣ pt (S₊∙ 37) ∣ₕ
V = z ≡ z
include : typ Y → V
include = cong Tr.∣_∣ₕ
post : M → P → V
post = include ∘_

private
  abstract
    connected : isConnectedFun 40 {A = S₊ 37} {B = Z} Tr.∣_∣ₕ
    connected = elim.isConnectedPrecompose _ 40 (λ P₀ → Tr.elim (λ x → P₀ x .snd) , λ _ → refl)

    high : isConnectedFun 3 post
    high v = isConnectedRetract 3 read write (λ _ → refl)
      (section-connectivity 18 (sphere 18) 3 _
        (λ x → section-connectivity 18 (sphere 18) 21 _
          (λ y → isConnectedCong 39 Tr.∣_∣ₕ connected (v (x , y)))))
      where
      S : Type
      S = (x y : typ X) → fiber include (v (x , y))
      read : fiber post v → S
      read (g , p) x y = g (x , y) , λ j → p j (x , y)
      write : S → fiber post v
      write q = (λ b → fst (q (fst b) (snd b))) , λ j b → snd (q (fst b) (snd b)) j

    recover : (f : M) → Zero swap (post f) refl → T.∥ Zero swap f refl ∥₁
    recover f (p , t) = T.rec T.squash₁ step
      (isConnectedSuc→isSurjection (isConnectedCong 2 post high {swap f} {f}) p)
      where
      step : Σ[ q ∈ swap f ≡ f ] cong post q ≡ p → T.∥ Zero swap f refl ∥₁
      step (q , a) = T.map (λ z → q , fst z) (isConnectedSuc→isSurjection
        (isConnectedCong 1 (cong post) (isConnectedCong 2 post high)
          {D._⊕_ (cong swap q) q} {refl})
        (I.map post (cong swap q) q ∙ cong₂ D._⊕_ (cong (cong swap) a) a ∙ t))

abstract
  base : isConnected 37 Z
  base = isConnectedFun→isConnected 37 (isConnectedFunCancel Tr.∣_∣ₕ (λ _ → tt) 36
    (isConnectedFunSubtr 36 4 _ connected)
    (isConnected→isConnectedFun 37 (isConnectedSubtr 37 1 (sphereConnected 37))))

  witness : Σ[ v ∈ (P → V) ] (Zero swap v refl → ⊥)
  witness = let f , d = obstruction in post f , λ r → T.rec isProp⊥ d (recover f r)
