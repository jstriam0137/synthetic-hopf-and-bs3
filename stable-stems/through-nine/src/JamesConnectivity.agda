{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesConnectivity where

-- Compare the fibre of the second James collapse to the fibre of h.
-- The bottom map has a prescribed projection. In dimension two, any
-- two choices of the remaining nullhomotopy merely agree.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Path using (compPathl-isEquiv; compPathr-isEquiv)
open import Cubical.Foundations.HLevels using (isOfHLevelΠ)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import SyntheticGeometry.Cellular.HomotopyDimension using (sphere)
import JamesRimPrimaryLift as J
import JamesRimBottomConnectivity as Rim
import JamesTest
import JamesFibreComparison as Comparison

private
  module Read = J.J₂.LoopComparison 2 (sphereConnected 2) (isConnectedSubtr 2 1 (sphereConnected 2))

  pull : {A B : Type₀} (f : A → B) (P : B → Type₀) → Σ A (P ∘ f) → Σ B P
  pull f P (a , z) = f a , z

  pull-connected : {A B : Type₀} (f : A → B) (P : B → Type₀) →
    isConnectedFun 5 f → isConnectedFun 5 (pull f P)
  pull-connected f P c = elim.isConnectedPrecompose (pull f P) 5 λ Q →
    let R = λ b → ((z : P b) → fst (Q (b , z))) ,
                    isOfHLevelΠ 5 (λ z → snd (Q (b , z)))
        extend = elim.isIsoPrecompose f 5 R c
    in (λ g b → Iso.inv extend (λ a z → g (a , z)) (fst b) (snd b)) ,
       (λ g → funExt λ a → funExt⁻ (elim.isIsoPrecomposeβ f 5 R c
         (λ x z → g (x , z)) (fst a)) (snd a))

module On (h : JamesTest.James) (p : JamesTest.Agreement h) where
  module L = Comparison.On h p
  module F = π'LES h

  private
    σ = toSuspPointed (S₊∙ 4)
    P : typ (Ω (S₊∙ 3)) → Type₀
    P x = fst h x ≡ refl

    edge : (x : typ J.stage) → fst h (fst J.read-word x) ≡ fst σ (fst J.collapse x)
    edge x i = fst (p i) x

    change : (x : typ J.stage) → fst J.collapse x ≡ pt (S₊∙ 4) → P (fst J.read-word x)
    change x q = edge x ∙ cong (fst σ) q ∙ snd σ

    change-connected : (x : typ J.stage) → isConnectedFun 5 (change x)
    change-connected x = isConnectedComp (edge x ∙_) _ 5
      (isEquiv→isConnected _ (compPathl-isEquiv (edge x)) 5)
      (isConnectedComp (_∙ snd σ) (cong (fst σ)) 5
        (isEquiv→isConnected _ (compPathr-isEquiv (snd σ)) 5)
        (isConnectedCong 5 (fst σ)
          (isConnectedFunSubtr 6 2 _ (isConnectedσ 3 {A = S₊∙ 4} (sphereConnected 4)))))

    mapF : typ J.Q.fib → typ F.fib
    mapF = pull (fst J.read-word) P ∘ TotalFun change

    stage-bottom : S₊ 2 → typ F.fib
    stage-bottom = mapF ∘ fst J.bottom

    stage-connected : isConnectedFun 5 stage-bottom
    stage-connected = isConnectedComp mapF (fst J.bottom) 5
      (isConnectedComp (pull (fst J.read-word) P) (TotalFun change) 5
        (pull-connected _ P (isConnectedFunSubtr 5 1 _ Read.cell→Ω-connected))
        (FunConnected→TotalFunConnected change 5 change-connected))
      Rim.bottom-connected

    path : (x : S₊ 2) → fst (stage-bottom x) ≡ fst (fst L.j x)
    path x = cong (λ f → fst f x) J.bottom-unit

    square : S₊ 2 → Type₀
    square x = PathP (λ i → P (path x i)) (snd (stage-bottom x)) (snd (fst L.j x))

    connection : (x : S₊ 2) → isConnected 3 (square x)
    connection x = isConnectedPathP 3 {A = λ i → P (path x i)}
      (isConnectedPath 4 (isConnectedPath 5 (sphereConnected 5) _ _) _ _) _ _

    compare : T.∥ stage-bottom ≡ fst L.j ∥₁
    compare = T.map (λ q i x → path x i , q x i) (sphere 2 square connection)

  abstract
    connected : isConnected 5 (typ L.G.fib)
    connected = T.rec isPropIsContr
      (λ e → subst (isConnectedFun 5) e stage-connected (pt F.fib)) compare

    connected-four : isConnected 4 (typ L.G.fib)
    connected-four = isConnectedSubtr 4 1 connected
