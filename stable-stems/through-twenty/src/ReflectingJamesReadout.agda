{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ReflectingJamesReadout where

-- The same normalized James extension as PointedJamesReadout.
-- Expose the ordered pairs to support reflection at the level of words.
-- The empty word already evaluates to the constant loop.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv
open import Cubical.HITs.Sn
open import Cubical.HITs.Susp using (toSuspPointed)
open import Cubical.HITs.Wedge.Base using (_⋁_; ⋁↪; fold⋁)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.James.Inductive.Base as W
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
import JamesRimPrimaryLift as J
import Cubical.HITs.James.LoopSuspEquiv as Loop
import Cubical.HITs.James.Base as Words
import Cubical.HITs.SequentialColimit as Colim
import OrderedJamesPairs as Pairs
open import TwoSphereWedgeSections using (wedge-sections)

private
  X = S₊∙ 2
  Y = S₊∙ 5
  Z = Ω Y
  σ = toSuspPointed (S₊∙ 4)
  s = fst σ
  e = J.J₂.C≃J₂
  j = J.J₂.Stage.𝕁₂≃P[X×X←X⋁X→X]

  one : typ X → J.J₂.Stage.𝕁 1
  one x = x W.∷ W.[]
  two : typ X → typ X → J.J₂.Stage.𝕁 2
  two x y = x W.∷ one y

  target : J.J₂.Stage.𝕁 2 → typ Z
  target w = s (fst J.collapse (invEq e w))

  one-null : (x : typ X) → target (W.incl (one x)) ≡ refl
  one-null x = cong (s ∘ fst J.collapse)
    (cong (invEq e) (sym (at x)) ∙ retEq e (P.inr x)) ∙ snd σ
    where
    at : (x : typ X) → fst e (P.inr x) ≡ W.incl (one x)
    at x = cong (invEq j ∘ fst J.J₂.M≃J₂push) (retEq J.J₂.M≃C (P.inr x))
      ∙ retEq j (W.incl (one x))

  pair : typ X → typ X → typ Z
  pair = λ x y → target (two x y)
  right-base : (x : typ X) → pair x (pt X) ≡ refl
  right-base x = cong target (cong (x W.∷_) (sym (W.unit W.[]))
    ∙ sym (W.incl∷ x W.[])) ∙ one-null x
  left-base : (y : typ X) → pair (pt X) y ≡ refl
  left-base y = cong target (sym (W.unit (one y))) ∙ one-null y

  module H = Pairs.Pairs X Y pair right-base left-base
  module Read = J.J₂.LoopComparison 2 (sphereConnected 2) (isConnectedSubtr 2 1 (sphereConnected 2))
  toWords : J.J₂.Stage.𝕁 2 → Words.James X
  toWords w = fst Read.∞≃words (Colim.incl w)

  pairs₂ : J.J₂.Stage.𝕁 2 → typ Z
  pairs₂ = H.all-pairs ∘ toWords

  read-two : (x y : typ X) → toWords (two x y) ≡ x Words.∷ y Words.∷ Words.[]
  read-two x y i = transportRefl x i Words.∷ transportRefl y i Words.∷ Words.[]
  read-one : (x : typ X) → toWords (W.incl (one x)) ≡ x Words.∷ Words.[]
  read-one x = cong toWords (W.unit (one x)) ∙ read-two (pt X) x ∙ sym (Words.unit _)
  code = Loop.ΩΣ≃J X (isConnectedSubtr 2 1 (sphereConnected 2))
  read : typ (Ω (S₊∙ 3)) → typ Z
  read = H.all-pairs ∘ fst code

  V = P.Pushout (⋁↪ {A = X} {B = X}) fold⋁
  l r : V → typ Z
  l = pairs₂ ∘ invEq j
  r = target ∘ invEq j
  on-product : (p : typ X × typ X) → l (P.inl p) ≡ r (P.inl p)
  on-product (x , y) = cong pairs₂ (retEq j (two x y))
    ∙ cong H.all-pairs (read-two x y) ∙ H.two-law x y ∙ cong target (sym (retEq j (two x y)))
  on-sphere : (x : typ X) → l (P.inr x) ≡ r (P.inr x)
  on-sphere x = cong pairs₂ (retEq j (W.incl (one x)))
    ∙ cong H.all-pairs (read-one x) ∙ H.one-law x ∙ sym (one-null x) ∙ cong target (sym (retEq j (W.incl (one x))))

  squares : (w : X ⋁ X) → Type₀
  squares w = PathP (λ i → l (P.push w i) ≡ r (P.push w i))
    (on-product (⋁↪ w)) (on-sphere (fold⋁ w))
  connected-squares : (w : X ⋁ X) → isConnected 3 (squares w)
  connected-squares w = isConnectedPathP 3
    (isConnectedPath 4 (isConnectedPath 5 (sphereConnected 5) _ _) _ _) _ _

  assemble : ((w : X ⋁ X) → squares w) → (z : V) → l z ≡ r z
  assemble h (P.inl p) = on-product p
  assemble h (P.inr x) = on-sphere x
  assemble h (P.push w i) = h w i

  compare : PT.∥ ((w : J.J₂.Stage.𝕁 2) → pairs₂ w ≡ target w) ∥₁
  compare = PT.map (λ h w → cong pairs₂ (sym (retEq j w)) ∙ assemble h (fst j w)
    ∙ cong target (retEq j w)) (wedge-sections squares connected-squares)

  via : ((w : J.J₂.Stage.𝕁 2) → pairs₂ w ≡ target w)
    → (c : typ J.stage) → read (fst J.read-word c) ≡ s (fst J.collapse c)
  via agree c = cong H.all-pairs (secEq code (toWords (fst e c)))
    ∙ agree (fst e c) ∙ cong (s ∘ fst J.collapse) (retEq e c)

abstract
  james : Ω (S₊∙ 3) →∙ Ω (S₊∙ 5)
  james = read , cong H.all-pairs (snd (Loop.ΩΣ≃∙J X (isConnectedSubtr 2 1 (sphereConnected 2))))

  comparison : PT.∥ james ∘∙ J.read-word ≡ toSuspPointed (S₊∙ 4) ∘∙ J.collapse ∥₁
  comparison = PT.map (λ a → →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt (via a))) compare

  -- The normalized two-letter function used by this particular extension.
  -- Keeping the readout abstract avoids reducing its higher cells in clients.
  ordered : Σ[ b ∈ (typ X → typ X → typ Z) ]
    Σ[ r₀ ∈ ((x : typ X) → b x (pt X) ≡ refl) ]
    Σ[ l₀ ∈ ((x : typ X) → b (pt X) x ≡ refl) ]
      ((u : typ (Ω (S₊∙ 3))) → fst james u ≡ Pairs.Pairs.all-pairs X Y b r₀ l₀ (fst code u))
  ordered = pair , right-base , left-base , λ _ → refl
