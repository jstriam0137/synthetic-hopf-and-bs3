{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.EvenProduct where

-- The two factors of K(ℤ,2) contribute only even cells. Restrict
-- the outer factor projectively. Normalizing the obstruction gives a
-- map from the inner factor into an odd iterated loop space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (lCancel)
open import Cubical.Foundations.Path using (compPathl-cancel)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
open import Cubical.Homotopy.Group.Base using (IsoSphereMapΩ)
open import StemSeven.CoefficientSphere using (Constant; Null)
open import StemSeven.EvenProjective using (X; o; degree; small; module Stages)
import StemSeven.EvenProjective as E
open import StemSeven.PowerCoefficients
open import StemSeven.OddPlane using (connected)

private
  module Based (T : Pointed₀) (n : ℕ) where
    B = Ω T
    L = typ B
    M = S₊∙ n →∙ B
    R = typ ((Ω^ n) B)
    e : Iso M R
    e = IsoSphereMapΩ {A = B} n

    abstract
      reduce : (d : ℕ) → isConnected (degree d) R → isOfHLevel (suc (degree d)) R →
        (f : X → M) → PT.∥ ((x : X) → f x ≡ f o) ∥₁
      reduce d c l f = PT.map (λ h x → sym (Iso.ret e (f x)) ∙ cong (Iso.inv e) (h x)
          ∙ Iso.ret e (f o)) (E.vanish d R c l (λ x → Iso.fun e (f x)))

      null : (d : ℕ) → isConnected (degree d) R → isOfHLevel (suc (degree d)) R →
        isConnected (suc (suc n)) L → Null n (X → L)
      null d c l u f = PT.map2 (λ h v → f b , λ z → funExt λ x →
        sym (compPathl-cancel (f b x) (f z x)) ∙ cong (f b x ∙_)
          (cong (λ t → fst t z) (h x)
            ∙ cong (sym (f b o) ∙_) (snd v z ∙ sym (snd v b))
            ∙ sym (cong (λ t → fst t b) (h x)))
        ∙ compPathl-cancel (f b x) (f b x))
        (reduce d c l g) (small n L u (λ z → f z o))
        where
        b : S₊ n
        b = ptSn n
        g : X → M
        g x = (λ z → sym (f b x) ∙ f z x) , lCancel (f b x)

  module Pair (Y : Type₀) (c : isConnected 10 Y) (l : isOfHLevel 11 Y) (f : X → X → Y) where
    module S = Stages f
    g = f o
    y = g o
    T : Pointed₀
    T = Y , y
    L = typ (Ω T)
    c₁ : isConnected 9 L
    c₁ = isConnectedPath 9 c y y
    l₁ : isOfHLevel 10 L
    l₁ = isOfHLevelPath' 10 l y y
    inner : PT.∥ ((x : X) → g x ≡ y) ∥₁
    inner = E.vanish 4 Y c l g
    abstract
      constant : (n : ℕ) → Null n (X → L) → Null n S.Base
      constant n vanish₀ = PT.rec (isPropΠ λ _ → PT.squash₁)
        (λ h → subst (λ (k : X → Y) → Null n (k ≡ k)) (sym (funExt h)) at) inner
        where
        at : Null n (Path (X → Y) (λ _ → y) (λ _ → y))
        at a = PT.map (λ { (v , p) → funExt v , λ z → cong funExt (p z) })
          (vanish₀ (λ z → funExt⁻ (a z)))

      first : Null 1 S.Base
      first = constant 1 (Based.null T 1 3 (isConnectedPath 8 c₁ _ _)
        (isOfHLevelPath' 9 l₁ _ _) (isConnectedSubtr 3 6 c₁))
      third : Null 3 S.Base
      third = constant 3 (Based.null T 3 2
        (isConnectedPath 6 (isConnectedPath 7 (isConnectedPath 8 c₁ _ _) _ _) _ _)
        (isOfHLevelPath' 7 (isOfHLevelPath' 8 (isOfHLevelPath' 9 l₁ _ _) _ _) _ _)
        (isConnectedSubtr 5 4 c₁))
      fifth : Null 5 S.Base
      fifth = constant 5 (Based.null T 5 1
        (isConnectedPath 4 (isConnectedPath 5
          (isConnectedPath 6 (isConnectedPath 7 (isConnectedPath 8 c₁ _ _) _ _) _ _) _ _) _ _)
        (isOfHLevelPath' 5 (isOfHLevelPath' 6
          (isOfHLevelPath' 7 (isOfHLevelPath' 8 (isOfHLevelPath' 9 l₁ _ _) _ _) _ _) _ _) _ _)
        (isConnectedSubtr 7 2 c₁))
      seventh : Null 7 S.Base
      seventh = constant 7 (Based.null T 7 0
        (isConnectedPath 2 (isConnectedPath 3 (isConnectedPath 4 (isConnectedPath 5
          (isConnectedPath 6 (isConnectedPath 7 (isConnectedPath 8 c₁ _ _) _ _) _ _) _ _) _ _) _ _) _ _)
        (isOfHLevelPath' 3 (isOfHLevelPath' 4 (isOfHLevelPath' 5 (isOfHLevelPath' 6
          (isOfHLevelPath' 7 (isOfHLevelPath' 8 (isOfHLevelPath' 9 l₁ _ _) _ _) _ _) _ _) _ _) _ _) _ _)
        c₁)

      result : PT.∥ ((x z : X) → f x z ≡ f o o) ∥₁
      result = PT.map2 (λ h p x z → funExt⁻ (h x) z ∙ p z) (S.finish 4
        (isOfHLevelΠ 11 (λ _ → l)) (S.step 3 seventh (S.step 2 fifth
          (S.step 1 third (S.step 0 first S.start))))) inner

abstract
  connected₉ : isConnected 10 (typ T₉)
  connected₉ = isConnectedPath 10
    (isConnectedPath 11 (isConnectedPath 12 connected refl refl) refl refl) refl refl

  vanish : (f : X → X → typ T₉) → PT.∥ ((x y : X) → f x y ≡ f o o) ∥₁
  vanish = Pair.result (typ T₉) connected₉ l₉

