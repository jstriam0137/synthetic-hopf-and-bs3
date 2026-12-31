{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EvenProjectivePair where

-- The two factors of K(ℤ,2) contribute only even cells. Restrict
-- the outer factor projectively. Normalizing the obstruction gives a
-- map from the inner factor into an odd iterated loop space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (lCancel)
open import Cubical.Foundations.Path using (compPathl-cancel)
open import Cubical.Data.Nat using (ℕ; zero; suc; injSuc; _+_; +-suc; +-zero; +-comm)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
open import Cubical.Homotopy.Group.Base using (IsoSphereMapΩ)
open import StemSeven.CoefficientSphere using (Null)
open import StemSeven.EvenProjective using (X; o; odd; degree; small; module Stages)
import StemSeven.EvenProjective as E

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

  connected-loops : (T : Pointed₀) (n k : ℕ) → isConnected (k + n) (typ T) →
    isConnected k (typ ((Ω^ n) T))
  connected-loops T zero k h = subst (λ q → isConnected q (typ T)) (+-zero k) h
  connected-loops T (suc n) k h = isConnectedPath k
    (connected-loops T n (suc k) (subst (λ q → isConnected q (typ T)) (+-suc k n) h)) _ _

  level-loops : (T : Pointed₀) (n k : ℕ) → isOfHLevel (k + n) (typ T) →
    isOfHLevel k (typ ((Ω^ n) T))
  level-loops T zero k h = subst (λ q → isOfHLevel q (typ T)) (+-zero k) h
  level-loops T (suc n) k h = isOfHLevelPath' k
    (level-loops T n (suc k) (subst (λ q → isOfHLevel q (typ T)) (+-suc k n) h)) _ _

  equation : (j k : ℕ) → degree (suc (j + k)) ≡ suc (odd j + degree k)
  equation zero k = refl
  equation (suc j) k = cong (λ z → suc (suc z)) (equation j k)

  even : ℕ → ℕ
  even zero = zero
  even (suc k) = suc (suc (even k))

  eq : (k t : ℕ) → even k + suc (suc t) ≡ degree k + t
  eq zero t = refl
  eq (suc k) t = cong (λ z → suc (suc z)) (eq k t)

  module Pair (d : ℕ) (Y : Type₀) (c : isConnected (degree d) Y)
    (l : isOfHLevel (suc (degree d)) Y) (f : X → X → Y) where
    module S = Stages f using (Base; Stage; finish; start; step)
    g = f o
    y = g o
    T : Pointed₀
    T = Y , y
    L = typ (Ω T)
    c₁ : isConnected (odd d) L
    c₁ = isConnectedPath (odd d) c y y
    l₁ : isOfHLevel (degree d) L
    l₁ = isOfHLevelPath' (degree d) l y y
    inner : PT.∥ ((x : X) → g x ≡ y) ∥₁
    inner = E.vanish d Y c l g
    abstract
      constant : (n : ℕ) → Null n (X → L) → Null n S.Base
      constant n vanish₀ = PT.rec (isPropΠ λ _ → PT.squash₁)
        (λ h → subst (λ (k : X → Y) → Null n (k ≡ k)) (sym (funExt h)) at) inner
        where
        at : Null n (Path (X → Y) (λ _ → y) (λ _ → y))
        at a = PT.map (λ { (v , p) → funExt v , λ z → cong funExt (p z) })
          (vanish₀ (λ z → funExt⁻ (a z)))

      step : (j k : ℕ) → suc (j + k) ≡ d → Null (odd j) S.Base
      step j k p = constant (odd j) (Based.null T (odd j) k
        (connected-loops (Ω T) (odd j) (degree k) a)
        (level-loops (Ω T) (odd j) (suc (degree k)) b)
        (isConnectedSubtr (suc (suc (odd j))) (even k) w))
        where
        e : odd d ≡ degree k + odd j
        e = cong odd (sym p) ∙ injSuc (equation j k) ∙ +-comm (odd j) (degree k)
        a : isConnected (degree k + odd j) L
        a = subst (λ q → isConnected q L) e c₁
        b : isOfHLevel (suc (degree k + odd j)) L
        b = subst (λ q → isOfHLevel q L) (cong suc e) l₁
        w : isConnected ((even k) + suc (suc (odd j))) L
        w = subst (λ q → isConnected q L) (sym (eq k (odd j))) a

      obtain : (j k : ℕ) → j + k ≡ d → S.Stage j
      obtain zero k p = S.start
      obtain (suc j) k p = S.step j (step j k p)
        (obtain j (suc k) (+-suc j k ∙ p))

      result : PT.∥ ((x z : X) → f x z ≡ f o o) ∥₁
      result = PT.map2 (λ h p x z → funExt⁻ (h x) z ∙ p z) (S.finish d
        (isOfHLevelΠ (suc (degree d)) (λ _ → l)) (obtain d 0 (+-zero d))) inner

abstract
  vanish : (d : ℕ) (Y : Type₀) → isConnected (degree d) Y →
    isOfHLevel (suc (degree d)) Y → (f : X → X → Y) →
    PT.∥ ((x z : X) → f x z ≡ f o o) ∥₁
  vanish = Pair.result
