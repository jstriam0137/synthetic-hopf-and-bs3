{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module PointedProjectionMono where

-- A sufficiently connected source detects maps into a fibre by
-- their projection, including the basepoint paths.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Homotopy.Connected using (isConnected)
open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.Connected using (isConnected→∙Dep)
open import LoopFiberBoundary using (proj)

module Over {T X : Pointed₀} (n : ℕ) (c : isConnected n (typ T))
  (P : typ X → Type₀) (h : (x : typ X) → isOfHLevel (n + 0) (P x)) where

  private
    module At (a : typ T → typ X) where
      F = (t : typ T) → P (a t)

      abstract
        base : (z : P (a (pt T))) → isProp (Σ[ f ∈ F ] f (pt T) ≡ z)
        base z (f , p) = J (λ u r → (g : Σ[ k ∈ F ] k (pt T) ≡ u) → (f , r) ≡ g)
          (isConnected→∙Dep {A = T} {B = λ x → P (a x) , f x} n 0 c (λ x → h (a x)) (f , refl)) p

        unique : {x : typ X} (b : a (pt T) ≡ x) (q : P x) →
          isProp (Σ[ f ∈ F ] PathP (λ i → P (b i)) (f (pt T)) q)
        unique b = J (λ x e → (q : P x) →
          isProp (Σ[ f ∈ F ] PathP (λ i → P (e i)) (f (pt T)) q)) base b

  module AtPoint (p : P (pt X)) where
    D : Pointed₀
    D = (Σ[ x ∈ typ X ] P x) , (pt X , p)
    r : D →∙ X
    r = fst , refl

    Family : (T →∙ X) → Type₀
    Family u = Σ[ f ∈ ((x : typ T) → P (fst u x)) ]
      PathP (λ i → P (snd u i)) (f (pt T)) p

    project : (T →∙ D) → T →∙ X
    project g = (λ x → fst (fst g x)) , cong fst (snd g)
    track : (g : T →∙ D) → Family (project g)
    track g = (λ x → snd (fst g x)) , λ i → snd (snd g i)

    abstract
      mono : (g k : T →∙ D) → r ∘∙ g ≡ r ∘∙ k → g ≡ k
      mono g k e i = (λ x → fst (l i) x , fst (u i) x) , λ j → snd (l i) j , snd (u i) j
        where
        l : project g ≡ project k
        l = ΣPathP (refl , rUnit (cong fst (snd g))) ∙ e ∙ ΣPathP (refl , sym (rUnit (cong fst (snd k))))
        u : PathP (λ i → Family (l i)) (track g) (track k)
        u = isProp→PathP (λ i → At.unique (fst (l i)) (snd (l i)) p) (track g) (track k)

abstract
  mono : {T X Y : Pointed₀} (n : ℕ) (c : isConnected n (typ T)) (h : isOfHLevel (suc (n + 0)) (typ Y))
    (p : X →∙ Y) (u v : T →∙ fiber∙ p) → proj p ∘∙ u ≡ proj p ∘∙ v → u ≡ v
  mono {T} {X} {Y} n c h p =
    Over.AtPoint.mono {T} {X} n c (λ x → fst p x ≡ pt Y)
      (λ _ → isOfHLevelPath' (n + 0) h _ _) (snd p)
