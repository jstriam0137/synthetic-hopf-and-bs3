{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.MiddleEven where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.ZCohomology.Base

private
  module ThreeReduced where
    -- A map with three reduced K(ℤ,3) variables and values in K(A,10)
    -- vanishes. Pointed mapping spaces reduce all three inputs to S³.
    open import Cubical.Foundations.Pointed.Homogeneous
    open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
    import Cubical.HITs.Truncation as Tr
    open import Cubical.ZCohomology.GroupStructure using (0ₖ)
    open import Cubical.ZCohomology.Properties using (isConnectedKn)
    open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.Connected using (isConnected→∙)
    import SyntheticGeometry.Cellular.HomotopyDimension as Dim
    open import StemSeven.JamesDimension using (section-connectivity)

    private
      K = coHomK-ptd 3
      X = coHomK 3
      S = S₊∙ 3
      Z = S₊ 3
      o = 0ₖ 3

    module On (T : Pointed₀) (conn : isConnected 11 (typ (Ω T)))
      (level : isOfHLevel 12 (typ (Ω T))) where
      private
        L = typ (Ω T)

        module Grow (A B : Pointed₀) (a : isConnected 4 (typ A)) (b : isConnected 4 (typ B))
          (h : X → typ A → typ B → L)
          (p : (x : X) (y : typ A) → h x y (pt B) ≡ refl)
          (q : (x : X) (z : typ B) → h x (pt A) z ≡ refl) where
          U = B →∙ Ω T ∙
          C = A →∙ U ∙
          H : X → typ C
          H x = (λ y → h x y , p x y) ,
            →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt (q x))

          short : isOfHLevel 6 (typ C)
          short = isConnected→∙ {A = A} {B = U} 4 5 a
            (isConnected→∙ {A = B} {B = Ω T} 4 8 b level)
          abstract
            go : ((x : Z) (y : typ A) (z : typ B) → h Tr.∣ x ∣ₕ y z ≡ refl) →
              (x : X) (y : typ A) (z : typ B) → h x y z ≡ refl
            go small x y z = cong (λ f → fst (fst f y) z) (null x)
              where
              null : (t : X) → H t ≡ pt C
              null = Tr.elim (λ _ → isOfHLevelPath' 5 short _ _) λ t →
                →∙Homogeneous≡ (isHomogeneous→∙ (isHomogeneousPath _ _))
                  (funExt λ u → →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt (small t u)))

      abstract
        vanish : (h : X → X → X → L)
          (a : (y z : X) → h o y z ≡ refl)
          (b : (x z : X) → h x o z ≡ refl)
          (c : (x y : X) → h x y o ≡ refl) →
          PT.∥ ((x y z : X) → h x y z ≡ refl) ∥₁
        vanish h a b c = PT.map (λ s → Left.go (λ x y z →
            Mid.go (λ y x z → Right.go (λ z x y → s x y z) z x y) y x z))
          (Dim.sphere 3 (λ x → (y z : Z) → rel x y z)
            (λ x → section-connectivity 3 (Dim.sphere 3) 4 (λ y → (z : Z) → rel x y z)
              (λ y → section-connectivity 3 (Dim.sphere 3) 7 (rel x y)
                (λ z → isConnectedPath 10 conn _ _))))
          where
          rel : Z → Z → Z → Type₀
          rel x y z = h Tr.∣ x ∣ₕ Tr.∣ y ∣ₕ Tr.∣ z ∣ₕ ≡ refl
          module Left = Grow K K (isConnectedKn 2) (isConnectedKn 2) h c b
          module Mid = Grow S K (sphereConnected 3) (isConnectedKn 2)
            (λ y x z → h Tr.∣ x ∣ₕ y z) (λ y x → c Tr.∣ x ∣ₕ y) a
          module Right = Grow S S (sphereConnected 3) (sphereConnected 3)
            (λ z x y → h Tr.∣ x ∣ₕ Tr.∣ y ∣ₕ z)
            (λ z x → b Tr.∣ x ∣ₕ z) (λ z y → a Tr.∣ y ∣ₕ z)

-- Double inversion of the middle join acts trivially in degree eleven.
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; rCancel; lCancel)
open import Cubical.Foundations.Path using (compPathr-cancel; compPathl-cancel; compPath→Square; Square→compPath)
import Cubical.HITs.Join as Jn
open import Cubical.ZCohomology.GroupStructure using (0ₖ; _+ₖ_; -ₖ_; rCancelₖ; rUnitₖ; lUnitₖ; ∙≡+₂; rCancel≡refl)
open import Cubical.ZCohomology.Properties using (Kn→ΩKn+1; Kn≃ΩKn+1; Kn→ΩKn+10ₖ; Kn→ΩKn+1-hom)

K = coHomK-ptd 4
A = typ (Ω K)
X = coHomK 3
o = 0ₖ 3
τ : A → A
τ p = cong (-ₖ_ {n = 4}) p

abstract
  inverse : {T : Type₀} {t : T} (p q : t ≡ t) → p ∙ q ≡ refl → q ≡ sym p
  inverse p q e = sym (compPathl-cancel (sym p) q) ∙ cong (sym p ∙_) e ∙ sym (rUnit _)

  inverted : (p : A) → τ p ≡ sym p
  inverted p = inverse p (τ p) (∙≡+₂ 2 p (τ p) ∙ rUnit _
    ∙ cong ((cong₂ _+ₖ_ p (τ p)) ∙_) (sym (rCancel≡refl 2))
    ∙ Square→compPath {p = cong₂ _+ₖ_ p (τ p)} {q = refl} {r = b} {s = b}
       (λ i j → rCancelₖ 4 (p i) j)
    ∙ cong (_∙ refl) (rCancel≡refl 2) ∙ sym (rUnit refl))
    where
    b : A
    b = rCancelₖ 4 (0ₖ 4)

j = Kn→ΩKn+1 3
abstract
  reverse : (x : X) → j (-ₖ x) ≡ sym (j x)
  reverse x = inverse (j x) (j (-ₖ x)) (sym (Kn→ΩKn+1-hom 3 x (-ₖ x))
    ∙ cong j (rCancelₖ 3 x) ∙ Kn→ΩKn+10ₖ 3)

module Reduced (T : Pointed₀) (c : isConnected 11 (typ (Ω T)))
  (l : isOfHLevel 12 (typ (Ω T))) where
  private
    L = typ (Ω T)
    abstract
      odd : (h : X → X → L) → ((z : X) → h o z ≡ refl) → ((x : X) → h x o ≡ refl)
        → PT.∥ ((x z : X) → h (-ₖ x) z ≡ sym (h x z)) ∥₁
      odd h a b = PT.map (λ n x z → inverse (h x z) (h (-ₖ x) z)
           (rUnit _ ∙ cong ((h x z ∙ h (-ₖ x) z) ∙_) (sym (n x (-ₖ x) z))
            ∙ compPathl-cancel (h x z ∙ h (-ₖ x) z) (h (x +ₖ (-ₖ x)) z) ∙ cong (λ t → h t z) (rCancelₖ 3 x) ∙ a z))
        (ThreeReduced.On.vanish T c l d
          (λ y z → cong₂ (λ (p q : L) → sym p ∙ q)
            (cong (_∙ h y z) (a z) ∙ sym (lUnit _)) (cong (λ t → h t z) (lUnitₖ 3 y))
            ∙ lCancel _)
          (λ x z → cong₂ (λ (p q : L) → sym p ∙ q)
            (cong (h x z ∙_) (a z) ∙ sym (rUnit _)) (cong (λ t → h t z) (rUnitₖ 3 x))
            ∙ lCancel _)
          (λ x y → cong₂ (λ (p q : L) → sym p ∙ q)
            (cong₂ _∙_ (b x) (b y) ∙ sym (rUnit _)) (b (x +ₖ y)) ∙ lCancel _))
        where
        d : X → X → X → L
        d x y z = sym (h x z ∙ h y z) ∙ h (x +ₖ y) z
  abstract
    even : (h : A → A → L) → ((z : A) → h refl z ≡ refl) → ((x : A) → h x refl ≡ refl)
        → PT.∥ ((x z : A) → h (τ x) (τ z) ≡ h x z) ∥₁
    even h a b = PT.map2 (λ p q x z →
      subst2 (λ u v → h (τ u) (τ v) ≡ h u v) (secEq e x) (secEq e z)
        (cong₂ h (swap (invEq e x)) (swap (invEq e z))
          ∙ p (invEq e x) (-ₖ invEq e z) ∙ cong sym (q (invEq e z) (invEq e x))))
      (odd (λ x z → h (j x) (j z)) a' b') (odd (λ z x → h (j x) (j z)) b' a')
      where
      e : X Cubical.Foundations.Equiv.≃ A
      e = Kn≃ΩKn+1 {n = 3}
      a' : (z : X) → h (j o) (j z) ≡ refl
      a' = λ z → cong (λ t → h t (j z)) (Kn→ΩKn+10ₖ 3) ∙ a (j z)
      b' : (x : X) → h (j x) (j o) ≡ refl
      b' = λ x → cong (h (j x)) (Kn→ΩKn+10ₖ 3) ∙ b (j x)
      swap : (x : X) → τ (j x) ≡ j (-ₖ x)
      swap = λ x → inverted (j x) ∙ sym (reverse x)

W = Jn.join A A
flip : W → W
flip = Jn.join→ τ τ

private
  module Norm (U : Type₀) (o₀ : U) (f : U → U) (Y : Type₀) (a : Jn.join U U → Y) where
    z = a (Jn.inr o₀)
    p : (x y : U) → a (Jn.inl x) ≡ a (Jn.inr y)
    p x y i = a (Jn.push x y i)
    L : (x : U) → a (Jn.inl x) ≡ z
    L x = p x o₀
    R' : (y : U) → a (Jn.inr y) ≡ z
    R' y = sym (p o₀ y) ∙ p o₀ o₀
    H : U → U → z ≡ z
    H x y = sym (L x) ∙ p x y ∙ R' y
    left : (y : U) → H o₀ y ≡ refl
    left y = cong (sym (L o₀) ∙_) (compPathl-cancel (p o₀ y) (L o₀)) ∙ lCancel (L o₀)
    right : (x : U) → H x o₀ ≡ refl
    right x = cong (sym (L x) ∙_) (cong (L x ∙_) (lCancel (L o₀)) ∙ sym (rUnit (L x))) ∙ lCancel (L x)
    b : Jn.join U U → Y
    b (Jn.inl x) = z
    b (Jn.inr y) = z
    b (Jn.push x y i) = H x y i
    ab : (w : Jn.join U U) → a w ≡ b w
    ab (Jn.inl x) = L x
    ab (Jn.inr y) = R' y
    ab (Jn.push x y i) = compPath→Square {p = p x y} {q = H x y} {r = L x} {s = R' y}
      (sym (compPathl-cancel (L x) (p x y ∙ R' y))) i
    bb : ((x y : U) → H (f x) (f y) ≡ H x y) → (w : Jn.join U U) → b (Jn.join→ f f w) ≡ b w
    bb h (Jn.inl x) = refl
    bb h (Jn.inr y) = refl
    bb h (Jn.push x y i) j = h x y j i
    abstract
      step : ((x y : U) → H (f x) (f y) ≡ H x y) → (w : Jn.join U U) → a (Jn.join→ f f w) ≡ a w
      step h w = ab (Jn.join→ f f w) ∙ bb h w ∙ sym (ab w)

module JoinEven (Y : Type₀) (c : isConnected 12 Y) (l : isOfHLevel 13 Y) (a : W → Y) where
  open Norm A refl τ Y a
  abstract
    invariant : PT.∥ ((w : W) → a (flip w) ≡ a w) ∥₁
    invariant = PT.map step
      (Reduced.even (Y , z) (isConnectedPath 11 c z z) (isOfHLevelPath' 12 l z z)
        H left right)
