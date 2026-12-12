{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.CoefficientSphere where

-- Detect equivalences of truncated coefficient spaces by lifting
-- integral spherical classes and checking the kernel.
open import Cubical.Foundations.Prelude hiding (lift; lower)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Susp using (Susp; north; south; merid)
open import Cubical.HITs.Sn using (S₊; ptSn; IsoSucSphereSusp; sphereConnected)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected
import SyntheticGeometry.Cellular.HomotopyDimension as Dim

Constant : {A X : Type₀} (f : A → X) → Type₀
Constant {A} {X} f = Σ[ x ∈ X ] ((a : A) → f a ≡ x)

Null : ℕ → Type₀ → Type₀
Null n X = (f : S₊ n → X) → PT.∥ Constant f ∥₁

private
  abstract
    lower : (n : ℕ) (X : Type₀) → Null (suc n) X → (x y : X) → Null n (x ≡ y)
    lower n X h x y f = PT.map down (h (g ∘ Iso.fun e))
      where
      e : Iso (S₊ (suc n)) (Susp (S₊ n))
      e = IsoSucSphereSusp n
      g : Susp (S₊ n) → X
      g north = x
      g south = y
      g (merid u i) = f u i
      down : Constant (g ∘ Iso.fun e) → Constant f
      down (z , p) = (H north ∙∙ refl ∙∙ sym (H south)) , λ u →
        doubleCompPath-filler refl (f u) refl
        ∙ λ i → (λ j → H north (i ∧ j)) ∙∙ (λ j → H (merid u j) i)
          ∙∙ (λ j → H south (i ∧ ~ j))
        where
        H : (u : Susp (S₊ n)) → g u ≡ z
        H u = sym (cong g (Iso.sec e u)) ∙ p (Iso.inv e u)

    contract : (n : ℕ) (X : Type₀) → isOfHLevel (suc (suc n)) X → isConnected (suc n) X →
      Null n X → isContr X
    contract zero X l c h = PT.rec isPropIsContr
      (λ x → x , λ y → PT.rec (l x y) (λ { (z , p) → p false ∙ sym (p true) })
        (h λ { false → x ; true → y })) (Dim.inhabited c)
    contract (suc n) X l c h = PT.rec isPropIsContr
      (λ x → x , λ y → fst (contract n (x ≡ y) (isOfHLevelPath' (suc (suc n)) l _ _)
        (isConnectedPath (suc n) c _ _) (lower n X h x y)))
      (Dim.inhabited (isConnectedSubtr' (suc n) 1 c))

    total : {X Y : Type₀} (n : ℕ) (f : X → Y) (y : Y)
      (l : isOfHLevel (suc (suc n)) Y) (g : S₊ n → fiber f y)
      → Constant (fst ∘ g) → Constant g
    total n f y l g (x , p) = (x , u (ptSn n)) , λ t → ΣPathP (p t ,
      toPathP (cong (Tr.rec (isOfHLevelPath' (suc n) l _ _) u)
        (isContr→isProp (sphereConnected n) Tr.∣ t ∣ₕ Tr.∣ ptSn n ∣ₕ)))
      where
      u : S₊ n → f x ≡ y
      u t = subst (λ z → f z ≡ y) (p t) (snd (g t))

abstract
  detect : {A X Y : Type₀} (n : ℕ) (p : A → X) (f : X → Y)
    → isOfHLevel (suc (suc n)) X → isOfHLevel (suc (suc n)) Y
    → isConnectedFun (suc n) p → isConnectedFun (suc n) f
    → ((h : S₊ n → A) → Constant (f ∘ p ∘ h) → PT.∥ Constant (p ∘ h) ∥₁)
    → isEquiv f
  detect {A} {X} {Y} n p f l k cp cf test .equiv-proof y =
    contract n (fiber f y) (isOfHLevelΣ _ l (λ _ → isOfHLevelPath _ k _ _)) (cf y) lift
    where
    lift : Null n (fiber f y)
    lift g = PT.rec PT.squash₁ (λ s → PT.map
      (λ { (x , q) → total n f y k g (x , λ t → sym (snd (s t)) ∙ q t) })
      (test (fst ∘ s) (y , λ t → cong f (snd (s t)) ∙ snd (g t))))
      (Dim.sphere n (λ t → fiber p (fst (g t))) (λ t → cp (fst (g t))))
