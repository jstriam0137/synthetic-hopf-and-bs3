{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimTransit where

-- Adjunction on free mapping spaces detects loops after removing
-- the path at the base meridian. The removed term lies in π₂.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid; Susp; Susp∙; suspFun; suspFun∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂; ∥_∥₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Relation.Nullary using (¬_)

open import Cubical.Data.Empty using (⊥; isProp⊥)
import Cubical.HITs.Truncation as Tr
open import SuspendedClasses using (pointed)
open import RimWalk
open Walk


open import RimTranspose using (reflect-adj; module Rise)

module _ {X C B Z W : Type₀} {z : Z} {f : C → Z} {d : C → C} {h : B → C}
  {r : X → C} {s : X → B} (g : Z → W) (w : Walk {z = z} f d h r s) where
  abstract
    preserves : cong (g ∘_) (p w) ≡ p (post g w)
    preserves = cong-∙ (g ∘_) (sym (cong (_∘ r) (l w))) (cong (f ∘_) (e w) ∙ cong (_∘ s) (q w))
      ∙ cong (sym (cong (_∘ r) (l (post g w))) ∙_) (cong-∙ (g ∘_) (cong (f ∘_) (e w)) (cong (_∘ s) (q w)))


open import Cubical.HITs.Susp using (toSusp)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-comm)

module _ {X C B Z W : Type₀} {z : Z} {f : C → Z} {d : C → C} {h : B → C}
  {r : X → C} {s : X → B} (g : Z → W) (w : Walk {z = z} f d h r s) where
  abstract
    forwards : cong (g ∘_) (p w) ≡ refl → g ∘ fst (value w) ≡ (λ _ → g z)
    forwards b = natural g w ∙ cong (λ j → fst (render j)) (sym (preserves g w) ∙ b)
      ∙ funExt λ { north → refl ; south → refl ; (merid x t) → refl }

    back : X → isConnected 3 W → g ∘ fst (value w) ≡ (λ _ → g z) →
      T.∥ cong (g ∘_) (p w) ≡ refl ∥₁
    back x₀ conn q = T.map (preserves g w ∙_)
      (unrender {X = X , x₀} {Z = W , g z} conn (p (post g w))
        (pointed conn _ _ (sym (natural g w) ∙ q)))

Compare : {X Z : Pointed₀} → ℕ → (X →∙ Z) → (X →∙ Z) → Type₁
Compare {X} {Z} n u v = (W : Type₀) (c : isConnected (4 + n) W) (g : typ Z → W) →
  g ∘ fst u ≡ (λ _ → g (pt Z)) → T.∥ g ∘ fst v ≡ (λ _ → g (pt Z)) ∥₁

module _ {X C B Z : Type₀} {z z' : Z} {f : C → Z} {d : C → C} {h : B → C}
  {r : X → C} {s : X → B} (b : z ≡ z') (w : Walk {z = z} f d h r s) where
  rebase : Walk {z = z'} f d h r s
  rebase = transport (λ i → Walk {z = b i} f d h r s) w

  abstract
    unbase : {W : Type₀} (g : Z → W) → cong (g ∘_) (p rebase) ≡ refl → cong (g ∘_) (p w) ≡ refl
    unbase g = transport (λ j → cong (g ∘_) (p (transport-filler (λ i → Walk {z = b i} f d h r s) w (~ j))) ≡ refl)

module Shift {m : ℕ} {C B : Type₀} {Z : Pointed₀} {f : C → typ Z} {d : C → C} {h : B → C}
  {r : S₊ (suc m) → C} {s : S₊ (suc m) → B}
  (w : Walk {z = pt Z} f d h r s) where
  private
    σ = toSusp Z
    b₀ = rCancel (merid (pt Z))
    module A = Rise (rebase b₀ (post σ w))
  upper = A.up

  abstract
    step : (n : ℕ) (v : S₊∙ (suc (suc m)) →∙ Z) → Compare n (value w) v →
      Compare (suc n) (value upper) (suspMap (suc m) v)
    step n v previous W c g q₀ = T.rec T.squash₁ (λ b →
      T.rec T.squash₁ (λ c₀ → T.map conclude
        (previous (g north ≡ g north) (isConnectedPath (4 + n) c _ _) (cong g ∘ σ)
          (forwards (cong g ∘ σ) w (cong (cong ((cong g) ∘_)) (preserves σ w) ∙ unbase b₀ (post σ w) (cong g) c₀))))
        (A.Along.backwards g (pt (S₊∙ (suc m))) (isConnectedSubtr 4 (suc n) (subst (λ j → isConnected j W) (+-comm 4 (suc n)) c)) b))
      (back g upper north (isConnectedSubtr 3 (suc (suc n)) (subst (λ j → isConnected j W) (+-comm 3 (suc (suc n))) c)) q₀)
      where
      conclude : (cong g ∘ σ) ∘ fst v ≡ (λ _ → cong g (σ (pt Z))) →
        g ∘ fst (suspMap (suc m) v) ≡ (λ _ → g north)
      conclude t = funExt λ
        { north → refl ; south → refl
        ; (merid x i) k → (funExt⁻ t x ∙ cong (cong g) (rCancel (merid (pt Z)))) k i }
