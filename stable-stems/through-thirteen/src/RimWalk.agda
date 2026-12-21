{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimWalk where

-- A square with two independent nullhomotopies on its outgoing edges.
-- Function paths let us transpose the entire square at once.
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

open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Empty using (⊥)
import Cubical.HITs.Truncation as Tr
open import SuspendedClasses using (pointed)
open import HigherStems.TodaNullVariation using (module Adjunct)

module _ {X Z : Type₀} {z : Z} where
  adj : (X → z ≡ z) → Susp X → Z
  adj p north = z
  adj p south = z
  adj p (merid x i) = p x i

  render : (p : Path (X → Z) (λ _ → z) (λ _ → z)) → Susp∙ X →∙ (Z , z)
  render p = adj (funExt⁻ p) , refl

module _ {X C B Z : Type₀} {z : Z} (f : C → Z) (d : C → C) (h : B → C)
  (r : X → C) (s : X → B) where
  record Walk : Type₀ where
    constructor square
    field
      l : f ∘ d ≡ (λ _ → z)
      e : d ∘ r ≡ h ∘ s
      q : f ∘ h ≡ (λ _ → z)

    p : Path (X → Z) (λ _ → z) (λ _ → z)
    p = sym (cong (_∘ r) l) ∙ cong (f ∘_) e ∙ cong (_∘ s) q

    value : Susp∙ X →∙ (Z , z)
    value = render p

    Live = ¬ (∣ value ∣₂ ≡ ∣ const∙ _ _ ∣₂)

    at : (x : X) → funExt⁻ p x ≡
      sym (funExt⁻ l (r x)) ∙ cong f (funExt⁻ e x) ∙ funExt⁻ q (s x)
    at x = cong-∙ (λ m → m x) (sym (cong (_∘ r) l)) (cong (f ∘_) e ∙ cong (_∘ s) q)
      ∙ cong (sym (funExt⁻ l (r x)) ∙_) (cong-∙ (λ m → m x) (cong (f ∘_) e) (cong (_∘ s) q))

open Walk

module _ {X C B Z W : Type₀} {z : Z} {f : C → Z} {d : C → C} {h : B → C}
  {r : X → C} {s : X → B} (g : Z → W) (w : Walk {z = z} f d h r s) where
  post : Walk {z = g z} (g ∘ f) d h r s
  post = square (cong (g ∘_) (l w)) (e w) (cong (g ∘_) (q w))

  natural : g ∘ fst (value w) ≡ fst (value post)
  natural = funExt λ { north → refl ; south → refl ; (merid x i) k → funExt⁻ (pres k) x i }
    where
    pres : cong (g ∘_) (p w) ≡ p post
    pres = cong-∙ (g ∘_) (sym (cong (_∘ r) (l w))) (cong (f ∘_) (e w) ∙ cong (_∘ s) (q w))
      ∙ cong (sym (cong (_∘ r) (l post)) ∙_) (cong-∙ (g ∘_) (cong (f ∘_) (e w)) (cong (_∘ s) (q w)))

module _ {X Z : Pointed₀} (conn : isConnected 3 (typ Z)) where
  private module A = Adjunct X Z
  abstract
    unrender : (p : Path (typ X → typ Z) (λ _ → pt Z) (λ _ → pt Z)) →
      ∣ render p ∣₂ ≡ ∣ const∙ _ _ ∣₂ → T.∥ p ≡ refl ∥₁
    unrender p zero = Tr.rec T.squash₁ (λ b →
      let l : const∙ X Z ≡ const∙ X Z
          l = ΣPathP (p , λ i j → b j i)
      in T.map (cong (λ u i → fst (u i)))
        (A.null-loop l (pointed conn _ (render p) (funExt λ
          { north → refl ; south → refl ; (merid x i) → refl }) ∙ zero)))
      (fst (isConnectedPath 1 (isConnectedPath 2 conn _ _) (funExt⁻ p (pt X)) refl))
