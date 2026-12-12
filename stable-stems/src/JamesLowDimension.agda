{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module JamesLowDimension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc)
open import Cubical.Data.Sigma using (_×_; ≃-×)
open import Cubical.HITs.Sn using (S₊; S₊∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.Pushout as P
open import Cubical.HITs.Wedge.Base using (_⋁_; proj⋁ₗ; ⋁↪; fold⋁)
open import Cubical.Homotopy.Connected
open import TwoSphereWedgeSections using (wedge-sections)
import JamesRimPrimaryLift as J

-- A form of the dimension bound sufficient for choosing sections of a
-- connected family. Products use the corresponding connectivity of Π.
Dimension : ℕ → Type₀ → Type₁
Dimension n A = (F : A → Type₀) → ((x : A) → isConnected (suc n) (F x))
  → PT.∥ ((x : A) → F x) ∥₁

section-connectivity : (d : ℕ) {A : Type₀} → Dimension d A → (k : ℕ)
  (F : A → Type₀) → ((x : A) → isConnected (k + d) (F x))
  → isConnected k ((x : A) → F x)
section-connectivity d dim zero F conn = isConnectedZero _
section-connectivity d {A} dim (suc k) F conn = PT.rec isPropIsContr build present
  where
  ΠF = (x : A) → F x
  present : PT.∥ ΠF ∥₁
  present = dim F (λ x → isConnectedSubtr (suc d) k
    (subst (λ n → isConnected n (F x)) (sym (+-suc k d)) (conn x)))

  paths : (f g : ΠF) → isConnected k (f ≡ g)
  paths f g = isConnectedRetract k funExt⁻ funExt (λ _ → refl)
    (section-connectivity d dim k (λ x → f x ≡ g x)
      (λ x → isConnectedPath (k + d) (conn x) (f x) (g x)))

  build : ΠF → isConnected (suc k) ΠF
  build f = Tr.∣ f ∣ₕ , Tr.elim
    (λ _ → isOfHLevelPath (suc k) (Tr.isOfHLevelTrunc (suc k)) _ _)
    (λ g → Iso.inv (Tr.PathIdTruncIso k) (fst (paths f g)))

private
  along : {n : ℕ} {A B : Type₀} → A ≃ B → Dimension n B → Dimension n A
  along e d F conn = PT.map (λ h x → subst F (retEq e x) (h (fst e x)))
    (d (F ∘ invEq e) (conn ∘ invEq e))

  raise : {A : Type₀} {n : ℕ} → Dimension n A → Dimension (suc n) A
  raise {n = n} d F conn = d F (λ x → isConnectedSubtr (suc n) 1 (conn x))

  product4 : {A B : Type₀} → Dimension 2 A → Dimension 2 B → Dimension 4 (A × B)
  product4 {A} {B} a b F conn = PT.map (λ h p → h (fst p) (snd p))
    (a (λ x → (y : B) → F (x , y)) (λ x → section-connectivity 2 b 3
      (λ y → F (x , y)) (λ y → conn (x , y))))

  push4 : {A B C : Type₀} (f : A → B) (g : A → C)
    → Dimension 3 A → Dimension 4 B → Dimension 4 C → Dimension 4 (P.Pushout f g)
  push4 f g a b c F conn = PT.rec2 PT.squash₁ (λ l r → PT.map (glue l r)
    (a (λ x → PathP (λ i → F (P.push x i)) (l (f x)) (r (g x)))
      (λ x → isConnectedPathP 4 (conn (P.inr (g x))) _ _)))
    (b (F ∘ P.inl) (conn ∘ P.inl)) (c (F ∘ P.inr) (conn ∘ P.inr))
    where
    glue : (l : ∀ x → F (P.inl x)) (r : ∀ x → F (P.inr x))
      → ((x : _) → PathP (λ i → F (P.push x i)) (l (f x)) (r (g x)))
      → (w : _) → F w
    glue l r h (P.inl x) = l x
    glue l r h (P.inr x) = r x
    glue l r h (P.push x i) = h x i

X = S₊∙ 2
W = X ⋁ X
dim-sphere : Dimension 2 (typ X)
dim-sphere F conn = PT.map (λ h x → h (P.inl x))
  (wedge-sections (F ∘ proj⋁ₗ {A = X} {B = X}) (conn ∘ proj⋁ₗ {A = X} {B = X}))

dim-pair : Dimension 4 (typ X × typ X)
dim-pair = product4 dim-sphere dim-sphere

dim-sphere-wedge : Dimension 4 (typ X × W)
dim-sphere-wedge = product4 dim-sphere wedge-sections

module Stage = J.J₂.Stage

dim-stage₂ : Dimension 4 (Stage.𝕁 2)
dim-stage₂ = along Stage.𝕁₂≃P[X×X←X⋁X→X] (push4 (⋁↪ {A = X} {B = X}) fold⋁
  (raise wedge-sections) dim-pair (raise (raise dim-sphere)))

dim-seam₃ : Dimension 4 (Stage.𝕁Push 1)
dim-seam₃ = push4 _ _ (raise line) (product4 dim-sphere line) dim-stage₂
  where line = along Stage.𝕁₁≃X dim-sphere
