{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.JamesDimension where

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
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
import StemSeven.JamesReading as J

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

  product8 : {A B : Type₀} → Dimension 4 A → Dimension 4 B → Dimension 8 (A × B)
  product8 {A} {B} a b F conn = PT.map (λ h p → h (fst p) (snd p))
    (a (λ x → (y : B) → F (x , y)) (λ x → section-connectivity 4 b 5
      (λ y → F (x , y)) (λ y → conn (x , y))))


X = S₊∙ 4
W = X ⋁ X

dim-sphere : Dimension 4 (typ X)
dim-sphere = Dim.sphere 4

dim-wedge : Dimension 4 W
dim-wedge = Dim.pushout 3 _ _ (raise (raise (raise Dim.unit))) dim-sphere dim-sphere

dim-pair : Dimension 8 (typ X × typ X)
dim-pair = product8 dim-sphere dim-sphere

dim-sphere-wedge : Dimension 8 (typ X × W)
dim-sphere-wedge = product8 dim-sphere dim-wedge

module Stage = J.J₂.Stage

dim-stage₂ : Dimension 8 (Stage.𝕁 2)
dim-stage₂ = along Stage.𝕁₂≃P[X×X←X⋁X→X] (Dim.pushout 7 (⋁↪ {A = X} {B = X}) fold⋁
  (raise (raise (raise dim-wedge))) dim-pair (raise (raise (raise (raise dim-sphere)))))

dim-seam₃ : Dimension 8 (Stage.𝕁Push 1)
dim-seam₃ = Dim.pushout 7 _ _ (raise (raise (raise line))) (product8 dim-sphere line) dim-stage₂
  where line = along Stage.𝕁₁≃X dim-sphere
