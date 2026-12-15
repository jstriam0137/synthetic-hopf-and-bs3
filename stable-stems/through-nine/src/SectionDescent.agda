{-# OPTIONS --safe --cubical --guardedness #-}
module SectionDescent where

-- A section of a family of sets over a simply connected base is
-- determined by its value at one point. No choice of paths is needed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath)
import Cubical.HITs.Truncation as Tr

module _ {X : Type₀} (c : isConnected 3 X)
         (P : X → Type₀) (sets : (x : X) → isSet (P x)) where

  extend : (x : X) → P x → (y : X) → P y
  extend x a y = Tr.rec {n = 2} (sets y) (λ p → subst P p a)
    (fst (isConnectedPath 2 c x y))

  at-point : (x : X) (a : P x) → extend x a x ≡ a
  at-point x a = cong (Tr.rec {n = 2} (sets x) (λ p → subst P p a))
    (snd (isConnectedPath 2 c x x) Tr.∣ refl ∣ₕ) ∙ transportRefl a

  all-fibres : isContr ((x : X) → P x) → (x : X) → isContr (P x)
  all-fibres (s , unique) x = s x , λ a →
    cong (λ f → f x) (unique (extend x a)) ∙ at-point x a

section : {B : Pointed₀} → isConnected 3 (typ B) → (P : typ B → Type₀)
  → ((b : typ B) → isSet (P b)) → isContr ((b : typ B) → P b) → isContr (P (pt B))
section {B} c P sets u = all-fibres c P sets u (pt B)

-- Translation transports loop contraction from the identity to each
-- point. Path induction then treats arbitrary endpoints.
homogeneous-set : (A : Pointed₀) → isHomogeneous A
  → isContr (pt A ≡ pt A) → isSet (typ A)
homogeneous-set A h c x y p = J (λ z q → (r : x ≡ z) → q ≡ r)
  (isContr→isProp (subst (λ B → isContr (pt B ≡ pt B)) (h x) c) refl) p
