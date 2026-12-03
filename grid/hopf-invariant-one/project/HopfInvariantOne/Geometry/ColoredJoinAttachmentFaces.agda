{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ColoredJoinAttachmentFaces where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (Σ; _×_)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push)
import HopfInvariantOne.Geometry.ColoredJoinAttachment as Update

Cone : ∀ {ℓ} → Type ℓ → Type ℓ
Cone X = Pushout (λ (x : X) → x) (λ _ → tt)

module Pair {ℓ} {B D : Type ℓ} (bd : B → D) where
  Boundary = Pushout {A = B} {B = D} {C = Cone B} bd inl
  cone-map : Cone B → Cone D
  cone-map (inl b) = inl (bd b)
  cone-map (inr tt) = inr tt
  cone-map (push b i) = push (bd b) i
  enter : Boundary → Cone D
  enter (inl d) = inl d
  enter (inr x) = cone-map x
  enter (push b t) = inl (bd b)

module At {ℓ : Level} {A T : Type ℓ} (B D : T → Type ℓ)
  (attach : (c : T) → B c → A) (bd : (c : T) → B c → D c) where
  old : Σ T B → A
  old (c , b) = attach c b
  edge : Σ T B → Σ T D
  edge (c , b) = c , bd c b
  module U = Update.At old edge
  module Next {V E : Type ℓ} (upper : V → U.Middle) (disk : V → E) (P : Type ℓ) where
    module N = U.Next upper disk P
    module Cell (c : T) (p : P) where
      module F = Pair (bd c)
      -- The last face omits p; the apex and every radial path retain p.
      characteristic : Cone (D c) → N.Current
      characteristic (inl d) = inl (inl (inr (c , d)))
      characteristic (inr tt) = inr p
      characteristic (push d i) = push (inr (c , d) , p) i

      previous-side : Cone (B c) → N.Previous
      previous-side (inl b) = inl (inl (attach c b))
      previous-side (inr tt) = inr p
      previous-side (push b i) = push (attach c b , p) i

      attaching : F.Boundary → N.Previous
      attaching (inl d) = inl (inr (c , d))
      attaching (inr x) = previous-side x
      attaching (push b t) = inl (push (c , b) (~ t))

      commutes : (x : F.Boundary) → characteristic (F.enter x) ≡ N.include (attaching x)
      commutes (inl d) = refl
      commutes (inr (inl b)) s = inl (inl (push (c , b) (~ s)))
      commutes (inr (inr tt)) = refl
      commutes (inr (push b j)) s = push (push (c , b) (~ s) , p) j
      commutes (push b t) s = inl (inl (push (c , b) (~ (t ∧ s))))
