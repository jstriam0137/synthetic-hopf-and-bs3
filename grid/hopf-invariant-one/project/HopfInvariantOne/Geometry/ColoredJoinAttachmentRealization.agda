{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ColoredJoinAttachmentRealization where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Sum.Base using () renaming (inl to old; inr to new)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import HopfInvariantOne.Geometry.ColoredJoinAttachmentPushout as Push
open import HopfInvariantOne.Geometry.ColoredJoinAttachmentConeExtension using (to-apex)

module At {ℓ : Level} {A T : Type ℓ} (B D : T → Type ℓ)
  (attach : (c : T) → B c → A) (bd : (c : T) → B c → D c) where
  module F = Push.At B D attach bd
  module Next {V E : Type ℓ} (upper : V → F.F.U.Middle) (disk : V → E) (P : Type ℓ) where
    module N = F.Next upper disk P
    module U = N.U
    module Cell = N.Cell
    realize : N.Attached → U.Current
    realize (inl x) = U.include x
    realize (inr (old e)) = inl (inr e)
    realize (inr (new (c , p , x))) = Cell.characteristic c p x
    realize (push (old v) j) = inl (push v j)
    realize (push (new (c , p , x)) j) = Cell.commutes c p x (~ j)

    private
      normalized = Iso.fun (N.Mapping.mapping U.Current) (λ x → x)
      module Carry (c : T) (b : B c) (p : P) where
        face : I → I → U.Current
        face a s = push (push (c , b) a , p) s
        -- Slide a radial edge to the boundary edge. The whole top edge of
        -- the square is the apex, which supplies the corner of the filler.
        slide : I → I → I → I → U.Current
        slide t s i j = hcomp
          (λ k → λ { (s = i1) → inr p
                   ; (t = i0) → face i1 (s ∨ (j ∧ ~ i))
                   ; (i = i0) → face (~ t) (s ∨ j)
                   ; (i = i1) → face ((~ t) ∨ j) s
                   ; (j = i0) → face (~ t) s
                   ; (j = i1) → face ((~ t) ∨ i ∨ k) (s ∨ ~ i) })
          (face ((~ t) ∨ (i ∧ j)) (s ∨ (j ∧ ~ i)))
      agrees : (x : N.Attached) → normalized x ≡ realize x
      agrees (inl a) = refl
      agrees (inr (old e)) = refl
      agrees (inr (new (c , p , x))) i = Cell.characteristic c p (to-apex x (~ i))
      agrees (push (old v) j) = refl
      agrees (push (new (c , p , inl d)) j) i = push (inr (c , d) , p) (j ∧ ~ i)
      agrees (push (new (c , p , inr (inl b))) j) i = Carry.slide c b p i1 i0 i j
      agrees (push (new (c , p , inr (inr tt))) j) i = inr p
      agrees (push (new (c , p , inr (push b s))) j) i = Carry.slide c b p i1 s i j
      agrees (push (new (c , p , push b t)) j) i = Carry.slide c b p t i0 i j

      natural : ∀ {ℓ'} {Z : Type ℓ'} (w : U.Current → Z) (x : N.Attached) →
        Iso.fun (N.Mapping.mapping Z) w x ≡ w (normalized x)
      natural w (inl a) = refl
      natural w (inr (old e)) = refl
      natural w (inr (new (c , p , x))) = refl
      natural w (push (old v) j) = refl
      natural w (push (new (c , p , inl d)) j) = refl
      natural w (push (new (c , p , inr x)) j) = refl
      natural w (push (new (c , p , push b t)) j) = refl

    precompose : ∀ {ℓ'} {Z : Type ℓ'} (w : U.Current → Z) →
      Iso.fun (N.Mapping.mapping Z) w ≡ (λ x → w (realize x))
    precompose w = funExt λ x → natural w x ∙ cong w (agrees x)

    equivalence : Iso N.Attached U.Current
    Iso.fun equivalence = realize
    Iso.inv equivalence = Iso.inv (N.Mapping.mapping N.Attached) (λ x → x)
    Iso.ret equivalence x = funExt⁻ (sym (precompose (Iso.inv equivalence))
      ∙ Iso.sec (N.Mapping.mapping N.Attached) (λ y → y)) x
    Iso.sec equivalence x = funExt⁻ (isoFunInjective (N.Mapping.mapping U.Current) _ _
      (precompose (λ a → realize (Iso.inv equivalence a))
      ∙ funExt (λ a → cong realize (Iso.ret equivalence a)) ∙ sym (precompose (λ a → a)))) x
