{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ColoredJoinAttachment where

-- Two consecutive old skeleta presented as pushouts. Mapping out of
-- the next colored skeleton extends a predecessor map by the old cells
-- and the radial paths of the new cells, with their entire side square.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push)

module At {ℓ : Level} {A K D : Type ℓ} (attach : K → A) (face : K → D) where
  Middle = Pushout attach face

  module Next {V E : Type ℓ} (upper : V → Middle) (disk : V → E) (P : Type ℓ) where
    Top = Pushout upper disk
    Previous = Pushout {A = A × P} {B = Middle} {C = P} (λ z → inl (z .fst)) snd
    Current = Pushout {A = Middle × P} {B = Top} {C = P} (λ z → inl (z .fst)) snd

    include : Previous → Current
    include (inl a) = inl (inl a)
    include (inr p) = inr p
    include (push (a , p) t) = push (inl a , p) t

    module Mapping {ℓ' : Level} (Z : Type ℓ') where
      record Extension : Type (ℓ-max ℓ ℓ') where
        field
          predecessor : Previous → Z
          old-cell : E → Z
          old-face : (v : V) → predecessor (inl (upper v)) ≡ old-cell (disk v)
          radial : (d : D) (p : P) → predecessor (inl (inr d)) ≡ predecessor (inr p)
          side : (k : K) (p : P) →
            PathP (λ i → predecessor (inl (push k i)) ≡ predecessor (inr p))
              (cong predecessor (push (attach k , p))) (radial (face k) p)
      open Extension

      read : (Current → Z) → Extension
      predecessor (read w) x = w (include x)
      old-cell (read w) e = w (inl (inr e))
      old-face (read w) v i = w (inl (push v i))
      radial (read w) d p i = w (push (inr d , p) i)
      side (read w) k p i j = w (push (push k i , p) j)

      extend : Extension → Current → Z
      extend u (inl (inl a)) = predecessor u (inl a)
      extend u (inl (inr e)) = old-cell u e
      extend u (inl (push v i)) = old-face u v i
      extend u (inr p) = predecessor u (inr p)
      extend u (push (inl a , p) t) = predecessor u (push (a , p) t)
      extend u (push (inr d , p) t) = radial u d p t
      extend u (push (push k i , p) t) = side u k p i t

      private
        on-previous : (u : Extension) (x : Previous) → extend u (include x) ≡ predecessor u x
        on-previous u (inl a) = refl
        on-previous u (inr p) = refl
        on-previous u (push (a , p) t) = refl

      mapping : Iso (Current → Z) Extension
      Iso.fun mapping = read
      Iso.inv mapping = extend
      predecessor (Iso.sec mapping u i) x = on-previous u x i
      old-cell (Iso.sec mapping u i) = old-cell u
      old-face (Iso.sec mapping u i) = old-face u
      radial (Iso.sec mapping u i) = radial u
      side (Iso.sec mapping u i) = side u
      Iso.ret mapping w r (inl (inl a)) = w (inl (inl a))
      Iso.ret mapping w r (inl (inr e)) = w (inl (inr e))
      Iso.ret mapping w r (inl (push v i)) = w (inl (push v i))
      Iso.ret mapping w r (inr p) = w (inr p)
      Iso.ret mapping w r (push (inl a , p) t) = w (push (inl a , p) t)
      Iso.ret mapping w r (push (inr d , p) t) = w (push (inr d , p) t)
      Iso.ret mapping w r (push (push k i , p) t) = w (push (push k i , p) t)
