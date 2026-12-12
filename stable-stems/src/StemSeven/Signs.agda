{-# OPTIONS --safe --cubical --guardedness #-}
module StemSeven.Signs where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int using (ℤ; pos)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)

module At (B : Group₀) where
  open GroupStr (snd B)
  open GroupTheory B using (inv1g; invInv; invDistr)

  Signed : fst B → fst B → Type₀
  Signed x y = (x ≡ y) ⊎ (x ≡ inv y)

  opposite : {x y : fst B} → Signed x y → Signed (inv x) y
  opposite (inl p) = inr (cong inv p)
  opposite {y = y} (inr p) = inl (cong inv p ∙ invInv y)

  reverse : {x y : fst B} → Signed x y → Signed y x
  reverse (inl p) = inl (sym p)
  reverse {y = y} (inr p) = inr (sym (cong inv p ∙ invInv y))

  zero : {x y : fst B} → Signed x y → y ≡ 1g → x ≡ 1g
  zero (inl p) q = p ∙ q
  zero (inr p) q = p ∙ cong inv q ∙ inv1g

  map : {C : Group₀} (f : GroupHom C B) {x y : fst C}
    → (x ≡ y) ⊎ (x ≡ GroupStr.inv (snd C) y) → Signed (fst f x) (fst f y)
  map f (inl p) = inl (cong (fst f) p)
  map f {y = y} (inr p) = inr (cong (fst f) p ∙ IsGroupHom.presinv (snd f) y)

  Half : fst B → Type₀
  Half x = Σ[ y ∈ fst B ] pos 2 ℤ[ B ]· y ≡ x

  double : (x : fst B) → pos 2 ℤ[ B ]· x ≡ x · x
  double x = cong (x ·_) (·IdR x)

  module Abelian (comm : (x y : fst B) → x · y ≡ y · x) where
    neg : GroupHom B B
    neg = inv , makeIsGroupHom (λ x y → invDistr x y ∙ comm (inv y) (inv x))

    scale : {x y : fst B} (k : ℤ) → Signed x y →
      Signed (k ℤ[ B ]· x) (k ℤ[ B ]· y)
    scale k (inl p) = inl (cong (k ℤ[ B ]·_) p)
    scale {y = y} k (inr p) = inr (cong (k ℤ[ B ]·_) p ∙ sym (homPresℤ· neg y k))

    half : {x y : fst B} → Signed x y → Half y → Half x
    half (inl p) (z , q) = z , q ∙ sym p
    half (inr p) (z , q) = inv z , sym (homPresℤ· neg z (pos 2)) ∙ cong inv q ∙ sym p

    twice : GroupHom B B
    twice .fst x = pos 2 ℤ[ B ]· x
    twice .snd = makeIsGroupHom λ x y →
        double (x · y) ∙ sym (·Assoc x y (x · y))
      ∙ cong (x ·_) (·Assoc y x y ∙ cong (_· y) (comm y x) ∙ sym (·Assoc x y y))
      ∙ ·Assoc x x (y · y) ∙ cong₂ _·_ (sym (double x)) (sym (double y))

    half-difference : (x y z : fst B)
      → pos 2 ℤ[ B ]· x · inv y ≡ pos 2 ℤ[ B ]· z → Half y
    half-difference x y z p = (inv z · x) ,
        IsGroupHom.pres· (snd twice) (inv z) x
      ∙ cong (_· fst twice x) (IsGroupHom.presinv (snd twice) z ∙ cong inv (sym p))
      ∙ inv-cancel (fst twice x) y
      where
      inv-cancel : (s t : fst B) → inv (s · inv t) · s ≡ t
      inv-cancel s t = cong (_· s) (invDistr s (inv t) ∙ cong (_· inv s) (invInv t))
        ∙ sym (·Assoc t (inv s) s) ∙ cong (t ·_) (·InvL s) ∙ ·IdR t
