{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.TransportProjectionCoherence where

-- The two exact transport cubes in the orientation used when reading
-- square components out of complete square/cap data.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Transport
import SyntheticGeometry.BS3.Selected.SubstCommSliceComposite as Compose

composition : ∀ {ℓA ℓB ℓC} {A : Type ℓA}
  (B : A → Type ℓB) (C : A → Type ℓC)
  (F : (a : A) → B a → C a)
  {x y z : A} (p : x ≡ y) (q : y ≡ z) (u : B x)
  → cong (F z) (sym (substComposite B p q u))
      ∙ sym (substCommSlice B C F (p ∙ q) u)
    ≡ sym (substCommSlice B C F q (subst B p u))
      ∙ cong (subst C q) (sym (substCommSlice B C F p u))
      ∙ sym (substComposite C p q (F x u))
composition B C F {z = z} p q u = sym (symDistr whole mapped-composite)
  ∙ cong sym (Compose.composite B C F p q u)
  ∙ symDistr target-composite (mapped-first ∙ last)
  ∙ cong (_∙ sym target-composite) (symDistr mapped-first last)
  ∙ sym (assoc (sym last) (sym mapped-first) (sym target-composite))
  where
  whole = substCommSlice B C F (p ∙ q) u
  mapped-composite = cong (F z) (substComposite B p q u)
  target-composite = substComposite C p q (F _ u)
  mapped-first = cong (subst C q) (substCommSlice B C F p u)
  last = substCommSlice B C F q (subst B p u)

