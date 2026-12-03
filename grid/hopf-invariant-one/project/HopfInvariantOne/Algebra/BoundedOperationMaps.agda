{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.BoundedOperationMaps where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom; compGroupHom; trivGroupHom)

-- Only bounded degrees occur, and bounds can differ on the input and output.
module At (w : ℕ) (O : ℕ → Type₀) where
  record Row : Type₁ where
    field
      Gr : ℕ → AbGroup ℓ-zero
      act : (g e : ℕ) → g + e ≤ w → O e → AbGroupHom (Gr g) (Gr (g + e))
  record Map (X Y : Row) : Type₀ where
    private module X = Row X
    private module Y = Row Y
    field
      at : (g : ℕ) → g ≤ w → AbGroupHom (X.Gr g) (Y.Gr g)
      linear : (g e : ℕ) (b : g ≤ w) (l : g + e ≤ w) (a : O e) (z : X.Gr g .fst) →
        at (g + e) l .fst (X.act g e l a .fst z) ≡ Y.act g e l a .fst (at g b .fst z)
  id : {X : Row} → Map X X
  Map.at id _ _ = idGroupHom
  Map.linear id _ _ _ _ _ _ = refl
  zero-map : {X Y : Row} → Map X Y
  Map.at zero-map _ _ = trivGroupHom
  Map.linear (zero-map {Y = Y}) g e b l a z = sym (IsGroupHom.pres1 (Row.act Y g e l a .snd))
  then : {X Y Z : Row} → Map X Y → Map Y Z → Map X Z
  Map.at (then f q) t b = compGroupHom (Map.at f t b) (Map.at q t b)
  Map.linear (then f q) g e b l a z = cong (Map.at q (g + e) l .fst) (Map.linear f g e b l a z) ∙ Map.linear q g e b l a (Map.at f g b .fst z)
  sum : {X Y : Row} → Map X Y → Map X Y → Map X Y
  Map.at (sum {X} {Y} f q) t b = addGroupHom (Row.Gr X t) (Row.Gr Y t) (Map.at f t b) (Map.at q t b)
  Map.linear (sum {Y = Y} f q) g e b l a z = cong₂ (AbGroupStr._+_ (Row.Gr Y (g + e) .snd)) (Map.linear f g e b l a z) (Map.linear q g e b l a z)
    ∙ sym (IsGroupHom.pres· (Row.act Y g e l a .snd) (Map.at f g b .fst z) (Map.at q g b .fst z))
