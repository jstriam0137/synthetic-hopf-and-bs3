{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TrackSquareDifference where

-- A loop of maps at any component gives an even difference
-- after squaring. Only the square has to admit a contraction.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (lUnit; assoc; cong-∙; cong₂Funct)
open import Cubical.Foundations.Path using (Square→compPath)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.Group.Base using (π'-comm; ∙Π; ∙Π-comm)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import TrackDifference

motion : {A B : Pointed₀} {f g : A →∙ B} → f ≡ g → fst f ∼ fst g
motion p x i = fst (p i) x

module On (n : ℕ) (A : Pointed₀) (c : isConnected 3 (typ A)) where
  module X = At n A c
  open X.M
  Maps = X.S →∙ A
  null : (f : Maps) → Type
  null f = X.Stop (fst f)

  module AtPoint (f : Maps) (u : null f) where
    read : f ≡ f → fst X.G
    read p = X.measure u (motion p ＊ u)

    abstract
      add : (p q : f ≡ f) → read p · read q ≡ read (p ∙ q)
      add p q = cong (read p ·_) (sym (X.drop (motion p) u (motion q ＊ u)))
        ∙ X.add u (motion p ＊ u) (motion p ＊ motion q ＊ u)
        ∙ cong (X.measure u) (funExt λ x → assoc (motion p x) (motion q x) (u x)
          ∙ cong (_∙ u x) (sym (cong-∙ (λ t → fst t x) p q)))

      commute : (p q w : f ≡ f) → p ∙ w ≡ w ∙ q → read p ≡ read q
      commute p q w e = GroupTheory.·CancelR X.G (read w)
        (add p w ∙ cong read e ∙ sym (add w q) ∙ π'-comm n {A = A} _ _)

  module Diagonal (D : Type) (op : D → D → Maps) (swap : (x y : D) → op x y ≡ op y x) where
    d : D → Maps
    d x = op x x

    contract : {x y : D} → x ≡ y → null (d y) → null (d x)
    contract p t = motion (cong d p) ＊ t

    private
      abstract
        square : (x : D) (p : x ≡ x) (u : null (d x)) →
          Σ[ z ∈ fst X.G ] X.measure (contract refl u) (contract p u) ≡ z · z
        square x p u = M.read r , cong (λ z → X.measure z (contract p u))
            (funExt λ a → sym (lUnit (u a)))
          ∙ cong M.read (cong₂Funct op p p) ∙ sym (M.add r s)
          ∙ cong (M.read r ·_) (sym (M.commute r s (swap x x)
            (Square→compPath (λ i j → swap (p i) x j))))
          where
          module M = AtPoint (d x) u
          r s : d x ≡ d x
          r = cong (λ z → op z x) p
          s = cong (op x) p

    abstract
      even : {x y : D} (p q : x ≡ y) (u : null (d y)) →
        Σ[ z ∈ fst X.G ] X.measure (contract p u) (contract q u) ≡ z · z
      even {x} p = J (λ y a → (q : x ≡ y) (u : null (d y)) →
        Σ[ z ∈ fst X.G ] X.measure (contract a u) (contract q u) ≡ z · z) (square x) p

module Double (n : ℕ) (A : Pointed₀) (c : isConnected 3 (typ A)) =
  On.Diagonal (suc n) A c (S₊∙ (suc (suc n)) →∙ A) ∙Π ∙Π-comm
