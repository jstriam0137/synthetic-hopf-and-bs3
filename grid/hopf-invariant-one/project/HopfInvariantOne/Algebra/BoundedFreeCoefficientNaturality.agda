{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.BoundedFreeCoefficientNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_; +-assoc)
open import Cubical.Data.Nat.Order using (_≤_; isProp≤; ≤-trans; ≤SumLeft)
open import Cubical.Algebra.AbGroup.Base

module Window (w : ℕ) (O : ℕ → Type₀) (mul : ∀ f e → O e → O f → O (f + e)) where
  module Action (X : ℕ → AbGroup ℓ-zero) where
    Operations : Type₀
    Operations = (g e : ℕ) → g + e ≤ w → O e → AbGroupHom (X g) (X (g + e))
    module With (op : Operations) where
      Associative : Type₀
      Associative = (g f e : ℕ) (lo : g + f ≤ w) (hi : (g + f) + e ≤ w) (all : g + (f + e) ≤ w)
        (a : O f) (b : O e) (x : X g .fst) →
        subst (λ t → X t .fst) (sym (+-assoc g f e)) (op (g + f) e hi b .fst (op g f lo a .fst x))
          ≡ op g (f + e) all (mul f e b a) .fst x
  module Maps (X Y : ℕ → AbGroup ℓ-zero)
    (α : Action.Operations X) (β : Action.Operations Y)
    (A : Action.With.Associative X α) (B : Action.With.Associative Y β)
    (map : (g : ℕ) → g ≤ w → AbGroupHom (X g) (Y g)) where
    private
      cast : (V : ℕ → Type₀) {a b : ℕ} (p : a ≡ b) (x : V a) → subst V (sym p) (subst V p x) ≡ x
      cast V {a} p x = J (λ b p → subst V (sym p) (subst V p x) ≡ x)
        (substRefl {B = V} (subst V refl x) ∙ substRefl {B = V} x) p
      natural : {a b : ℕ} (p : a ≡ b) (i : a ≤ w) (j : b ≤ w) (x : X a .fst) →
        subst (λ u → Y u .fst) p (map a i .fst x) ≡ map b j .fst (subst (λ u → X u .fst) p x)
      natural {a} p = J (λ b p → (i : a ≤ w) (j : b ≤ w) (x : X a .fst) →
        subst (λ u → Y u .fst) p (map a i .fst x) ≡ map b j .fst (subst (λ u → X u .fst) p x))
        (λ i j x → substRefl {B = λ u → Y u .fst} (map a i .fst x)
          ∙ cong (λ q → map a q .fst x) (isProp≤ i j) ∙ cong (map a j .fst) (sym (substRefl {B = λ u → X u .fst} x))) p
    module Coordinate (g : ℕ) (x : X g .fst) (y : Y g .fst)
      (named : (f : ℕ) (lo : g + f ≤ w) (a : O f) →
        map (g + f) lo .fst (α g f lo a .fst x) ≡ β g f lo a .fst y) where
      abstract
        weighted : (f e : ℕ) (lo : g + f ≤ w) (hi : (g + f) + e ≤ w) (a : O f) (b : O e) →
          let u = α g f lo a .fst x in
          map ((g + f) + e) hi .fst (α (g + f) e hi b .fst u) ≡
            β (g + f) e hi b .fst (map (g + f) lo .fst u)
        weighted f e lo hi a b = sym (cast V p z) ∙ cong (subst V (sym p))
          (natural p hi all _ ∙ cong (map (g + (f + e)) all .fst) (A g f e lo hi all a b x)
           ∙ named (f + e) all (mul f e b a) ∙ sym (B g f e lo hi all a b y))
          ∙ cast V p _ ∙ cong (β (g + f) e hi b .fst) (sym (named f lo a))
          where
          V : ℕ → Type₀
          V t = Y t .fst
          p : (g + f) + e ≡ g + (f + e)
          p = sym (+-assoc g f e)
          all : g + (f + e) ≤ w
          all = subst (_≤ w) p hi
          z : V ((g + f) + e)
          z = map ((g + f) + e) hi .fst (α (g + f) e hi b .fst (α g f lo a .fst x))

    Law : (t e : ℕ) → t ≤ w → t + e ≤ w → O e → X t .fst → Type₀
    Law t e i j b x = map (t + e) j .fst (α t e j b .fst x) ≡ β t e j b .fst (map t i .fst x)
    move : {u t : ℕ} (p : u ≡ t) (e : ℕ) (i : t ≤ w) (j : t + e ≤ w) (b : O e)
      (x : X u .fst) (y : X t .fst) (axis : subst (λ v → X v .fst) p x ≡ y) →
      ((l : u ≤ w) (h : u + e ≤ w) → Law u e l h b x) → Law t e i j b y
    move {u} p e = J (λ t p → (i : t ≤ w) (j : t + e ≤ w) (b : O e) (x : X u .fst) (y : X t .fst)
        (axis : subst (λ v → X v .fst) p x ≡ y) → ((l : u ≤ w) (h : u + e ≤ w) → Law u e l h b x) → Law t e i j b y)
      (λ i j b x y path law → subst (Law u e i j b) (sym (substRefl {B = λ v → X v .fst} x) ∙ path) (law i j)) p
