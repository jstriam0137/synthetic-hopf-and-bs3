{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.BooleanCharacterLiftStep where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; _⊕_)
open import Cubical.Data.Sigma using (Σ-syntax)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom; idGroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)

module Line (G : AbGroup ℓ-zero) where
  module H = AbGroupStr (G .snd)
  Two = (x : G .fst) → x H.+ x ≡ H.0g
  at : G .fst → Bool → G .fst
  at v false = H.0g
  at v true = v
  hom : Two → (v : G .fst) → AbGroupHom Scalars G
  hom two v .fst = at v
  hom two v .snd = makeIsGroupHom λ { false b → sym (H.+IdL (at v b)) ; true false → sym (H.+IdR v) ; true true → sym (two v) }

module Kernel {G : AbGroup ℓ-zero} (p : AbGroupHom G Scalars) where
  module H = AbGroupStr (G .snd)
  K : AbGroup ℓ-zero
  K = Group→AbGroup (kerGroup p) λ x y → kerGroup≡ p (H.+Comm (x .fst) (y .fst))
  inclusion : AbGroupHom K G
  inclusion = fst , makeIsGroupHom λ _ _ → refl
  two : Line.Two G → Line.Two K
  two e z = kerGroup≡ p (e (z .fst))

module At {A B G : AbGroup ℓ-zero} (u : AbGroupHom A B) (f : AbGroupHom G B)
  (twoA : Line.Two A) (twoG : Line.Two G) (p : AbGroupHom G Scalars)
  (v : G .fst) (read : p .fst v ≡ true) (a : A .fst) (over : u .fst a ≡ f .fst v) where
  module Z = Kernel p
  module H = AbGroupStr (G .snd)
  module T = AbGroupStr (B .snd)
  private
    s = Line.hom G twoG v
    t = Line.hom A twoA a
    sc = compGroupHom p s
    total : AbGroupHom G G
    total = compHom (AbGroup→Group G) G idGroupHom sc
    read-line : (b : Bool) → p .fst (s .fst b) ≡ b
    read-line false = IsGroupHom.pres1 (p .snd)
    read-line true = read
    cancel : (b : Bool) → b ⊕ b ≡ false
    cancel false = refl
    cancel true = refl
    zero : (g : G .fst) → p .fst (total .fst g) ≡ false
    zero g = IsGroupHom.pres· (p .snd) g (sc .fst g) ∙ cong (p .fst g ⊕_) (read-line (p .fst g)) ∙ cancel (p .fst g)
    line-lift : (b : Bool) → u .fst (t .fst b) ≡ f .fst (s .fst b)
    line-lift false = IsGroupHom.pres1 (u .snd) ∙ sym (IsGroupHom.pres1 (f .snd))
    line-lift true = over
    back : (g : G .fst) → total .fst g H.+ sc .fst g ≡ g
    back g = sym (H.+Assoc g (sc .fst g) (sc .fst g)) ∙ cong (g H.+_) (twoG (sc .fst g)) ∙ H.+IdR g
  remainder : AbGroupHom G Z.K
  remainder .fst g = total .fst g , zero g
  remainder .snd = makeIsGroupHom λ x y → kerGroup≡ p (IsGroupHom.pres· (total .snd) x y)
  extend : AbGroupHom Z.K A → AbGroupHom G A
  extend h = compHom (AbGroup→Group G) A (compGroupHom remainder h) (compGroupHom p t)
  extends : (h : AbGroupHom Z.K A) (square : (z : Z.K .fst) → u .fst (h .fst z) ≡ f .fst (z .fst))
    (g : G .fst) → u .fst (extend h .fst g) ≡ f .fst g
  extends h square g = IsGroupHom.pres· (u .snd) (h .fst (remainder .fst g)) (t .fst (p .fst g))
    ∙ cong₂ T._+_ (square (remainder .fst g)) (line-lift (p .fst g))
    ∙ sym (IsGroupHom.pres· (f .snd) (total .fst g) (sc .fst g)) ∙ cong (f .fst) (back g)
