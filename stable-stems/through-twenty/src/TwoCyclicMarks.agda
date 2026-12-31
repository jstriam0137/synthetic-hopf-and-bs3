{-# OPTIONS --safe --cubical --guardedness #-}
module TwoCyclicMarks where

-- A homomorphism out of two cyclic factors is determined by the two
-- generator images. Thus auxiliary choices used only to prove that a
-- marked chart exists can be forgotten by propositional elimination.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (equivEq)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; compGroupHom; GroupEquiv→GroupHom; GroupEquiv≡; idGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open IsGroupHom

module Cyclic (m : ℕ) where
  group = ℤGroup/ suc m
  module C = Chart m group idGroupEquiv
  abstract
    agree : {G : Group₀} (f g : GroupHom group G) →
      fst f C.generator ≡ fst g C.generator → (x : fst group) → fst f x ≡ fst g x
    agree {G} f g p x = cong (fst f) (sym (C.generates x))
      ∙ homPresℤ· f C.generator (pos (fst x))
      ∙ cong (pos (fst x) ℤ[ G ]·_) p
      ∙ sym (homPresℤ· g C.generator (pos (fst x))) ∙ cong (fst g) (C.generates x)

module Pair (m n : ℕ) where
  private
    module A = Cyclic m
    module B = Cyclic n
    module X = GroupStr (snd A.group)
    module Y = GroupStr (snd B.group)
  P = DirProd A.group B.group

  private
    l : GroupHom A.group P
    l = (λ x → x , Y.1g) , makeIsGroupHom λ _ _ → ≡-× refl (sym (Y.·IdR _))
    r : GroupHom B.group P
    r = (λ y → X.1g , y) , makeIsGroupHom λ _ _ → ≡-× (sym (X.·IdR _)) refl

  left right : fst P
  left = fst l A.C.generator
  right = fst r B.C.generator

  abstract
    agree : {G : Group₀} (f g : GroupHom P G) →
      fst f left ≡ fst g left → fst f right ≡ fst g right →
      (u : fst P) → fst f u ≡ fst g u
    agree {G} f g p q (x , y) = expand f ∙ cong₂ (GroupStr._·_ (snd G))
      (A.agree (compGroupHom l f) (compGroupHom l g) p x)
      (B.agree (compGroupHom r f) (compGroupHom r g) q y) ∙ sym (expand g)
      where
      expand : (h : GroupHom P G) → fst h (x , y) ≡ GroupStr._·_ (snd G) (fst h (fst l x)) (fst h (fst r y))
      expand h = cong (fst h) (sym (≡-× (X.·IdR x) (Y.·IdL y))) ∙ pres· (snd h) (fst l x) (fst r y)

    unique : {G : Group₀} (e d : GroupEquiv P G) →
      fst (fst e) left ≡ fst (fst d) left → fst (fst e) right ≡ fst (fst d) right → e ≡ d
    unique e d p q = GroupEquiv≡ (equivEq (funExt
      (agree (GroupEquiv→GroupHom e) (GroupEquiv→GroupHom d) p q)))
