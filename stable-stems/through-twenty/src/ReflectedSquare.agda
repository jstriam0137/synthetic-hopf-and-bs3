{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ReflectedSquare where

-- A multiplication square for q∘f pulls back to one for f as
-- soon as the kernel of q has trivial p-torsion.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import ThreeByThree using (Reflects)
open import MultipleLift using (Divides)
open IsGroupHom

module At (p : ℕ) {A B C : Group₀} (c : Comm B) (f : GroupHom A B) (q : GroupHom B C) where
  private
    module B = GroupStr (snd B)
    module C = GroupStr (snd C)
    h = Torsion.scale B c p
    abstract
      same : Reflects p q → (x y : fst B) → fst h x ≡ fst h y → fst q x ≡ fst q y → x ≡ y
      same test x y t u = GroupTheory.·CancelR B (B.inv y)
        (test (x B.· B.inv y)
          (pres· (snd h) _ _ ∙ cong₂ B._·_ t (presinv (snd h) y) ∙ B.·InvR _)
          (pres· (snd q) _ _ ∙ cong₂ C._·_ u (presinv (snd q) y) ∙ C.·InvR _) ∙ sym (B.·InvR y))
  abstract
    cancel : Reflects p q → Divides p (compGroupHom f q) → Divides p f
    cancel test composite x y t = T.map (λ { (v , e , a) → v , e ,
      same test (fst f v) y (sym (homPresℤ· f v (pos p)) ∙ cong (fst f) e ∙ sym t) a })
      (composite x (fst q y) (sym (homPresℤ· q y (pos p)) ∙ cong (fst q) t))
