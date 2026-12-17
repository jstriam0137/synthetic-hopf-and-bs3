{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EtaShift where

-- Compare both actions of η on the entire ninth stable stem. The join
-- square lives on S²⁵ → S¹⁵, so it needs no unstable descent of either
-- factor. The possible orientation change disappears on an involution.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.Pointed using (_→∙_; _∘∙_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Join as J
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import StemSeven.JamesJoin using (chart; natural; natural-left; up) renaming (left to chart-left)
open import JoinInterchange using (module Side; module Compare; suspended; normalize-many)
open import SuspensionComposition using (raise; module Along)
open import StableStems.Range using (module Stem)
open import LowProducts using (η; module Product)
import MuProduct as M

module Mixed (f : S₊∙ 4 →∙ S₊∙ 3) (g : S₊∙ 20 →∙ S₊∙ 11) where
  private
    F = J.join→ (fst f) (idfun (S₊ 20))
    G = J.join→ (idfun (S₊ 3)) (fst g)
    H = J.join→ (idfun (S₊ 4)) (fst g)
    K = J.join→ (fst f) (idfun (S₊ 11))
    square : (x : J.join (S₊ 4) (S₊ 20)) → G (F x) ≡ K (H x)
    square (J.inl x) = refl
    square (J.inr y) = refl
    square (J.push x y i) = refl

    u = chart 20 (S₊ 4)
    v = chart-left 3 (S₊ 11)
    a = Along.ordinary 3 2 21 f
    b = Along.ordinary 19 10 4 g
    c = Along.ordinary 19 10 5 g
    d = Along.ordinary 3 2 12 f

    module First = Side 23 22 13 F G (fst a) (fst b)
      (suspended 23 22 (up 20 (fst f))) (suspended 22 13 (up 3 (fst g)))
      u (chart 20 (S₊ 3)) (chart-left 3 (S₊ 20)) v (natural 20 (fst f)) (natural-left 3 (fst g))
    module Second = Side 23 14 13 H K (fst c) (fst d)
      (suspended 23 14 (up 4 (fst g))) (suspended 14 13 (up 11 (fst f)))
      (chart-left 4 (S₊ 20)) (chart-left 4 (S₊ 11)) (chart 11 (S₊ 4)) (chart 11 (S₊ 3))
      (natural-left 4 (fst g)) (natural 11 (fst f))
    module Check = Compare 23 12 (G ∘ F) (K ∘ H) u v (b ∘∙ a) (d ∘∙ c)
    module A = GroupStr (snd (π'Gr 24 (S₊∙ 15)))

  x = ∣ raise 19 10 4 g ∘∙ raise 3 2 21 f ∣₂
  y = ∣ raise 3 2 12 f ∘∙ raise 19 10 5 g ∣₂

  abstract
    interchange : T.∥ (x ≡ y) ⊎ (x ≡ A.inv y) ∥₁
    interchange = T.map (λ { (inl p) → inl (sym l ∙ p ∙ r) ; (inr p) → inr (sym l ∙ p ∙ cong A.inv r) })
      (Check.compare square (First.read u v) (Second.read u v))
      where
      l : ∣ b ∘∙ a ∣₂ ≡ x
      l = cong ∣_∣₂ (cong₂ _∘∙_ (normalize-many 19 10 4 g) (normalize-many 3 2 21 f))
      r : ∣ d ∘∙ c ∣₂ ≡ y
      r = cong ∣_∣₂ (cong₂ _∘∙_ (normalize-many 3 2 12 f) (normalize-many 19 10 5 g))

left : GroupHom M.Nine M.Ten
left = compGroupHom (suspMapπ'Hom {A = S₊∙ 11} 19)
  (compGroupHom (suspMapπ'Hom {A = S₊∙ 12} 20) (π'∘∙Hom 21 (η 9)))

private
  module A = GroupStr (snd M.Ten)
  module B = GroupStr (snd (Stem.G 10 3))
  e = Stem.stabilize 10 3
  send = fst (fst e)
  abstract
    at-six : η 6 ≡ raise 3 2 6 (η 0)
    at-six = refl
    at-twelve : η 12 ≡ raise 3 2 12 (η 0)
    at-twelve = cong (raise 9 8 6) at-six
    at-eighteen : η 18 ≡ raise 3 2 18 (η 0)
    at-eighteen = cong (raise 15 14 6) at-twelve
    at-twenty-one : η 21 ≡ raise 3 2 21 (η 0)
    at-twenty-one = cong (raise 21 20 3) at-eighteen

    sign : (x : fst M.Nine) → B.inv (send (fst M.right x)) ≡ send (fst M.right x)
    sign x = sym (IsGroupHom.presinv (snd e) (fst M.right x))
      ∙ cong send (sym (GroupTheory.invUniqueR M.Ten
        (cong (fst M.right x A.·_) (sym (A.·IdR _)) ∙ M.twice x)))

    reflect : (x y : fst M.Ten) → send x ≡ send y → x ≡ y
    reflect x y p = sym (retEq (fst e) x) ∙ cong (invEq (fst e)) p ∙ retEq (fst e) y

  module At (g : S₊∙ 20 →∙ S₊∙ 11) where
    module Orders = Mixed (η 0) g
    module R = Product 10 20 (raise 19 10 1 g) (η 18)
    module L = Product 10 12 (η 9) (raise 19 10 2 g)
    abstract
      first : Orders.x ≡ send (fst M.right ∣ g ∣₂)
      first = cong ∣_∣₂ (cong (raise 19 10 4 g ∘∙_) (sym at-twenty-one)) ∙ R.stabilize 3
      second : Orders.y ≡ send (fst left ∣ g ∣₂)
      second = cong ∣_∣₂ (cong (_∘∙ raise 19 10 5 g) (sym at-twelve)) ∙ L.stabilize 3

      compare : fst left ∣ g ∣₂ ≡ fst M.right ∣ g ∣₂
      compare = reflect _ _ (sym second ∙ T.rec (B.is-set _ _)
        (λ { (inl r) → sym r ∙ first
           ; (inr r) → sym (GroupTheory.invInv (Stem.G 10 3) Orders.y)
               ∙ cong B.inv (sym r ∙ first) ∙ sign ∣ g ∣₂ }) Orders.interchange)

abstract
  commutes : (x : π' 20 (S₊∙ 11)) → fst left x ≡ fst M.right x
  commutes = ST.elim (λ _ → ST.isSetPathImplicit) At.compare
