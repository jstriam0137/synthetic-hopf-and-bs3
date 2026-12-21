{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ResiduePlane where

-- An inhabited normal coset need not come with a representative.
-- Put the elementary abelian group structure directly on the same
-- set quotient, then use a pair of marked residues as coordinates.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Nat.Base using (suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr; makeGroup-right)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
import Cubical.HITs.SetQuotients as Q
import Cubical.HITs.PropositionalTruncation as T
import MarkedCoset
open import SevenSplit using (C₂; module Extend)

module For (G : Group₀) (d : GroupHom G G)
  (doubles : (a : fst G) → fst d a ≡ pos 2 ℤ[ G ]· a)
  (comm : (x y : fst G) → GroupStr._·_ (snd G) x y ≡ GroupStr._·_ (snd G) y x) where
  module M = MarkedCoset.For d
  open M using (Quotient; project)
  private
    module A = GroupStr (snd G)
    origin = project A.1g

    left : (x y z : fst G) → M.Same x y → project (x A.· z) ≡ project (y A.· z)
    left x y z p = Q.eq/ _ _ (T.map (λ { (v , t) → v , A.·Assoc _ _ _ ∙ cong (A._· z) t }) p)

    add : Quotient → Quotient → Quotient
    add = Q.rec2 Q.squash/ (λ x y → project (x A.· y)) left
      (λ x y z p → cong project (comm x y) ∙ left y z x p ∙ cong project (comm z x))

    abstract
      assoc : (x y z : Quotient) → add x (add y z) ≡ add (add x y) z
      assoc = Q.elimProp3 (λ _ _ _ → Q.squash/ _ _) (λ x y z → cong project (A.·Assoc x y z))
      unit : (x : Quotient) → add x origin ≡ x
      unit = Q.elimProp (λ _ → Q.squash/ _ _) (λ x → cong project (A.·IdR x))
      square : (x : Quotient) → add x x ≡ origin
      square = Q.elimProp (λ _ → Q.squash/ _ _) λ x → sym (Q.eq/ _ _
        T.∣ x , A.·IdR _ ∙ doubles x ∙ cong (x A.·_) (A.·IdR _) ∣₁)
      swaps : (x y : Quotient) → add x y ≡ add y x
      swaps = Q.elimProp2 (λ _ _ → Q.squash/ _ _) (λ x y → cong project (comm x y))

  group : Group₀
  group = makeGroup-right origin add (λ x → x) Q.squash/ assoc unit square

  projection : GroupHom G group
  projection = project , makeIsGroupHom (λ _ _ → refl)

  module Plane (s t : Quotient) (live : ¬ (s ≡ origin)) (other : ¬ (t ≡ origin))
    (distinct : ¬ (t ≡ s)) where
    private
      module B = GroupStr (snd group)
      axis : fst C₂ → Quotient
      axis (0 , _) = origin
      axis (suc _ , _) = s
      hom : GroupHom C₂ group
      hom = axis , makeIsGroupHom λ
        { (0 , _) (0 , _) → sym (unit _)
        ; (0 , _) (1 , _) → sym (B.·IdL _)
        ; (1 , _) (0 , _) → sym (unit _)
        ; (1 , _) (1 , _) → sym (square s)
        ; (suc (suc _) , p) _ → Empty.rec p
        ; _ (suc (suc _) , p) → Empty.rec p }
      period : pos 2 ℤ[ group ]· t ≡ origin
      period = cong (add t) (unit t) ∙ square t
    inclusion : GroupHom (DirProd C₂ C₂) group
    inclusion = Extend.hom C₂ group hom swaps t period

    abstract
      first : fst inclusion ((1 , tt) , (0 , tt)) ≡ s
      first = unit s
      second : fst inclusion ((0 , tt) , (1 , tt)) ≡ t
      second = B.·IdL _
      injective : isInjective inclusion
      injective ((0 , _) , (0 , _)) p = refl
      injective ((1 , _) , (0 , _)) p = Empty.rec (live (sym first ∙ p))
      injective ((0 , _) , (1 , _)) p = Empty.rec (other (sym second ∙ p))
      injective ((1 , _) , (1 , _)) p = Empty.rec (distinct (GroupTheory.·CancelL group s
        (p ∙ sym (square s))))
      injective ((suc (suc _) , r) , _) _ = Empty.rec r
      injective (_ , (suc (suc _) , r)) _ = Empty.rec r
