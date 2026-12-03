{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.WordVariableBlockSeparation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat using (ℕ; zero; suc; discreteℕ) renaming (_+_ to _+ℕ_)
open import Cubical.Data.Bool using (Bool; true; false; _and_; _⊕_)
import Cubical.Data.Vec as V
open import Cubical.Data.Vec.OperationsNat using (_+n-vec_; +n-vec-lid)
open import Cubical.Relation.Nullary using (yes; no)
open import Cubical.Algebra.CommRing
import Cubical.Algebra.Ring.Properties
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as UP
import HopfInvariantOne.Algebra.ProjectiveMilnorWordVariables as Vars
import HopfInvariantOne.Algebra.ProjectiveChronologicalPaths as Path
import HopfInvariantOne.Algebra.ProjectiveCartanMaskParity as Gate
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)

module GradeMap {m n : ℕ} (map : Vars.Grade m → Vars.Grade n) (unit : map (V.replicate 0) ≡ V.replicate 0)
  (plus : ∀ x y → map (x +n-vec y) ≡ map x +n-vec map y) where
  A = Vars.R m
  B = Vars.R n
  module A = CommRingStr (A .snd)
  module B = CommRingStr (B .snd)
  private
    module R = Cubical.Algebra.Ring.Properties.RingTheory (CommRing→Ring B)
    component : ∀ x → AbGroupHom Scalars (CommRing→AbGroup B)
    component x = DS.base (map x) , makeIsGroupHom (λ b c → sym (DS.base-add (map x) b c))
    extend : AbGroupHom (CommRing→AbGroup A) (CommRing→AbGroup B)
    extend = UP.⊕HIT→H-hom (Vars.Grade m) (λ _ → Bool) (λ _ → Scalars .snd) (CommRing→AbGroup B) component
    f = extend .fst
    multiplicative : ∀ x y → f (x A.· y) ≡ f x B.· f y
    multiplicative = DS.DS-Ind-Prop.f (Vars.Grade m) (λ _ → Bool) (λ _ → Scalars .snd) _
      (λ _ → isPropΠ λ _ → B.is-set _ _)
      (λ y → sym (R.0LeftAnnihilates (f y)))
      (λ i a → DS.DS-Ind-Prop.f (Vars.Grade m) (λ _ → Bool) (λ _ → Scalars .snd) _
        (λ _ → B.is-set _ _) (sym (R.0RightAnnihilates (f (DS.base i a))))
        (λ j b → cong (λ g → DS.base g (a and b)) (plus i j))
        (λ {x} {y} px py → cong₂ B._+_ px py ∙ sym (B.·DistR+ (f (DS.base i a)) (f x) (f y))))
      (λ {x} {y} px py z → cong₂ B._+_ (px z) (py z) ∙ sym (B.·DistL+ (f x) (f y) (f z)))
  hom : CommRingHom A B
  hom = f , makeIsCommRingHom (cong (λ g → DS.base g true) unit) (λ _ _ → refl) multiplicative
  monomial : ∀ x → hom .fst (Vars.monomial x) ≡ Vars.monomial (map x)
  monomial x = refl

module At (p q : ℕ) where
  n = p +ℕ q
  append-plus : ∀ {i j} (x y : Vars.Grade i) (a b : Vars.Grade j) →
    (x V.++ a) +n-vec (y V.++ b) ≡ (x +n-vec y) V.++ (a +n-vec b)
  append-plus V.[] V.[] a b = refl
  append-plus (h V.∷ x) (k V.∷ y) a b = cong ((h +ℕ k) V.∷_) (append-plus x y a b)
  zeros : ∀ i j → V.replicate {n = i} 0 V.++ V.replicate {n = j} 0 ≡ V.replicate 0
  zeros zero j = refl
  zeros (suc i) j = cong (0 V.∷_) (zeros i j)
  left : Vars.Grade p → Vars.Grade n
  left x = x V.++ V.replicate {n = q} 0
  right : Vars.Grade q → Vars.Grade n
  right y = V.replicate {n = p} 0 V.++ y
  combine : ∀ x y → left x +n-vec right y ≡ x V.++ y
  combine x y = append-plus x (V.replicate 0) (V.replicate 0) y ∙ cong₂ V._++_ (Cubical.Data.Vec.OperationsNat.+n-vec-rid x) (+n-vec-lid y)
  module Left = GradeMap left (zeros p q) (λ x y → cong ((x +n-vec y) V.++_) (sym (+n-vec-lid (V.replicate 0))) ∙ sym (append-plus x y _ _))
  module Right = GradeMap right (zeros p q) (λ x y → cong (V._++ (x +n-vec y)) (sym (+n-vec-lid (V.replicate 0))) ∙ sym (append-plus _ _ x y))
  private
    charges : ∀ {i j} (u x : Vars.Grade i) (v y : Vars.Grade j) →
      Path.Boolean.charges (u V.++ v) (x V.++ y) ≡ Path.Boolean.charges u x and Path.Boolean.charges v y
    charges V.[] V.[] v y = refl
    charges (a V.∷ u) (b V.∷ x) v y with discreteℕ b a
    ... | yes e = charges u x v y
    ... | no ne = refl
    read-bit : ∀ m u x b → Vars.At.coeff m u .fst (DS.base x b) ≡ b and Path.Boolean.charges u x
    read-bit m u x b with Path.Boolean.charges u x
    ... | true = sym (Cubical.Data.Bool.and-identityʳ b)
    ... | false = sym (Cubical.Data.Bool.and-zeroʳ b)
    rearrange : ∀ a b c d → (a and b) and (c and d) ≡ (a and c) and (b and d)
    rearrange false b c d = refl
    rearrange true false false d = refl
    rearrange true false true d = refl
    rearrange true true c d = refl
  module A = CommRingStr (Vars.R n .snd)
  module B = CommRingStr (BoolCR .snd)
  pairing : ∀ u v x y → Vars.At.coeff n (u V.++ v) .fst (Left.hom .fst x A.· Right.hom .fst y)
    ≡ Vars.At.coeff p u .fst x and Vars.At.coeff q v .fst y
  pairing u v = DS.DS-Ind-Prop.f (Vars.Grade p) (λ _ → Bool) (λ _ → Scalars .snd) _ (λ _ → isPropΠ λ _ → B.is-set _ _)
    (λ y → refl)
    (λ i a → DS.DS-Ind-Prop.f (Vars.Grade q) (λ _ → Bool) (λ _ → Scalars .snd) _ (λ _ → B.is-set _ _)
      (sym (Cubical.Data.Bool.and-zeroʳ _))
      (λ j b → cong (λ g → Vars.At.coeff n (u V.++ v) .fst (DS.base g (a and b))) (combine i j)
        ∙ read-bit n (u V.++ v) (i V.++ j) (a and b) ∙ cong ((a and b) and_) (charges u i v j)
        ∙ rearrange a b _ _ ∙ sym (cong₂ _and_ (read-bit p u i a) (read-bit q v j b)))
      (λ {x} {y} px py → cong₂ _⊕_ px py ∙ sym (B.·DistR+ _ _ _)))
    (λ {x} {y} px py z → cong₂ _⊕_ (px z) (py z) ∙ sym (B.·DistL+ _ _ _))
