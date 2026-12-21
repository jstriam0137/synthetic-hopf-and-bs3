{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwoValueRetraction where

-- A homomorphism taking only two values splits off a specified
-- involution precisely when that involution survives the test.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Nat.Base using (suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isMono; isInIm)
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; compGroupHom; isInjective→isMono)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemThree.CyclicPower using (module Generated)
open IsGroupHom

C₂ = ℤGroup/ 2

module At {G A : Group₀} (f : GroupHom G A) (x : fst G)
  (two : pos 2 ℤ[ G ]· x ≡ GroupStr.1g (snd G))
  (live : ¬ (fst f x ≡ GroupStr.1g (snd A)))
  (cases : (y : fst G) → T.∥ (fst f y ≡ GroupStr.1g (snd A)) ⊎ (fst f y ≡ fst f x) ∥₁) where
  module Axis = Generated G x 1 two
  line = compGroupHom Axis.hom f

  private
    module X = GroupStr (snd G)
    module Y = GroupStr (snd A)
    module B = GroupStr (snd C₂)
    one : fst line (1 , tt) ≡ fst f x
    one = cong (fst f) (X.·IdR x)

    mono : isMono line
    mono = isInjective→isMono line λ
      { (0 , _) p → refl
      ; (1 , _) p → Empty.rec (live (sym one ∙ p))
      ; (suc (suc n) , ()) }

    over : (y : fst G) → Σ[ i ∈ fst C₂ ] fst line i ≡ fst f y
    over y = T.rec (λ u v → Σ≡Prop (λ _ → Y.is-set _ _)
      (mono {fst u} {fst v} (snd u ∙ sym (snd v)))) (λ
        { (inl z) → B.1g , pres1 (snd line) ∙ sym z
        ; (inr p) → (1 , tt) , one ∙ sym p }) (cases y)

  read : GroupHom G C₂
  fst read y = fst (over y)
  snd read = makeIsGroupHom λ y z → mono {fst (over (y X.· z))} {fst (over y) B.· fst (over z)}
    (snd (over (y X.· z)) ∙ pres· (snd f) y z ∙ cong₂ Y._·_ (sym (snd (over y))) (sym (snd (over z)))
      ∙ sym (pres· (snd line) (fst (over y)) (fst (over z))))

  section : (i : fst C₂) → fst read (fst Axis.hom i) ≡ i
  section i = mono {fst read (fst Axis.hom i)} {i} (snd (over (fst Axis.hom i)))

  marked : fst read x ≡ (1 , tt)
  marked = mono {fst read x} {1 , tt} (snd (over x) ∙ sym one)

  evaluation : (y : fst G) → fst f y ≡ fst line (fst read y)
  evaluation y = sym (snd (over y))
