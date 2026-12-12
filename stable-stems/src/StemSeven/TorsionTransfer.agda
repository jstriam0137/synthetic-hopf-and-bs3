{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.TorsionTransfer where

-- A homomorphism induces an isomorphism on p-torsion if the
-- kernel and cokernel have exponents invertible modulo p.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (ℕ; suc; _·_; ·-comm; +-comm; +-suc; +-zero)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import Cubical.Algebra.AbGroup.Properties using (ℤ·isHom)
open import StemThree.TwoPrimaryReadout using (multiply)

Comm : Group₀ → Type₀
Comm A = (x y : fst A) → GroupStr._·_ (snd A) x y ≡ GroupStr._·_ (snd A) y x

module Torsion (A : Group₀) (ca : Comm A) (p : ℕ) where
  scale : GroupHom A A
  scale = (pos p ℤ[ A ]·_) , makeIsGroupHom (ℤ·isHom (pos p) (Group→AbGroup A ca))
  group = kerGroup scale

private
  open IsGroupHom

  powers : (A : Group₀) (x : fst A) (m n : ℕ) →
    pos m ℤ[ A ]· (pos n ℤ[ A ]· x) ≡ pos n ℤ[ A ]· (pos m ℤ[ A ]· x)
  powers A x m n = sym (multiply A x m n)
    ∙ cong (λ k → pos k ℤ[ A ]· x) (·-comm m n) ∙ multiply A x n m

  times : (A : Group₀) (x : fst A) (m n : ℕ) →
    pos n ℤ[ A ]· x ≡ GroupStr.1g (snd A) →
    pos n ℤ[ A ]· (pos m ℤ[ A ]· x) ≡ GroupStr.1g (snd A)
  times A x m n p = powers A x n m ∙ cong (pos m ℤ[ A ]·_) p ∙ rUnitℤ· A (pos m)

Inverse : ℕ → ℕ → Type₁
Inverse p m = Σ[ i ∈ ℕ ] ((A : Group₀) (x : fst A) → pos p ℤ[ A ]· x ≡ GroupStr.1g (snd A)
    → pos i ℤ[ A ]· (pos m ℤ[ A ]· x) ≡ x)

inverse : (p m i j : ℕ) → i · m ≡ suc (j · p) → Inverse p m
inverse p m i j eq = i , λ A x r → sym (multiply A x i m)
  ∙ cong (λ k → pos k ℤ[ A ]· x) eq
  ∙ cong (GroupStr._·_ (snd A) x)
    (multiply A x j p ∙ cong (pos j ℤ[ A ]·_) r ∙ rUnitℤ· A (pos j))
  ∙ GroupStr.·IdR (snd A) x

compose : {p m n : ℕ} → Inverse p m → Inverse p n → Inverse p (m · n)
compose {p} {m} {n} (i , u) (j , v) = (j · i) , λ A x r →
  multiply A _ j i ∙ cong (pos j ℤ[ A ]·_)
    (cong (pos i ℤ[ A ]·_) (multiply A x m n)
     ∙ u A (pos n ℤ[ A ]· x) (times A x n p r)) ∙ v A x r

two : (r : ℕ) → Inverse (suc (2 · r)) 2
two r = inverse (suc (2 · r)) 2 (suc r) 1 (cong (λ k → suc (suc k)) (·-comm r 2)
  ∙ cong suc (sym (+-zero (suc (2 · r)))))

eight : (r : ℕ) → Inverse (suc (2 · r)) 8
eight r = compose {m = 2} {n = 4} (two r) (compose {m = 2} {n = 2} (two r) (two r))

sixteen : (r : ℕ) → Inverse (suc (2 · r)) 16
sixteen r = compose {m = 2} {n = 8} (two r) (eight r)

module At {A B : Group₀} (ca : Comm A) (cb : Comm B) (f : GroupHom A B) (p : ℕ) where
  module X = Torsion A ca p
  module Y = Torsion B cb p
  private
    module U = GroupStr (snd A)
    module V = GroupStr (snd B)

  restriction : GroupHom X.group Y.group
  fst restriction (x , r) = fst f x ,
    sym (homPresℤ· f x (pos p)) ∙ cong (fst f) r ∙ pres1 (snd f)
  snd restriction = makeIsGroupHom (λ x y → kerGroup≡ Y.scale (pres· (snd f) (fst x) (fst y)))

  module Kernel (k : ℕ) (ki : Inverse p k)
    (kill : (x : fst A) → isInKer f x → pos k ℤ[ A ]· x ≡ U.1g) where
    private
      i = fst ki

    abstract
      reflect : (x : fst A) → pos p ℤ[ A ]· x ≡ U.1g → isInKer f x → x ≡ U.1g
      reflect x r z = sym (snd ki A x r)
        ∙ cong (pos i ℤ[ A ]·_) (kill x z) ∙ rUnitℤ· A (pos i)

      injective : isInjective restriction
      injective (x , r) z = kerGroup≡ X.scale (reflect x r (cong fst z))

      -- Correct a lift in the full group to a lift of the same
      -- element in the p-torsion subgroup.
      correct : (y : fst Y.group) → isInIm f (fst y) → isInIm restriction y
      correct (y , r) = PT.map (λ { (x , t) → give x t })
        where
        give : (x : fst A) → fst f x ≡ y → Σ[ b ∈ fst X.group ] fst restriction b ≡ (y , r)
        give x t = (pos i ℤ[ A ]· (pos k ℤ[ A ]· x) , times A _ i p period) ,
          kerGroup≡ Y.scale (homPresℤ· f _ (pos i) ∙ cong (pos i ℤ[ B ]·_)
            (homPresℤ· f x (pos k) ∙ cong (pos k ℤ[ B ]·_) t) ∙ snd ki B y r)
          where
          period : pos p ℤ[ A ]· (pos k ℤ[ A ]· x) ≡ U.1g
          period = powers A x p k ∙ kill _
            (homPresℤ· f x (pos p) ∙ cong (pos p ℤ[ B ]·_) t ∙ r)

    module Cover (m : ℕ) (mi : Inverse p m)
      (onto : (y : fst B) → isInIm f (pos m ℤ[ B ]· y)) where
      surjective : isSurjective restriction
      surjective (y , r) = correct (y , r) (PT.map
        (λ { (x , t) → pos (fst mi) ℤ[ A ]· x , homPresℤ· f x (pos (fst mi))
          ∙ cong (pos (fst mi) ℤ[ B ]·_) t ∙ snd mi B y r }) (onto y))

      bij : BijectionIso X.group Y.group
      BijectionIso.fun bij = restriction
      BijectionIso.inj bij = injective
      BijectionIso.surj bij = surjective

      equivalence : GroupEquiv X.group Y.group
      equivalence = BijectionIsoToGroupEquiv bij
