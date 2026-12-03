{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.PrimitiveBinaryCobarTable where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Properties using (+-assoc; +-comm)
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.Bool.Properties using (false≢true; isSetBool)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just)
open import Cubical.Data.Unit.Base using (tt)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.Data.Vec.Base as Vec
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring.Properties
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import HopfInvariantOne.Algebra.ExteriorNormalizedFaces as Faces
import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis as B
import HopfInvariantOne.Algebra.ExteriorSquarefreeProduct as P
import HopfInvariantOne.Algebra.ExteriorTensorBasis as Ext
import HopfInvariantOne.Algebra.SquarefreeCoalgebraCoefficients as S
open import HopfInvariantOne.Algebra.ColoredCobarWeight using (All)

entries : {A : Type₀} → Maybe A → List A
entries nothing = []
entries (just x) = x ∷ []

weight : ∀ {n} → Vec.Vec ℕ n → B.Mask n → ℕ
weight Vec.[] tt = 0
weight (k Vec.∷ ks) (false , a) = weight ks a
weight (k Vec.∷ ks) (true , a) = k + weight ks a

partition-weight : ∀ {n} (ks : Vec.Vec ℕ n) (a b c : B.Mask n) → S.partition n a b c ≡ true
  → weight ks c ≡ weight ks a + weight ks b
partition-weight Vec.[] tt tt tt p = refl
partition-weight (k Vec.∷ ks) (false , a) (false , b) (false , c) p = partition-weight ks a b c p
partition-weight (k Vec.∷ ks) (false , a) (false , b) (true , c) p = Empty.rec (false≢true p)
partition-weight (k Vec.∷ ks) (false , a) (true , b) (false , c) p = Empty.rec (false≢true p)
partition-weight (k Vec.∷ ks) (false , a) (true , b) (true , c) p = cong (k +_) (partition-weight ks a b c p)
  ∙ +-assoc k (weight ks a) (weight ks b) ∙ cong (_+ weight ks b) (+-comm k (weight ks a))
  ∙ sym (+-assoc (weight ks a) k (weight ks b))
partition-weight (k Vec.∷ ks) (true , a) (false , b) (false , c) p = Empty.rec (false≢true p)
partition-weight (k Vec.∷ ks) (true , a) (false , b) (true , c) p = cong (k +_) (partition-weight ks a b c p) ∙ +-assoc k (weight ks a) (weight ks b)
partition-weight (k Vec.∷ ks) (true , a) (true , b) (u , c) p = Empty.rec (false≢true p)

module At (n : ℕ) where
  module F = Faces.Construction n
  module Sₙ = S.Actual n
  module R = CommRingStr (Ext.Ring n .snd)
  private module RT = RingTheory (CommRing→Ring (Ext.Ring n))
  A = P.Nonempty n

  product : Maybe A → Maybe A → Maybe A
  product nothing b = nothing
  product (just a) nothing = nothing
  product (just a) (just b) = F.combine a b

  value : ∀ p q → F.coefficient (product p q) ≡ R._·_ (F.coefficient p) (F.coefficient q)
  value nothing q = sym (RT.0LeftAnnihilates (F.coefficient q))
  value (just a) nothing = sym (RT.0RightAnnihilates (F.coefficient (just a)))
  value (just a) (just b) = sym (F.combine-value a b)

  private
    detected : (b : A) → Sₙ.coefficient (b .fst) .fst (F.coefficient (just b)) ≡ true
    detected b = Sₙ.on-monomial (b .fst) (b .fst) ∙ S.equal-self n (b .fst)
    zero-positive : (b : A) → F.coefficient nothing ≡ F.coefficient (just b) → Empty.⊥
    zero-positive b p = false≢true (sym (IsGroupHom.pres1 (Sₙ.coefficient (b .fst) .snd))
      ∙ cong (Sₙ.coefficient (b .fst) .fst) p ∙ detected b)
    faithful : ∀ p q → F.coefficient p ≡ F.coefficient q → p ≡ q
    faithful nothing nothing e = refl
    faithful nothing (just b) e = Empty.rec (zero-positive b e)
    faithful (just a) nothing e = Empty.rec (zero-positive a (sym e))
    faithful (just a) (just b) e = cong just (Σ≡Prop (λ _ → isSetBool _ _)
      (S.equal-sound n (a .fst) (b .fst) (sym (Sₙ.on-monomial (b .fst) (a .fst))
        ∙ cong (Sₙ.coefficient (b .fst) .fst) e ∙ detected b)))

  associative : ∀ a b c → product (product a b) c ≡ product a (product b c)
  associative a b c = faithful _ _ (value (product a b) c ∙ cong (λ z → R._·_ z (F.coefficient c)) (value a b)
    ∙ sym (R.·Assoc (F.coefficient a) (F.coefficient b) (F.coefficient c))
    ∙ cong (R._·_ (F.coefficient a)) (sym (value b c)) ∙ sym (value a (product b c)))

  table : A → A → List A
  table a b = entries (F.combine a b)

  homogeneous : (ks : Vec.Vec ℕ n) (a b : A) → All (λ c → weight ks (c .fst) ≡ weight ks (a .fst) + weight ks (b .fst)) (table a b)
  homogeneous ks a b = cases (F.combine a b) refl
    where
    cases : (p : Maybe A) → F.combine a b ≡ p → All (λ c → weight ks (c .fst) ≡ weight ks (a .fst) + weight ks (b .fst)) (entries p)
    cases nothing e = tt
    cases (just c) e = partition-weight ks (a .fst) (b .fst) (c .fst)
      (sym (Sₙ.multiplication-matrix (a .fst) (b .fst) (c .fst))
       ∙ cong (Sₙ.coefficient (c .fst) .fst) (F.combine-value a b ∙ cong F.coefficient e) ∙ detected c) , tt
