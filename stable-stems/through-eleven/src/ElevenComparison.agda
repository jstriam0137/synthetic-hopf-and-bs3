{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenComparison where

-- Comparison of the two products by η², and the two parallel
-- planes used to find a common member of the opposite brackets.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import StableStems.Range using (module Stem)
open import HopfLiftDesuspension using (suspend-composite-at)
import EleventhStemCandidate as E
import NinthStemCandidate as N
import MuProduct as M
open import LowProducts using (η)

import HigherStems.EtaCube as Cube
import SuspensionComposition as Susp
open import ElevenFactor public using (four; four-every; module D; module Reverse)

private
  module J = GroupStr (snd M.Eleven)

-- Relate literal precomposition on S¹³ to the two successive stable
-- multiplications starting at S¹¹.
raise : fst M.Nine → fst (Stem.G 9 2)
raise = fst (fst (Stem.stabilize 9 2))

private
  abstract
    -- Short suspension chains keep conversion of the two literal
    -- families of Hopf maps inexpensive at large sphere dimensions.
    align6 : η 8 ≡ Cube.eta 6
    align6 = refl
    align12 : η 14 ≡ Cube.eta 12
    align12 = cong (Susp.raise 11 10 6) align6
    align17 : η 19 ≡ Cube.eta 17
    align17 = cong (Susp.raise 17 16 5) align12
    align18 : η 20 ≡ Cube.eta 18
    align18 = cong (suspMap 22) align17

abstract
  square : (x : fst M.Nine) → fst M.by-η² x ≡ ST.map E.product-representative (raise x)
  square = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ∣_∣₂
    (cong (_∘∙ η 20) (suspend-composite-at 20 21 (suspMap 19 f) (η 18))
      ∙ ∘∙-assoc (suspMap 20 (suspMap 19 f)) (η 19) (η 20)
      ∙ cong (suspMap 20 (suspMap 19 f) ∘∙_) (cong₂ _∘∙_ align17 align18))

-- A single common value, under mere existence, suffices. No comparison
-- of chosen nullhomotopies of the two opposite brackets is required.
Overlap : Type₀
Overlap = T.∥ Σ[ x ∈ fst M.Nine ] (N.Bracket.Member x × Reverse.Bracket.Member (raise x)) ∥₁

abstract
  from-overlap : Overlap → (c : E.Candidate) → four c ≡ M.μη²
  from-overlap common c = T.rec (J.is-set _ _) (λ { (x , m , d) →
    four-every c (raise x , Reverse.slide (raise x) d)
      ∙ sym (square x) ∙ sym (M.μη²-member x m) }) common

-- The two parallel planes in the marked ninth-stem chart.
-- The Toda bracket occupies the plane with last coordinate one.
-- The other plane contains zero, even after two suspensions.
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Nat.Properties using (snotz)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary.Base using (¬_)
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import MuClassification using (C₂; Candidate)
open import NineClassification using (stable)
import MooreToda

module Plane (c : Candidate) where
  private
    open IsGroupHom
    chart = fst (stable c)
    suspension = fst (Stem.stabilize 9 2)

  Index = fst C₂ × fst C₂

  x : Index → fst M.Nine
  x (i , j) = fst chart (i , j , (1 , tt))

  y : Index → fst (Stem.G 9 2)
  y (i , j) = raise (fst chart (i , j , (0 , tt)))

  P : fst (Stem.G 9 2) → Type₀
  P b = Σ[ a ∈ fst M.Nine ] (N.Bracket.Member a × (raise a ≡ b))

  abstract
    member : (i : Index) → N.Bracket.Member (x i)
    member (i , j) = transport (sym (MooreToda.Chart.coordinates c (i , j , (1 , tt)))) refl

    inject : (i j : Index) → x i ≡ x j → i ≡ j
    inject (i , j) (k , l) p = cong (λ v → fst v , fst (snd v))
      (sym (retEq chart (i , j , (1 , tt))) ∙ cong (invEq chart) p
        ∙ retEq chart (k , l , (1 , tt)))

    nonzero : (i : Index) → ¬ (x i ≡ 1π' 20)
    nonzero (i , j) p = snotz (cong (λ v → fst (snd (snd v)))
      (sym (retEq chart (i , j , (1 , tt)))
        ∙ cong (invEq chart) (p ∙ sym (pres1 (snd (stable c))))
        ∙ retEq chart ((0 , tt) , (0 , tt) , (0 , tt))))

    base : y ((0 , tt) , (0 , tt)) ≡ 1π' 22
    base = cong raise (pres1 (snd (stable c))) ∙ pres1 (snd (Stem.stabilize 9 2))

    cases : (b : fst (Stem.G 9 2)) → T.∥ Σ[ i ∈ Index ] y i ≡ b ∥₁ ⊎ P b
    cases b = classify (invEq chart a)
      (cong raise (secEq chart a) ∙ secEq suspension b)
      where
      a : fst M.Nine
      a = invEq suspension b

      classify : (v : fst C₂ × fst C₂ × fst C₂) → raise (fst chart v) ≡ b →
        T.∥ Σ[ i ∈ Index ] y i ≡ b ∥₁ ⊎ P b
      classify (i , j , k) = ℤ/2-elim
        {A = λ t → raise (fst chart (i , j , t)) ≡ b → T.∥ Σ[ v ∈ Index ] y v ≡ b ∥₁ ⊎ P b}
        (λ p → inl T.∣ (i , j) , p ∣₁)
        (λ p → inr (x (i , j) , member (i , j) , p)) k
